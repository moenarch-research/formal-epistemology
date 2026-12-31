/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalEpistemology.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.LinearCombination

/-!
# Accuracy

A credence function gives a number `c i` to each proposition `A i` of a finite list. Its inaccuracy
at a world is measured by the Brier score, the sum of the squared distances from the truth values.
A smaller score is better.

Credences are coherent if they are the probabilities of the propositions under some distribution.
The propositions need not form an algebra. If they do, that is the same as the axioms of
probability (`coherent_iff_axioms`).

## Main statements

* `sum_mul_brier`: how much is lost in expectation by credences other than the conditional
  probabilities.
* `brier_strictly_proper`: the Brier score is **strictly proper**. A probability function expects
  itself, and no other credence function, to have the least score.
* `exists_coherent_dominating`: every incoherent credence function is **dominated**: a coherent
  one has a smaller score in every world.
* `Coherent.exists_brier_lt`: no coherent credence function is dominated, not even weakly.
* `coherent_iff_not_dominated`: both together, the theorem of de Finetti.
* `conditioning_minimizes`: **Greaves and Wallace**. Among all plans to change the credences after
  an observation, conditioning has the least expected score, and it is the only one, except for
  observations of probability 0.

## References

* B. de Finetti, *Theory of Probability*, volume 1, 1974
* J. M. Joyce, *A Nonpragmatic Vindication of Probabilism*, Philosophy of Science 65, 1998
* J. B. Predd, R. Seiringer, E. H. Lieb, D. N. Osherson, H. V. Poor and S. R. Kulkarni,
  *Probabilistic Coherence and Proper Scoring Rules*, IEEE Transactions on Information Theory 55,
  2009
* H. Greaves and D. Wallace, *Justifying Conditionalization: Conditionalization Maximizes Expected
  Epistemic Utility*, Mind 115, 2006
-/

@[expose] public section

namespace FormalEpistemology

open Finset

variable {Ω ι S K : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [Field K]

/-- The truth value of `A` at the world `ω`, as a number. -/
def truthValue (A : Finset Ω) (ω : Ω) : K := if ω ∈ A then 1 else 0

/-- The Brier score of the credences `c` for the propositions `A` at the world `ω`: the sum of the
squared distances from the truth values. It is a penalty. -/
def brier (A : ι → Finset Ω) (c : ι → K) (ω : Ω) : K := ∑ i, (c i - truthValue (A i) ω) ^ 2

/-- The credences are coherent: they are the probabilities of the propositions under some
distribution. -/
def Coherent [LE K] (A : ι → Finset Ω) (c : ι → K) : Prop :=
  ∃ p : Ω → K, IsDistribution p ∧ ∀ i, c i = prob p (A i)

variable [LinearOrder K] [IsStrictOrderedRing K] {p : Ω → K}

/-! ### Coherence and the axioms -/

/-- For credences in all events, coherence is the same as the axioms of probability: no credence is
negative, the certain event has credence 1, and credences of disjoint events add up. -/
theorem coherent_iff_axioms (c : Finset Ω → K) : Coherent (fun A : Finset Ω => A) c ↔
    (∀ A, 0 ≤ c A) ∧ c univ = 1 ∧ ∀ A B, Disjoint A B → c (A ∪ B) = c A + c B := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨fun A => h A ▸ prob_nonneg hp.1 A, h univ ▸ prob_univ hp, fun A B hAB => ?_⟩
    rw [h, h, h, prob_union_of_disjoint p hAB]
  · rintro ⟨h₀, h₁, h₂⟩
    have hc : ∀ A, c A = prob (fun ω => c {ω}) A := by
      intro A
      induction A using Finset.induction_on with
      | empty => simpa using h₂ ∅ ∅ (disjoint_empty_left ∅)
      | insert ω A hω ih =>
        rw [insert_eq, h₂ _ _ (disjoint_singleton_left.mpr hω), ih,
          prob_union_of_disjoint _ (disjoint_singleton_left.mpr hω), prob_singleton]
    exact ⟨fun ω => c {ω}, ⟨fun ω => h₀ _, (hc univ).symm.trans h₁⟩, hc⟩

/-! ### Expected scores -/

omit [Fintype Ω] in
/-- Within an event `B`, the expected score of the credences `c` is that of the conditional
probabilities given `B`, plus `P(B)` times the squared distance from them. -/
theorem sum_mul_brier (hp : 0 ≤ p) (A : ι → Finset Ω) (c : ι → K) (B : Finset Ω) :
    ∑ ω ∈ B, p ω * brier A c ω = ∑ ω ∈ B, p ω * brier A (fun i => cond p (A i) B) ω +
      prob p B * ∑ i, (c i - cond p (A i) B) ^ 2 := by
  have key (i : ι) : ∑ ω ∈ B, p ω * (c i - truthValue (A i) ω) ^ 2 =
      ∑ ω ∈ B, p ω * (cond p (A i) B - truthValue (A i) ω) ^ 2 +
        prob p B * (c i - cond p (A i) B) ^ 2 := by
    have h₁ : ∑ ω ∈ B, p ω * truthValue (A i) ω = cond p (A i) B * prob p B := by
      rw [cond_mul_prob hp, inter_comm]
      simp [truthValue, prob, sum_ite_mem]
    have h₂ (x : K) : ∑ ω ∈ B, p ω * (x - truthValue (A i) ω) ^ 2 =
        x ^ 2 * prob p B - (2 * x - 1) * (cond p (A i) B * prob p B) := by
      rw [← h₁, prob, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      unfold truthValue
      split <;> ring
    rw [h₂, h₂]
    ring
  simp only [brier, mul_sum]
  rw [sum_comm, sum_congr rfl fun i _ => key i, sum_add_distrib, sum_comm]

omit [IsStrictOrderedRing K] in
/-- To condition on the certain event changes no probability. -/
theorem cond_univ (hp : IsDistribution p) (A : Finset Ω) : cond p A univ = prob p A := by
  rw [cond, prob_univ hp, inter_univ, div_one]

/-- **The Brier score is strictly proper.** By the lights of the distribution `p`, the probabilities
under `p` have the least expected score, and all other credences have a greater one. -/
theorem brier_strictly_proper (hp : IsDistribution p) (A : ι → Finset Ω) (c : ι → K) :
    expect p (brier A fun i => prob p (A i)) ≤ expect p (brier A c) ∧
      (expect p (brier A c) = expect p (brier A fun i => prob p (A i)) ↔
        ∀ i, c i = prob p (A i)) := by
  have h := sum_mul_brier hp.1 A c univ
  simp only [cond_univ hp, prob_univ hp, one_mul] at h
  have hnn : ∀ i ∈ univ, 0 ≤ (c i - prob p (A i)) ^ 2 := fun i _ => sq_nonneg _
  rw [expect, expect, h]
  refine ⟨le_add_of_nonneg_right (sum_nonneg hnn), ?_⟩
  rw [add_eq_left, sum_eq_zero_iff_of_nonneg hnn]
  simp [sub_eq_zero]

/-! ### Dominance -/

/-- **Coherent credences are not dominated.** Whatever other credences are proposed, there is a
world in which the coherent ones have the smaller score. -/
theorem Coherent.exists_brier_lt {A : ι → Finset Ω} {c c' : ι → K} (h : Coherent A c)
    (hne : c' ≠ c) : ∃ ω, brier A c ω < brier A c' ω := by
  obtain ⟨p, hp, hc⟩ := h
  obtain rfl : c = fun i => prob p (A i) := funext hc
  by_contra! hcon
  have h₁ := brier_strictly_proper hp A c'
  refine hne (funext (h₁.2.mp (le_antisymm ?_ h₁.1)))
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hcon ω) (hp.1 ω)

section Real

/-- The set of all coherent credence functions, as a subset of Euclidean space. -/
def coherentSet (A : ι → Finset Ω) : Set (EuclideanSpace ℝ ι) := {c | Coherent A c}

omit [Fintype ι] [DecidableEq Ω] in
/-- The probability distributions on a finite type form a compact set. -/
theorem isCompact_distributions : IsCompact {p : Ω → ℝ | IsDistribution p} := by
  have h : {p : Ω → ℝ | IsDistribution p} = Set.Icc 0 1 ∩ {p | ∑ ω, p ω = 1} := by
    ext p
    refine ⟨fun hp => ⟨⟨hp.1, fun ω => ?_⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    exact (le_prob hp.1 (mem_univ ω)).trans_eq (prob_univ hp)
  rw [h]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

omit [DecidableEq Ω] [Fintype ι] in
/-- The coherent credence functions form a compact set. -/
theorem isCompact_coherentSet (A : ι → Finset Ω) : IsCompact (coherentSet A) := by
  have h : coherentSet A = (fun p : Ω → ℝ => WithLp.toLp 2 fun i => prob p (A i)) ''
      {p | IsDistribution p} := by
    ext c
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨p, hp, by ext i; exact (hc i).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, fun i => rfl⟩
  rw [h]
  refine isCompact_distributions.image ?_
  unfold prob
  fun_prop

omit [DecidableEq Ω] [Fintype ι] in
/-- The coherent credence functions form a convex set. -/
theorem convex_coherentSet (A : ι → Finset Ω) : Convex ℝ (coherentSet A) := by
  rintro c ⟨p, hp, hc⟩ c' ⟨p', hp', hc'⟩ a b ha hb hab
  refine ⟨fun ω => a * p ω + b * p' ω, ⟨fun ω => ?_, ?_⟩, fun i => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp.1 ω)) (mul_nonneg hb (hp'.1 ω))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hp'.2, mul_one, mul_one, hab]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, hc', prob, sum_add_distrib,
      mul_sum]

omit [Fintype ι] in
/-- The truth values at a world are coherent credences. -/
theorem coherent_truthValue (A : ι → Finset Ω) (ω : Ω) :
    Coherent A fun i => (truthValue (A i) ω : ℝ) := by
  refine ⟨fun ω' => if ω' = ω then 1 else 0, ⟨fun ω' => ?_, by simp⟩, fun i => ?_⟩
  · dsimp only
    split <;> simp
  · simp [prob, truthValue]

/-- **Incoherent credences are dominated.** If the credences `c` are not the probabilities of any
distribution, there are coherent credences with a smaller Brier score in every world. They are
the point of the set of coherent credences that is closest to `c`. -/
theorem exists_coherent_dominating [Nonempty Ω] {A : ι → Finset Ω} {c : ι → ℝ}
    (h : ¬ Coherent A c) : ∃ c', Coherent A c' ∧ ∀ ω, brier A c' ω < brier A c ω := by
  have hne : (coherentSet A).Nonempty :=
    ⟨WithLp.toLp 2 _, coherent_truthValue A (Classical.arbitrary Ω)⟩
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isCompact_coherentSet A).isComplete (convex_coherentSet A) (WithLp.toLp 2 c)
  rw [norm_eq_iInf_iff_real_inner_le_zero (convex_coherentSet A) hv] at hmin
  refine ⟨v, hv, fun ω => ?_⟩
  -- the angle at `v` between `c` and the truth values at `ω` is not acute
  have h₁ := hmin (WithLp.toLp 2 fun i => truthValue (A i) ω) (coherent_truthValue A ω)
  have h₂ : 0 < ∑ i, (c i - v i) ^ 2 := by
    refine (sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h₀ => h ?_
    have h₀ := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h₀.symm
    have : c = v := funext fun i => sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h₀ i
      (mem_univ i)))
    exact this ▸ hv
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at h₁
  have h₃ : brier A c ω = ∑ i, (c i - v i) ^ 2 + brier A v ω -
      2 * ∑ i, (truthValue (A i) ω - v i) * (c i - v i) := by
    simp only [brier, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h₃]
  linarith

/-- **De Finetti's theorem on the Brier score.** Credences are coherent iff no other credences have
a smaller score in every world. -/
theorem coherent_iff_not_dominated [Nonempty Ω] (A : ι → Finset Ω) (c : ι → ℝ) :
    Coherent A c ↔ ¬ ∃ c', ∀ ω, brier A c' ω < brier A c ω := by
  constructor
  · rintro h ⟨c', hc'⟩
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    obtain ⟨ω', hω'⟩ := h.exists_brier_lt (c' := c') fun heq => (hc' ω).ne (by rw [heq])
    exact lt_asymm hω' (hc' ω')
  · intro h
    by_contra hc
    obtain ⟨c', -, hc'⟩ := exists_coherent_dominating hc
    exact h ⟨c', hc'⟩

end Real

/-! ### Conditioning -/

variable [Fintype S] [DecidableEq S]

/-- The expected score of a plan `q`, by which an agent who observes the value `s` of `f` adopts the
credences `q s`. -/
def planScore (p : Ω → K) (A : ι → Finset Ω) (f : Ω → S) (q : S → ι → K) : K :=
  expect p fun ω => brier A (q (f ω)) ω

omit [IsStrictOrderedRing K] [LinearOrder K] in
/-- The expected score of a plan, grouped by what is observed. -/
theorem planScore_eq (p : Ω → K) (A : ι → Finset Ω) (f : Ω → S) (q : S → ι → K) :
    planScore p A f q = ∑ s, ∑ ω ∈ evidence f s, p ω * brier A (q s) ω := by
  rw [planScore, expect, ← sum_evidence f]
  refine sum_congr rfl fun s _ => sum_congr rfl fun ω hω => ?_
  rw [mem_evidence.mp hω]

/-- **Conditioning minimises the expected Brier score** (Greaves and Wallace). Let the agent plan
what credences to adopt after each possible observation. The plan to condition on the observation
has the least expected score. A plan with the same expected score agrees with it after every
observation that has a positive probability. -/
theorem conditioning_minimizes (hp : 0 ≤ p) (A : ι → Finset Ω) (f : Ω → S) (q : S → ι → K) :
    planScore p A f (fun s i => cond p (A i) (evidence f s)) ≤ planScore p A f q ∧
      (planScore p A f q = planScore p A f (fun s i => cond p (A i) (evidence f s)) ↔
        ∀ s, 0 < prob p (evidence f s) → ∀ i, q s i = cond p (A i) (evidence f s)) := by
  have h : planScore p A f q = planScore p A f (fun s i => cond p (A i) (evidence f s)) +
      ∑ s, prob p (evidence f s) * ∑ i, (q s i - cond p (A i) (evidence f s)) ^ 2 := by
    rw [planScore_eq, planScore_eq, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => sum_mul_brier hp A (q s) _
  have hnn : ∀ s ∈ univ, 0 ≤ prob p (evidence f s) *
      ∑ i, (q s i - cond p (A i) (evidence f s)) ^ 2 := fun s _ =>
    mul_nonneg (prob_nonneg hp _) (sum_nonneg fun i _ => sq_nonneg _)
  rw [h]
  refine ⟨le_add_of_nonneg_right (sum_nonneg hnn), ?_⟩
  rw [add_eq_left, sum_eq_zero_iff_of_nonneg hnn]
  refine forall_congr' fun s => ?_
  simp only [mem_univ, true_implies, mul_eq_zero]
  rw [sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  simp only [mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  exact ⟨fun h h₀ => h.resolve_left h₀.ne', fun h =>
    (prob_nonneg hp _).eq_or_lt.imp Eq.symm h⟩

/-- An observation does not make the credences less accurate in expectation, if the agent conditions
on it. -/
theorem planScore_le_expect_brier (hp : 0 ≤ p) (A : ι → Finset Ω) (f : Ω → S) :
    planScore p A f (fun s i => cond p (A i) (evidence f s)) ≤
      expect p (brier A fun i => prob p (A i)) :=
  (conditioning_minimizes hp A f fun _ i => prob p (A i)).1

end FormalEpistemology
