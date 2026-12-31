/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalEpistemology.Agreement
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

/-!
# The value of information, and reflection

**Good's theorem.** An agent has to choose an act and maximises expected utility. Before choosing,
the agent can observe `f` for free, and will condition on what is seen. In expectation the
observation does no harm, and it helps unless some act is best after everything that may be
observed.

**Reflection.** Van Fraassen's principle asks of a rational agent: given that the later credence in
`A` will be `x`, the present credence in `A` is `x`. He states it as a norm, for all ways in which
credences may change. Here it is a theorem about one way: the later credence comes from the present
one by conditioning on the value of `f`, and the agent is certain of this.

## Main statements

* `uninformed_le_informed`, `informed_eq_uninformed_iff`: Good's theorem.
* `informed_eq_sup`: the value with the observation is the greatest expected utility of a plan
  that chooses an act for each possible observation.
* `expect_posterior`: the present credence is the expectation of the later one.
* `reflection`: the equation of van Fraassen's principle, for agents who will condition on `f`.
* `condExpect_posterior`: the expected credence after a finer observation, given a coarser one, is
  the credence after the coarser one.

## References

* I. J. Good, *On the Principle of Total Evidence*, British Journal for the Philosophy of Science
  17, 1967
* B. van Fraassen, *Belief and the Will*, The Journal of Philosophy 81, 1984
-/

@[expose] public section

namespace FormalEpistemology

open Finset

variable {Ω S K Act : Type*} [Fintype Ω] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {p : Ω → K}

/-! ### Good's theorem -/

section Good

variable [Fintype S] [DecidableEq S] [Fintype Act] [Nonempty Act]

/-- The greatest expected utility, if the agent chooses without an observation. -/
def uninformed (p : Ω → K) (u : Act → Ω → K) : K :=
  univ.sup' univ_nonempty fun a => expect p (u a)

/-- The expected utility, if the agent first observes `f` and then chooses an act that is best given
what was observed. -/
def informed (p : Ω → K) (u : Act → Ω → K) (f : Ω → S) : K :=
  ∑ s, prob p (evidence f s) *
    univ.sup' univ_nonempty fun a => condExpect p (u a) (evidence f s)

omit [Fintype Ω] in
/-- `P(B)` times the expectation of `X` given `B` is the part of the expectation of `X` that `B`
contributes, also if `P(B) = 0`. -/
theorem prob_mul_condExpect (hp : 0 ≤ p) (X : Ω → K) (B : Finset Ω) :
    prob p B * condExpect p X B = ∑ ω ∈ B, p ω * X ω := by
  rcases eq_or_ne (prob p B) 0 with h | h
  · rw [h, zero_mul, eq_comm]
    refine sum_eq_zero fun ω hω => ?_
    rw [le_antisymm ((le_prob hp hω).trans_eq h) (hp ω), zero_mul]
  · rw [condExpect, mul_div_cancel₀ _ h]

/-- The expectation is the mean of the conditional expectations. -/
theorem sum_prob_mul_condExpect (hp : 0 ≤ p) (X : Ω → K) (f : Ω → S) :
    ∑ s, prob p (evidence f s) * condExpect p X (evidence f s) = expect p X := by
  simp only [prob_mul_condExpect hp, sum_evidence, expect]

/-- **Good's theorem**: a free observation does not lower the expected utility. -/
theorem uninformed_le_informed (hp : 0 ≤ p) (u : Act → Ω → K) (f : Ω → S) :
    uninformed p u ≤ informed p u f := by
  refine sup'_le _ _ fun a _ => ?_
  rw [← sum_prob_mul_condExpect hp (u a) f]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (le_sup' (fun a => condExpect p (u a) (evidence f s)) (mem_univ a)) (prob_nonneg hp _)

/-- **Good's theorem, when the observation is useless**: the expected utility stays the same iff
there is one act that is best after every observation of positive probability. Otherwise the
observation raises it. -/
theorem informed_eq_uninformed_iff (hp : 0 ≤ p) (u : Act → Ω → K) (f : Ω → S) :
    informed p u f = uninformed p u ↔ ∃ a, ∀ s, 0 < prob p (evidence f s) →
      ∀ b, condExpect p (u b) (evidence f s) ≤ condExpect p (u a) (evidence f s) := by
  have hterm (a : Act) : ∀ s ∈ univ, prob p (evidence f s) * condExpect p (u a) (evidence f s) ≤
      prob p (evidence f s) *
        univ.sup' univ_nonempty fun a => condExpect p (u a) (evidence f s) := fun s _ =>
    mul_le_mul_of_nonneg_left
      (le_sup' (fun a => condExpect p (u a) (evidence f s)) (mem_univ a)) (prob_nonneg hp _)
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := Act)) fun a => expect p (u a)
    refine ⟨a, fun s hs b => ?_⟩
    rw [informed, uninformed, ha, ← sum_prob_mul_condExpect hp (u a) f, eq_comm,
      sum_eq_sum_iff_of_le (hterm a)] at h
    have := mul_left_cancel₀ hs.ne' (h s (mem_univ s))
    rw [this]
    exact le_sup' (fun a => condExpect p (u a) (evidence f s)) (mem_univ b)
  · rintro ⟨a, ha⟩
    refine le_antisymm ?_ (uninformed_le_informed hp u f)
    refine le_trans ?_ (le_sup' (fun a => expect p (u a)) (mem_univ a))
    rw [← sum_prob_mul_condExpect hp (u a) f]
    refine sum_le_sum fun s _ => ?_
    rcases (prob_nonneg hp (evidence f s)).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (sup'_le _ _ fun b _ => ha s h b) h.le

/-- The value with the observation is the greatest expected utility of a plan `π`, which chooses the
act `π s` if `s` is observed. -/
theorem informed_eq_sup (hp : 0 ≤ p) (u : Act → Ω → K) (f : Ω → S) :
    informed p u f =
      univ.sup' univ_nonempty fun π : S → Act => expect p fun ω => u (π (f ω)) ω := by
  have hplan (π : S → Act) : expect p (fun ω => u (π (f ω)) ω) =
      ∑ s, prob p (evidence f s) * condExpect p (u (π s)) (evidence f s) := by
    simp only [prob_mul_condExpect hp]
    rw [expect, ← sum_evidence f]
    refine sum_congr rfl fun s _ => sum_congr rfl fun ω hω => ?_
    rw [mem_evidence.mp hω]
  apply le_antisymm
  · have h (s : S) := exists_mem_eq_sup' (univ_nonempty (α := Act))
      fun a => condExpect p (u a) (evidence f s)
    choose π _ hπ using h
    refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ π))
    rw [hplan, informed]
    exact sum_congr rfl fun s _ => by rw [hπ]
  · refine sup'_le _ _ fun π _ => ?_
    rw [hplan]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (le_sup' (fun a => condExpect p (u a) (evidence f s)) (mem_univ (π s))) (prob_nonneg hp _)

end Good

/-! ### Reflection -/

section Reflection

variable [DecidableEq Ω] [DecidableEq S]

/-- The credence in `A` that the agent will have at the world `ω`, after conditioning on the
observation `f`. -/
def posterior (p : Ω → K) (f : Ω → S) (A : Finset Ω) (ω : Ω) : K := cond p A (evidence f (f ω))

/-- If `M` is a union of cells of the observation `f`, then the later credence in `A` has the mean
over `M` that it should have. -/
theorem sum_mul_posterior (hp : 0 ≤ p) (f : Ω → S) (A : Finset Ω) {M : Finset Ω}
    (hM : ∀ ω ∈ M, ∀ ω', f ω = f ω' → ω' ∈ M) :
    ∑ ω ∈ M, p ω * posterior p f A ω = prob p (A ∩ M) := by
  have h := sum_eq_of_condExpect_eq hp (f := f)
    (X := fun ω => (if ω ∈ A then 1 else 0) - posterior p f A ω) (q := 0) hM fun ω _ h₀ => by
      have h₁ : ∑ ω' ∈ evidence f (f ω), p ω' * posterior p f A ω' =
          cond p A (evidence f (f ω)) * prob p (evidence f (f ω)) := by
        rw [prob, mul_sum]
        refine sum_congr rfl fun ω' hω' => ?_
        rw [posterior, mem_evidence.mp hω', mul_comm]
      have h₂ := condExpect_ite p A (evidence f (f ω))
      rw [condExpect, div_eq_iff h₀.ne'] at h₂
      simp only [condExpect, mul_sub, sum_sub_distrib]
      rw [h₁, h₂, sub_self, zero_div]
  simp only [mul_sub, sum_sub_distrib, zero_mul] at h
  rw [← sub_eq_zero.mp h]
  simp [prob, sum_ite_mem, inter_comm]

/-- **Tower property.** If `g` tells at least as much as `h ∘ g`, then after the observation `h ∘ g`
the expected credence that `g` will give is the credence that `h ∘ g` gave. -/
theorem condExpect_posterior {T : Type*} [DecidableEq T] (hp : 0 ≤ p) (A : Finset Ω) (g : Ω → S)
    (h : S → T) (t : T) :
    condExpect p (posterior p g A) (evidence (h ∘ g) t) = cond p A (evidence (h ∘ g) t) := by
  rw [condExpect, sum_mul_posterior hp, cond]
  intro ω hω ω' h'
  simpa [← h'] using hω

/-- **The present credence is the expectation of the later credence.** -/
theorem expect_posterior (hp : 0 ≤ p) (f : Ω → S) (A : Finset Ω) :
    expect p (posterior p f A) = prob p A := by
  rw [expect, sum_mul_posterior hp f A fun _ _ _ _ => mem_univ _, inter_univ]

/-- **Reflection.** Let the later credence in `A` be the one that arises by conditioning on the
value of `f`. Then the present credence in `A`, given that the later one is `x`, is `x`. The theorem
says nothing about credences that change in other ways. -/
theorem reflection (hp : 0 ≤ p) (f : Ω → S) (A : Finset Ω) (x : K)
    (hx : 0 < prob p ({ω | posterior p f A ω = x} : Finset Ω)) :
    cond p A ({ω | posterior p f A ω = x} : Finset Ω) = x := by
  have hmem (ω : Ω) : ω ∈ ({ω | posterior p f A ω = x} : Finset Ω) ↔ posterior p f A ω = x := by
    simp
  have h := sum_mul_posterior hp f A (M := {ω | posterior p f A ω = x}) fun ω hω ω' h' => by
    rw [hmem] at hω ⊢
    rw [← hω, posterior, posterior, h']
  rw [cond, ← h, sum_congr rfl fun ω hω => by rw [(hmem ω).mp hω, mul_comm], ← mul_sum]
  exact mul_div_cancel_right₀ _ hx.ne'

end Reflection

end FormalEpistemology
