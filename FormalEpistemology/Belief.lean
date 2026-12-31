/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalEpistemology.Jury

/-!
# Belief and high probability

The Lockean thesis: to believe `A` is to give `A` a probability of at least `t`, for some threshold
`t`. With a threshold below 1 such beliefs are not closed under conjunction, and the lottery and the
preface are examples.

## Main statements

* `closed_under_conjunction_iff`: belief with the threshold `t` is closed under conjunction in all
  distributions on three worlds iff `t ≤ 0` or `1 ≤ t`.
* `lottery`: for each threshold below 1 there is a lottery in which one believes of each ticket that
  it loses, but knows that they do not all lose.
* `preface`: an author who makes enough independent claims believes each of them, and believes that
  they are not all true.
* `one_sub_prob_inf_le`: the improbability of a conjunction is at most the sum of the
  improbabilities of its members.
* `exists_mem_of_believes`: fewer than `1 / (1 - t)` believed events are consistent. The lottery
  shows that the bound cannot be improved (`lottery_sharp`).

## References

* H. E. Kyburg, *Probability and the Logic of Rational Belief*, 1961
* D. C. Makinson, *The Paradox of the Preface*, Analysis 25, 1965
* R. Foley, *Working Without a Net*, 1993
* E. W. Adams, *A Primer of Probability Logic*, 1998
* J. Hawthorne and L. Bovens, *The Preface, the Lottery, and the Logic of Belief*, Mind 108, 1999
-/

@[expose] public section

namespace FormalEpistemology

open Finset

variable {Ω ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : Ω → K} {t : K}

/-- Belief as high probability: the probability of `A` is at least the threshold `t`. -/
def Believes (p : Ω → K) (t : K) (A : Finset Ω) : Prop := t ≤ prob p A

instance (p : Ω → K) (t : K) (A : Finset Ω) : Decidable (Believes p t A) :=
  inferInstanceAs (Decidable (t ≤ prob p A))

/-- Belief is closed under consequences of a single believed event. -/
theorem Believes.mono (hp : 0 ≤ p) {A B : Finset Ω} (h : A ⊆ B) (hA : Believes p t A) :
    Believes p t B := hA.trans (prob_mono hp h)

section Bounds

variable [Fintype Ω] [DecidableEq Ω]

/-- **Adams' bound.** The improbability of a conjunction is at most the sum of the improbabilities
of its members. -/
theorem one_sub_prob_inf_le (hp : IsDistribution p) (s : Finset ι) (A : ι → Finset Ω) :
    1 - prob p (s.inf A) ≤ ∑ i ∈ s, (1 - prob p (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_univ hp]
  | insert i s hi ih =>
    rw [inf_insert, sum_insert hi]
    change 1 - prob p (A i ∩ s.inf A) ≤ _
    have h₁ := prob_union_add_inter p (A i) (s.inf A)
    have h₂ := prob_le_one hp (A i ∪ s.inf A)
    linarith

/-- **Few beliefs are consistent.** If `n` events are believed and `n (1 - t) < 1`, then there is a
world of positive probability in which all of them hold. -/
theorem exists_mem_of_believes (hp : IsDistribution p) (s : Finset ι) (A : ι → Finset Ω)
    (h : ∀ i ∈ s, Believes p t (A i)) (hs : #s * (1 - t) < 1) :
    ∃ ω, 0 < p ω ∧ ∀ i ∈ s, ω ∈ A i := by
  have h₁ : ∑ i ∈ s, (1 - prob p (A i)) ≤ #s * (1 - t) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi => sub_le_sub_left (h i hi) 1
  have h₂ : 0 < prob p (s.inf A) := by linarith [one_sub_prob_inf_le hp s A]
  obtain ⟨ω, hω, hpos⟩ : ∃ ω ∈ s.inf A, 0 < p ω := by
    by_contra! h
    exact h₂.not_ge (sum_nonpos h)
  exact ⟨ω, hpos, fun i hi => inf_le (f := A) hi hω⟩

/-- Certainty is closed under conjunction. -/
theorem Believes.inter_of_one_le (hp : IsDistribution p) (ht : 1 ≤ t) {A B : Finset Ω}
    (hA : Believes p t A) (hB : Believes p t B) : Believes p t (A ∩ B) := by
  unfold Believes at *
  linarith [prob_union_add_inter p A B, prob_le_one hp (A ∪ B), prob_le_one hp A]

end Bounds

/-- The distribution on three worlds with the probabilities `x`, `(1 - x) / 2` and `(1 - x) / 2`. -/
def threeWorlds (x : K) : Fin 3 → K := ![x, (1 - x) / 2, (1 - x) / 2]

/-- `threeWorlds x` is a distribution for every `x` from 0 to 1. -/
theorem isDistribution_threeWorlds {x : K} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    IsDistribution (threeWorlds x) := by
  have h : 0 ≤ (1 - x) / 2 := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> assumption
  · simp only [threeWorlds, Fin.sum_univ_three, Matrix.cons_val]
    ring

/-- **Belief with a threshold is closed under conjunction only in the trivial cases**: when
everything is believed, or when only certainties are. -/
theorem closed_under_conjunction_iff (t : K) :
    (∀ p : Fin 3 → K, IsDistribution p → ∀ A B, Believes p t A → Believes p t B →
      Believes p t (A ∩ B)) ↔ t ≤ 0 ∨ 1 ≤ t := by
  constructor
  · intro h
    by_contra! ht
    have hx : max 0 (2 * t - 1) < t := max_lt ht.1 (by linarith)
    have h₂ : 2 * t - 1 ≤ max 0 (2 * t - 1) := le_max_right _ _
    have := h _ (isDistribution_threeWorlds (le_max_left 0 (2 * t - 1)) (hx.trans ht.2).le)
      {0, 1} {0, 2} ?_ ?_
    · have h₃ : ({0, 1} ∩ {0, 2} : Finset (Fin 3)) = {0} := by decide
      rw [Believes, h₃, prob_singleton] at this
      exact this.not_gt hx
    all_goals
      rw [Believes, prob, sum_pair (by decide)]
      simp only [threeWorlds, Matrix.cons_val]
      linarith
  · rintro (ht | ht) p hp A B hA hB
    · exact ht.trans (prob_nonneg hp.1 _)
    · exact hA.inter_of_one_le hp ht hB

/-! ### The lottery -/

/-- A fair lottery with `n` tickets, of which exactly one wins. The world `i` is the one in which
the ticket `i` wins. -/
def fair (K : Type*) [Field K] (n : ℕ) : Fin n → K := fun _ => 1 / n

/-- A fair lottery with at least one ticket is a distribution. -/
theorem isDistribution_fair {n : ℕ} (hn : n ≠ 0) : IsDistribution (fair K n) :=
  ⟨fun _ => by unfold fair; positivity, by simp [fair, hn]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In a fair lottery with `n` tickets the probability that the winning ticket is in `A` is the
number of tickets in `A`, divided by `n`. -/
theorem prob_fair (n : ℕ) (A : Finset (Fin n)) : prob (fair K n) A = #A / n := by
  simp [prob, fair, div_eq_mul_inv]

/-- The ticket `i` loses with the probability `1 - 1 / n`. -/
theorem prob_loses {n : ℕ} (i : Fin n) : prob (fair K n) {i}ᶜ = 1 - 1 / n := by
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [prob_compl (isDistribution_fair this.out), prob_singleton, fair]

/-- It is impossible that all tickets lose. -/
theorem inf_loses (n : ℕ) : (univ.inf fun i : Fin n => ({i}ᶜ : Finset (Fin n))) = ∅ := by
  ext i
  simp [mem_inf]

/-- In a lottery with `n` tickets, where `n (1 - t) ≥ 1`, one believes of each ticket that it loses.
So `n` believed events can be inconsistent as soon as `n (1 - t) ≥ 1`. -/
theorem lottery_sharp {n : ℕ} (hn : 1 ≤ n * (1 - t)) :
    (∀ i : Fin n, Believes (fair K n) t {i}ᶜ) ∧
      ¬ ∃ ω : Fin n, ∀ i, ω ∈ ({i}ᶜ : Finset (Fin n)) := by
  refine ⟨fun i => ?_, fun ⟨ω, h⟩ => by simpa using h ω⟩
  have h₀ : (0 : K) < n := Nat.cast_pos.mpr i.pos
  rw [Believes, prob_loses, le_sub_comm, div_le_iff₀' h₀]
  exact hn

/-- **The lottery paradox.** For each threshold below 1 there is a fair lottery in which one
believes of each ticket that it loses, while the conjunction of these beliefs has probability 0. -/
theorem lottery [Archimedean K] (ht : t < 1) : ∃ n : ℕ, n ≠ 0 ∧
    (∀ i : Fin n, Believes (fair K n) t {i}ᶜ) ∧
      prob (fair K n) (univ.inf fun i : Fin n => {i}ᶜ) = 0 := by
  obtain ⟨n, hn⟩ := Archimedean.arch 1 (sub_pos.mpr ht)
  rw [nsmul_eq_mul] at hn
  refine ⟨n, ?_, (lottery_sharp hn).1, by rw [inf_loses, prob_empty]⟩
  rintro rfl
  exact absurd hn (by simp)

/-! ### The preface -/

/-- The event that the claim `i` of `n` claims is true. -/
def claim {n : ℕ} (i : Fin n) : Finset (Fin n → Bool) := {v | v i = true}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each of the `n` independent claims is true with the probability `c`. -/
theorem prob_claim (c : K) {n : ℕ} (i : Fin n) : prob (votes c n) (claim i) = c := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [claim, prob_votes] at ih ⊢
    rw [sum_votes_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sum_votes]
    · simp only [Fin.cons_succ, ih j]
      ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- All `n` independent claims are true with the probability `c ^ n`. -/
theorem prob_all_claims (c : K) (n : ℕ) :
    prob (votes c n) (univ.inf fun i : Fin n => claim i) = c ^ n := by
  have h : (univ.inf fun i : Fin n => claim i) = {fun _ => true} := by
    ext v
    simp [mem_inf, funext_iff, claim]
  rw [h, prob_singleton]
  simp [votes]

/-- **The paradox of the preface.** An author makes `n` independent claims, each with the
probability `c`, where `t ≤ c < 1` and `0 < t < 1`. If `n` is large enough, the author believes each
claim, does not believe their conjunction, and even believes that some claim is false. -/
theorem preface [Archimedean K] {c : K} (htc : t ≤ c) (hc : c < 1) (ht : 0 < t) : ∃ N : ℕ, ∀ n ≥ N,
    (∀ i : Fin n, Believes (votes c n) t (claim i)) ∧
      ¬ Believes (votes c n) t (univ.inf claim) ∧
        Believes (votes c n) t (univ.inf claim)ᶜ := by
  have h₀ : 0 ≤ c := ht.le.trans htc
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min ht (sub_pos.mpr (htc.trans_lt hc))) hc
  refine ⟨N, fun n hn => ?_⟩
  have h := (pow_le_pow_of_le_one h₀ hc.le hn).trans_lt hN
  refine ⟨fun i => by rw [Believes, prob_claim]; exact htc, ?_, ?_⟩
  · rw [Believes, prob_all_claims, not_le]
    exact h.trans_le (min_le_left _ _)
  · rw [Believes, prob_compl (isDistribution_votes h₀ hc.le n), prob_all_claims]
    linarith [h.trans_le (min_le_right _ _)]

end FormalEpistemology
