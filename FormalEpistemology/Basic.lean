/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite probability spaces

The points of a finite type `Ω` are the possible worlds, and an event or proposition is a
`Finset Ω`. A probability distribution is a function `p : Ω → K` with `p ω ≥ 0` whose values add up
to 1. Here `K` is an ordered field. With `K = ℚ` all quantities can be computed. This is why the
distributions are functions and not points of Mathlib's `Convexity.StdSimplex`, whose weights are
finitely supported functions; `isDistribution_iff` shows that the two notions agree.

* `IsDistribution p`: the function `p` is a probability distribution.
* `prob p A`: the probability of an event.
* `cond p A B`: the conditional probability `P(A | B)`. If `P(B) = 0` it is `0`, as division by zero
  is `0` in Lean. The theorems that need `P(B) > 0` assume it.
* `given p B`: the distribution that arises from `p` by conditioning on `B`.
* `expect p X`: the expectation of `X : Ω → K`.
* `evidence f s`: the event that the observation `f : Ω → S` has the value `s`. These events form a
  partition of `Ω`.
* `sum_prob_mul_cond`: the law of total probability.
-/

@[expose] public section

namespace FormalEpistemology

open Finset

variable {Ω S K : Type*} [Field K]

/-- A probability distribution on a finite type. -/
structure IsDistribution [Fintype Ω] [LE K] (p : Ω → K) : Prop where
  /-- No probability is negative. -/
  nonneg : 0 ≤ p
  /-- The probabilities add up to 1. -/
  sum_eq_one : ∑ ω, p ω = 1

/-- A distribution in the sense of this library is a point of Mathlib's standard simplex. -/
theorem isDistribution_iff [Fintype Ω] [LE K] {p : Ω → K} :
    IsDistribution p ↔ ∃ q : Convexity.StdSimplex K Ω, ⇑q.weights = p := by
  constructor
  · intro h
    exact ⟨⟨Finsupp.equivFunOnFinite.symm p, h.nonneg, by
      simpa [Finsupp.sum_fintype] using h.sum_eq_one⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.nonneg, by simpa [Finsupp.sum_fintype] using q.total⟩

/-- The probability of the event `A`. -/
def prob (p : Ω → K) (A : Finset Ω) : K := ∑ ω ∈ A, p ω

/-- The conditional probability `P(A | B)`. -/
def cond [DecidableEq Ω] (p : Ω → K) (A B : Finset Ω) : K := prob p (A ∩ B) / prob p B

/-- The distribution `p`, conditioned on the event `B`. -/
def given [DecidableEq Ω] (p : Ω → K) (B : Finset Ω) (ω : Ω) : K :=
  if ω ∈ B then p ω / prob p B else 0

/-- The expectation of a random variable. -/
def expect [Fintype Ω] (p : Ω → K) (X : Ω → K) : K := ∑ ω, p ω * X ω

/-- The event that the observation `f` has the value `s`. -/
def evidence [Fintype Ω] [DecidableEq S] (f : Ω → S) (s : S) : Finset Ω := {ω | f ω = s}

/-- A world is in the event `evidence f s` iff `s` is observed there. -/
@[simp]
theorem mem_evidence [Fintype Ω] [DecidableEq S] {f : Ω → S} {s : S} {ω : Ω} :
    ω ∈ evidence f s ↔ f ω = s := by simp [evidence]

/-! ### Probabilities -/

/-- The impossible event has probability 0. -/
@[simp]
theorem prob_empty (p : Ω → K) : prob p ∅ = 0 := rfl

/-- The probability of an event with one world is the probability of the world. -/
@[simp]
theorem prob_singleton (p : Ω → K) (ω : Ω) : prob p {ω} = p ω := sum_singleton _ _

section DecidableEq

variable [DecidableEq Ω] (p : Ω → K) (A B C : Finset Ω)

/-- The probabilities of events that exclude each other add up. -/
theorem prob_union_of_disjoint {A B : Finset Ω} (h : Disjoint A B) :
    prob p (A ∪ B) = prob p A + prob p B := sum_union h

/-- The probability of `A` is that of `A` with `B` plus that of `A` without `B`. -/
theorem prob_inter_add_sdiff : prob p (A ∩ B) + prob p (A \ B) = prob p A :=
  sum_inter_add_sum_sdiff A B p

/-- The probabilities of a union and an intersection have the same sum as those of the two
events. -/
theorem prob_union_add_inter : prob p (A ∪ B) + prob p (A ∩ B) = prob p A + prob p B :=
  sum_union_inter

/-- The probability as a sum over all worlds. -/
theorem prob_eq_sum [Fintype Ω] : prob p A = ∑ ω, if ω ∈ A then p ω else 0 := by
  simp [prob, sum_ite_mem]

/-- The probability of an event is the expectation of its indicator function. -/
theorem expect_ite [Fintype Ω] : expect p (fun ω => if ω ∈ A then 1 else 0) = prob p A := by
  simp [expect, prob_eq_sum]

end DecidableEq

variable [LinearOrder K] [IsStrictOrderedRing K]

section Order

variable {p : Ω → K}

/-- No event has a negative probability. -/
theorem prob_nonneg (hp : 0 ≤ p) (A : Finset Ω) : 0 ≤ prob p A := sum_nonneg fun ω _ => hp ω

/-- An event that follows from another is at least as probable. -/
theorem prob_mono (hp : 0 ≤ p) {A B : Finset Ω} (h : A ⊆ B) : prob p A ≤ prob p B :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hp ω

/-- An event is at least as probable as each of its worlds. -/
theorem le_prob (hp : 0 ≤ p) {A : Finset Ω} {ω : Ω} (h : ω ∈ A) : p ω ≤ prob p A :=
  single_le_sum (fun ω _ => hp ω) h

/-- An event has probability 0 if an event that follows from it has. -/
theorem prob_eq_zero_of_subset (hp : 0 ≤ p) {A B : Finset Ω} (h : A ⊆ B) (hB : prob p B = 0) :
    prob p A = 0 :=
  le_antisymm ((prob_mono hp h).trans_eq hB) (prob_nonneg hp A)

variable [Fintype Ω]

omit [IsStrictOrderedRing K] in
/-- The certain event has probability 1. -/
theorem prob_univ (hp : IsDistribution p) : prob p univ = 1 := hp.2

/-- No event has a probability above 1. -/
theorem prob_le_one (hp : IsDistribution p) (A : Finset Ω) : prob p A ≤ 1 :=
  (prob_mono hp.1 (subset_univ A)).trans_eq (prob_univ hp)

omit [IsStrictOrderedRing K] in
/-- The probability of the negation of `A` is `1 - P(A)`. -/
theorem prob_compl [DecidableEq Ω] (hp : IsDistribution p) (A : Finset Ω) :
    prob p Aᶜ = 1 - prob p A := by
  rw [eq_sub_iff_add_eq', ← prob_univ hp]
  exact sum_add_sum_compl A p

end Order

/-! ### Conditional probabilities -/

section Cond

variable [DecidableEq Ω] {p : Ω → K} {A B : Finset Ω}

/-- `P(A | B) P(B) = P(A ∩ B)`, also if `P(B) = 0`. -/
theorem cond_mul_prob (hp : 0 ≤ p) (A B : Finset Ω) :
    cond p A B * prob p B = prob p (A ∩ B) := by
  rcases eq_or_ne (prob p B) 0 with h | h
  · rw [h, mul_zero, prob_eq_zero_of_subset hp inter_subset_right h]
  · exact div_mul_cancel₀ _ h

/-- No conditional probability is negative. -/
theorem cond_nonneg (hp : 0 ≤ p) (A B : Finset Ω) : 0 ≤ cond p A B :=
  div_nonneg (prob_nonneg hp _) (prob_nonneg hp _)

/-- No conditional probability is above 1. -/
theorem cond_le_one (hp : 0 ≤ p) (A B : Finset Ω) : cond p A B ≤ 1 :=
  div_le_one_of_le₀ (prob_mono hp inter_subset_right) (prob_nonneg hp _)

/-- **Bayes' theorem**: `P(A | B) P(B) = P(B | A) P(A)`. -/
theorem cond_mul_prob_comm (hp : 0 ≤ p) (A B : Finset Ω) :
    cond p A B * prob p B = cond p B A * prob p A := by
  rw [cond_mul_prob hp, cond_mul_prob hp, inter_comm]

/-- Conditioning gives a probability distribution. -/
theorem isDistribution_given [Fintype Ω] (hp : 0 ≤ p) (hB : prob p B ≠ 0) :
    IsDistribution (given p B) := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold given
    split
    · exact div_nonneg (hp ω) (prob_nonneg hp B)
    · exact le_rfl
  · simp only [given, sum_ite_mem, univ_inter, ← sum_div]
    exact div_self hB

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The probabilities under the conditioned distribution are the conditional probabilities. -/
theorem prob_given (A : Finset Ω) : prob (given p B) A = cond p A B := by
  simp only [prob, given, sum_ite_mem, ← sum_div, cond]

end Cond

/-! ### Partitions -/

section Evidence

variable [Fintype Ω] [Fintype S] [DecidableEq S] (p : Ω → K) (f : Ω → S)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A sum over all worlds, grouped by the value of the observation. -/
theorem sum_evidence (X : Ω → K) : ∑ s, ∑ ω ∈ evidence f s, X ω = ∑ ω, X ω :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) X

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The probability of `A` is the sum of its probabilities together with each value of an
observation. -/
theorem sum_prob_inter_evidence [DecidableEq Ω] (A : Finset Ω) :
    ∑ s, prob p (A ∩ evidence f s) = prob p A := by
  rw [prob_eq_sum, ← sum_evidence f]
  refine sum_congr rfl fun s _ => ?_
  rw [prob, inter_comm, ← sum_ite_mem]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The probabilities of the values of an observation add up to the sum of all probabilities. -/
theorem sum_prob_evidence : ∑ s, prob p (evidence f s) = ∑ ω, p ω := sum_evidence f p

variable {p}

/-- **Total probability**: `P(A)` is the mean of the conditional probabilities `P(A | s)`. -/
theorem sum_prob_mul_cond [DecidableEq Ω] (hp : 0 ≤ p) (A : Finset Ω) :
    ∑ s, prob p (evidence f s) * cond p A (evidence f s) = prob p A := by
  simp only [mul_comm (prob p _), cond_mul_prob hp, sum_prob_inter_evidence]

end Evidence

end FormalEpistemology
