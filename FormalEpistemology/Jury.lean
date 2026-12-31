/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalEpistemology.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Condorcet's jury theorem

There are `n` voters. Each is right with probability `c`, their competence, independently of the
others. With `n = 2 k + 1` voters one side has a majority, and the question is how probable it is
that the majority is right.

## Main statements

* `votes c n`: the product distribution on `Fin n → Bool`, where `true` means that the voter is
  right.
* `majority c k`: the probability that more than half of `2 k + 1` voters are right.
* `majority_succ`: with two more voters it grows by
  `P(exactly k + 1 of 2 k + 1 are right) * (1 - c) * (2 c - 1)`.
* `strictMono_majority`, `tendsto_majority`: **Condorcet's jury theorem**. For `1/2 < c < 1` the
  majority gets better with each two voters that are added, and its probability to be right
  tends to 1.
* `strictAnti_majority`, `tendsto_majority_zero`: for `0 < c < 1/2` it gets worse and tends to 0.
* `majority_half`: for `c = 1/2` it is always `1/2`.

## References

* M. de Condorcet, *Essai sur l'application de l'analyse à la probabilité des décisions rendues à la
  pluralité des voix*, 1785
* D. Black, *The Theory of Committees and Elections*, 1958
* F. Dietrich and K. Spiekermann, *Jury Theorems*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace FormalEpistemology

open Finset

variable {K : Type*} [Field K]

/-- The distribution of `n` independent votes, each of which is right with probability `c`. -/
def votes (c : K) (n : ℕ) (v : Fin n → Bool) : K := ∏ i, if v i then c else 1 - c

/-- The number of voters who are right. -/
def correct {n : ℕ} (v : Fin n → Bool) : ℕ := #{i | v i}

/-- The probability that at least `j` of `n` voters are right. -/
def atLeast (c : K) (n j : ℕ) : K := prob (votes c n) {v | j ≤ correct v}

/-- The probability that exactly `j` of `n` voters are right. -/
def exactly (c : K) (n j : ℕ) : K := prob (votes c n) {v | correct v = j}

/-- The probability that a majority of `2 k + 1` voters is right. -/
def majority (c : K) (k : ℕ) : K := prob (votes c (2 * k + 1)) {v | 2 * k + 1 < 2 * correct v}

/-- A majority of `2 k + 1` voters is right iff at least `k + 1` of them are. -/
theorem majority_eq_atLeast (c : K) (k : ℕ) : majority c k = atLeast c (2 * k + 1) (k + 1) := by
  refine congrArg _ (filter_congr fun v _ => ?_)
  lia

/-! ### Adding a voter -/

/-- The number of voters who are right, after a voter is added. -/
theorem correct_cons {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    correct (Fin.cons b v : Fin (n + 1) → Bool) = (if b then 1 else 0) + correct v := by
  simp only [correct, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The probability of a list of votes is the product of that of the first vote and that of the
others. -/
theorem votes_cons (c : K) {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    votes c (n + 1) (Fin.cons b v : Fin (n + 1) → Bool) =
      (if b then c else 1 - c) * votes c n v := by
  simp only [votes, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- A sum over the votes of `n + 1` people, split by the vote of the first. -/
theorem sum_votes_succ (c : K) (n : ℕ) (X : (Fin (n + 1) → Bool) → K) :
    ∑ v, votes c (n + 1) v * X v =
      c * ∑ v, votes c n v * X (Fin.cons true v) +
        (1 - c) * ∑ v, votes c n v * X (Fin.cons false v) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, votes_cons, mul_sum, ite_true, Bool.false_eq_true, ite_false,
    mul_assoc]

/-- The probability that the votes have the property `P`, as a sum over all votes. -/
theorem prob_votes (c : K) (n : ℕ) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    prob (votes c n) {v | P v} = ∑ v, votes c n v * if P v then 1 else 0 := by
  simp [prob, sum_filter]

/-- The total probability is 1. -/
theorem sum_votes (c : K) (n : ℕ) : ∑ v, votes c n v = 1 := by
  induction n with
  | zero => simp [votes]
  | succ n ih =>
    have := sum_votes_succ c n fun _ => 1
    simp only [mul_one, ih] at this
    rw [this]
    ring

/-- At least 0 voters are right with probability 1. -/
theorem atLeast_zero (c : K) (n : ℕ) : atLeast c n 0 = 1 := by
  simp [atLeast, prob, sum_votes]

/-- At least `j + 1` of `n + 1` voters are right if the first one is right and at least `j` of the
others are, or if the first one is wrong and at least `j + 1` of the others are right. -/
theorem atLeast_succ (c : K) (n j : ℕ) :
    atLeast c (n + 1) (j + 1) = c * atLeast c n j + (1 - c) * atLeast c n (j + 1) := by
  simp only [atLeast, prob_votes, sum_votes_succ, correct_cons, ite_true, Bool.false_eq_true,
    ite_false, zero_add, add_comm 1, Nat.add_le_add_iff_right]

/-- At least `j` voters are right if exactly `j` are, or at least `j + 1`. -/
theorem atLeast_eq_add (c : K) (n j : ℕ) : atLeast c n j = exactly c n j + atLeast c n (j + 1) := by
  rw [atLeast, exactly, atLeast, ← prob_union_of_disjoint]
  · refine congrArg _ ?_
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union]
    lia
  · refine disjoint_filter.mpr fun v _ h => ?_
    lia

/-- The probability of exactly `j` right votes: the binomial distribution. -/
theorem exactly_eq (c : K) (n j : ℕ) (hj : j ≤ n) :
    exactly c n j = n.choose j * c ^ j * (1 - c) ^ (n - j) := by
  have key : ∀ v ∈ ({v | correct v = j} : Finset (Fin n → Bool)),
      votes c n v = c ^ j * (1 - c) ^ (n - j) := by
    intro v hv
    have hv : correct v = j := by simpa using hv
    have : #{i | ¬ v i = true} = n - j := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i = true)
      simp only [card_univ, Fintype.card_fin] at this
      rw [correct] at hv
      lia
    rw [votes, prod_ite, prod_const, prod_const, this, ← hv, correct]
  have hcard : #{v : Fin n → Bool | correct v = j} = n.choose j := by
    refine Eq.trans ?_ ((card_powersetCard j (univ : Finset (Fin n))).trans (by simp))
    refine card_bij' (fun v _ => ({i | v i} : Finset (Fin n))) (fun s _ i => decide (i ∈ s))
      ?_ ?_ ?_ ?_
    · intro v hv
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hv).2⟩
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _, by simpa [correct] using (mem_powersetCard.mp hs).2⟩
    · intro v _
      simp
    · intro s _
      simp
  rw [exactly, prob, sum_congr rfl key, sum_const, hcard, nsmul_eq_mul, mul_assoc]

/-- **Two more voters** change the result only if the first `2 k + 1` votes are decided by one vote.
This gives the difference of the two probabilities. -/
theorem majority_succ (c : K) (k : ℕ) : majority c (k + 1) =
    majority c k + exactly c (2 * k + 1) (k + 1) * (1 - c) * (2 * c - 1) := by
  have h : exactly c (2 * k + 1) k * c = exactly c (2 * k + 1) (k + 1) * (1 - c) := by
    rw [exactly_eq _ _ _ (by lia), exactly_eq _ _ _ (by lia), Nat.choose_symm_half,
      show 2 * k + 1 - k = k + 1 by lia, show 2 * k + 1 - (k + 1) = k by lia]
    ring
  have a₁ := atLeast_succ c (2 * k + 2) (k + 1)
  have a₂ := atLeast_succ c (2 * k + 1) k
  have a₃ := atLeast_succ c (2 * k + 1) (k + 1)
  have a₄ := atLeast_eq_add c (2 * k + 1) k
  have a₅ := atLeast_eq_add c (2 * k + 1) (k + 1)
  rw [majority_eq_atLeast, majority_eq_atLeast, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by lia]
  linear_combination a₁ + c * a₂ + (1 - c) * a₃ + c ^ 2 * a₄ - (1 - c) ^ 2 * a₅ + c * h

/-- The majority as a sum of binomial probabilities. -/
theorem majority_eq_sum (c : K) (k : ℕ) : majority c k =
    ∑ j ∈ Icc (k + 1) (2 * k + 1),
      (2 * k + 1).choose j * c ^ j * (1 - c) ^ (2 * k + 1 - j) := by
  have h : ∀ j ∈ Icc (k + 1) (2 * k + 1), exactly c (2 * k + 1) j =
      (2 * k + 1).choose j * c ^ j * (1 - c) ^ (2 * k + 1 - j) :=
    fun j hj => exactly_eq _ _ _ (mem_Icc.mp hj).2
  have hunion : ({v | k + 1 ≤ correct v} : Finset (Fin (2 * k + 1) → Bool)) =
      (Icc (k + 1) (2 * k + 1)).biUnion fun j => {v | correct v = j} := by
    ext v
    have : correct v ≤ 2 * k + 1 := (card_filter_le _ _).trans (by simp)
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
    exact ⟨fun h => ⟨_, ⟨h, this⟩, rfl⟩, fun ⟨_, h, h'⟩ => h' ▸ h.1⟩
  rw [← sum_congr rfl h, majority_eq_atLeast, atLeast, hunion, prob, sum_biUnion]
  · rfl
  · intro i _ j _ hij
    exact disjoint_filter.mpr fun v _ h h' => hij (h.symm.trans h')

/-- A single voter is right with the probability `c`. -/
@[simp]
theorem majority_zero (c : K) : majority c 0 = c := by
  simp [majority_eq_sum]

/-- If `c` is replaced by `1 - c`, right and wrong are exchanged. -/
theorem majority_one_sub (c : K) (k : ℕ) : majority (1 - c) k = 1 - majority c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : exactly (1 - c) (2 * k + 1) (k + 1) * c = exactly c (2 * k + 1) (k + 1) * (1 - c) := by
      rw [exactly_eq _ _ _ (by lia), exactly_eq _ _ _ (by lia),
        show 2 * k + 1 - (k + 1) = k by lia]
      ring
    rw [majority_succ, majority_succ, ih]
    linear_combination (1 - 2 * c) * h

/-! ### The theorem -/

variable [LinearOrder K] [IsStrictOrderedRing K] {c : K}

/-- If `0 ≤ c ≤ 1`, no list of votes has a negative probability. -/
theorem votes_nonneg (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (n : ℕ) : 0 ≤ votes c n := fun v =>
  prod_nonneg fun i _ => by split <;> linarith

/-- The votes have a probability distribution. -/
theorem isDistribution_votes (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (n : ℕ) : IsDistribution (votes c n) :=
  ⟨votes_nonneg h₀ h₁ n, sum_votes c n⟩

/-- If `0 < c < 1`, every number of right votes from `0` to `n` has a positive probability. -/
theorem exactly_pos (h₀ : 0 < c) (h₁ : c < 1) {n j : ℕ} (hj : j ≤ n) : 0 < exactly c n j := by
  rw [exactly_eq c n j hj]
  have := sub_pos.mpr h₁
  have := Nat.choose_pos hj
  positivity

/-- The probability that a majority is right is not negative. -/
theorem majority_nonneg (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (k : ℕ) : 0 ≤ majority c k :=
  prob_nonneg (votes_nonneg h₀ h₁ _) _

/-- The probability that a majority is right is at most 1. -/
theorem majority_le_one (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (k : ℕ) : majority c k ≤ 1 :=
  prob_le_one (isDistribution_votes h₀ h₁ _) _

/-- **Condorcet's jury theorem, first part.** If each voter is right with a probability above one
half, but not for certain, a larger jury is more probably right. -/
theorem strictMono_majority (h₀ : 1 / 2 < c) (h₁ : c < 1) : StrictMono (majority c) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h : 0 < c := by linarith
  have := exactly_pos h h₁ (show k + 1 ≤ 2 * k + 1 by lia)
  have := mul_pos (mul_pos this (sub_pos.mpr h₁)) (show 0 < 2 * c - 1 by linarith)
  rw [majority_succ]
  linarith

/-- In particular the majority is better than a single voter. -/
theorem lt_majority (h₀ : 1 / 2 < c) (h₁ : c < 1) {k : ℕ} (hk : 0 < k) : c < majority c k := by
  simpa using strictMono_majority h₀ h₁ hk

/-- Below one half a larger jury is less probably right. -/
theorem strictAnti_majority (h₀ : 0 < c) (h₁ : c < 1 / 2) : StrictAnti (majority c) := by
  intro k l h
  have := strictMono_majority (c := 1 - c) (by linarith) (by linarith) h
  rw [majority_one_sub, majority_one_sub] at this
  linarith

/-- At one half the size of the jury makes no difference. -/
theorem majority_half (k : ℕ) : majority (1 / 2 : K) k = 1 / 2 := by
  have := majority_one_sub (1 / 2 : K) k
  rw [show (1 : K) - 1 / 2 = 1 / 2 by norm_num] at this
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Certain voters give a certain majority. -/
theorem majority_one (k : ℕ) : majority (1 : K) k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [majority_succ, ih]; ring

/-- An explicit bound: the probability that the majority is wrong is at most
`2 (1 - c) (4 c (1 - c)) ^ k`. -/
theorem one_sub_majority_le (h₀ : 1 / 2 ≤ c) (h₁ : c ≤ 1) (k : ℕ) :
    1 - majority c k ≤ 2 * (1 - c) * (4 * (c * (1 - c))) ^ k := by
  have hd : 0 ≤ 1 - c := by linarith
  have hc : 0 ≤ c := by linarith
  rw [← majority_one_sub, majority_eq_sum]
  calc ∑ j ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose j : K) * (1 - c) ^ j * (1 - (1 - c)) ^ (2 * k + 1 - j)
      ≤ ∑ j ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : K) *
          ((1 - c) ^ (k + 1) * c ^ k) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj, hj'⟩ := mem_Icc.mp hj
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ k by lia)
        rw [mul_assoc, sub_sub_cancel, show 2 * (i + l) + 1 - (i + l + 1 + i) = l by lia]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc (1 - c) ^ (i + l + 1 + i) * c ^ l
            = (1 - c) ^ (i + l + 1) * ((1 - c) ^ i * c ^ l) := by ring
          _ ≤ (1 - c) ^ (i + l + 1) * (c ^ i * c ^ l) := by
              have : (1 - c) ^ i ≤ c ^ i := pow_le_pow_left₀ hd (by linarith) i
              have := pow_nonneg hd (i + l + 1)
              have := pow_nonneg hc l
              gcongr
          _ = _ := by ring
    _ ≤ 2 ^ (2 * k + 1) * ((1 - c) ^ (k + 1) * c ^ k) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h : ∑ j ∈ Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j ≤ 2 ^ (2 * k + 1) := by
          rw [← Nat.sum_range_choose]
          exact sum_le_sum_of_subset fun j hj => by simp at hj ⊢; lia
        exact_mod_cast h
    _ = 2 * (1 - c) * (4 * (c * (1 - c))) ^ k := by
        rw [mul_pow, mul_pow, pow_succ, pow_mul, show (2 : K) ^ 2 = 4 by norm_num]
        ring

end FormalEpistemology

namespace FormalEpistemology

open Filter Topology

variable {c : ℝ}

/-- **Condorcet's jury theorem, second part.** If each voter is right with a probability above one
half, the probability that the majority is right tends to 1 as the jury grows. -/
theorem tendsto_majority (h₀ : 1 / 2 < c) (h₁ : c ≤ 1) :
    Tendsto (majority c) atTop (𝓝 1) := by
  have hq : 0 ≤ 4 * (c * (1 - c)) := by
    have := sub_nonneg.mpr h₁
    positivity
  have hq' : 4 * (c * (1 - c)) < 1 := by nlinarith [mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₀)]
  have hlim : Tendsto (fun k => 1 - 2 * (1 - c) * (4 * (c * (1 - c))) ^ k) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (2 * (1 - c))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k => ?_)
    fun k => majority_le_one (by linarith) h₁ k
  have := one_sub_majority_le h₀.le h₁ k
  dsimp only
  linarith

/-- Below one half the probability that the majority is right tends to 0. -/
theorem tendsto_majority_zero (h₀ : 0 ≤ c) (h₁ : c < 1 / 2) :
    Tendsto (majority c) atTop (𝓝 0) := by
  have h := (tendsto_majority (c := 1 - c) (by linarith) (by linarith)).const_sub 1
  simpa [majority_one_sub] using h

end FormalEpistemology
