/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalEpistemology.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.TFAE

/-!
# Bayesian confirmation

The evidence `E` confirms the hypothesis `H` if it raises its probability: `P(H | E) > P(H)`.

## Main statements

* `confirms_tfae`: the difference, the ratio and the likelihood measures of confirmation, and
  that of Kemeny and Oppenheim, agree on whether `E` confirms `H`.
* `difference_ratio_disagree`, `difference_likelihood_disagree`, `ratio_likelihood_disagree`: they
  do not agree on which of two hypotheses is confirmed more.
* `confirms_of_subset`, `confirms_of_superset`: evidence that entails the hypothesis, or that is
  entailed by it, confirms it.
* `not_special_consequence`, `not_conjunction`, `not_consistency`: three conditions on confirmation
  that Bayesian confirmation violates. The first and the third are from Hempel's list.
* `confirms_everything`: a relation that satisfies the conditions on entailment, on special and on
  converse consequence lets every proposition confirm every other one.
* `ravens_sampled`, `black_raven_confirms`, `nonblack_nonraven_neutral`,
  `ravens_independent`: the paradox of the ravens under explicit assumptions, and
  `black_raven_disconfirms`: without assumptions a black raven can disconfirm.

## References

* C. G. Hempel, *Studies in the Logic of Confirmation*, Mind 54, 1945
* J. Kemeny and P. Oppenheim, *Degree of Factual Support*, Philosophy of Science 19, 1952
* I. J. Good, *The White Shoe is a Red Herring*, British Journal for the Philosophy of Science 17,
  1967
* V. Crupi, *Confirmation*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace FormalEpistemology

open Finset

variable {Ω K : Type*} [Fintype Ω] [DecidableEq Ω] [Field K]

/-! ### Measures of confirmation -/

/-- The difference measure: `P(H | E) - P(H)`. -/
def difference (p : Ω → K) (E H : Finset Ω) : K := cond p H E - prob p H

/-- The ratio measure: `P(H | E) / P(H)`. -/
def ratio (p : Ω → K) (E H : Finset Ω) : K := cond p H E / prob p H

/-- The likelihood measure: `P(E | H) / P(E | ¬H)`. It is undefined if `P(E | ¬H) = 0`; the value is
`0` then, and theorems about it exclude the case. -/
def likelihood (p : Ω → K) (E H : Finset Ω) : K := cond p E H / cond p E Hᶜ

/-- The measure of Kemeny and Oppenheim: `(P(E | H) - P(E | ¬H)) / (P(E | H) + P(E | ¬H))`. -/
def kemenyOppenheim (p : Ω → K) (E H : Finset Ω) : K :=
  (cond p E H - cond p E Hᶜ) / (cond p E H + cond p E Hᶜ)

variable [LinearOrder K] {p : Ω → K} {E H : Finset Ω}

/-- `E` confirms `H`: it raises the probability of `H`. -/
def Confirms (p : Ω → K) (E H : Finset Ω) : Prop := prob p H < cond p H E

/-- `E` disconfirms `H`: it lowers the probability of `H`. This is meant for `E` with a positive
probability. If `P(E) = 0`, then `P(H | E)` is 0 by convention, and the condition says only that
`P(H) > 0`. -/
def Disconfirms (p : Ω → K) (E H : Finset Ω) : Prop := cond p H E < prob p H

instance : Decidable (Confirms p E H) := inferInstanceAs (Decidable (_ < _))

instance : Decidable (Disconfirms p E H) := inferInstanceAs (Decidable (_ < _))

variable [IsStrictOrderedRing K]

omit [Fintype Ω] in
/-- `E` confirms `H` iff the two events are positively correlated: `P(H) P(E) < P(H ∩ E)`. -/
theorem confirms_iff (hE : 0 < prob p E) :
    Confirms p E H ↔ prob p H * prob p E < prob p (H ∩ E) := by
  rw [Confirms, cond, lt_div_iff₀ hE]

omit [Fintype Ω] in
/-- `E` disconfirms `H` iff the two events are negatively correlated: `P(H ∩ E) < P(H) P(E)`. -/
theorem disconfirms_iff (hE : 0 < prob p E) :
    Disconfirms p E H ↔ prob p (H ∩ E) < prob p H * prob p E := by
  rw [Disconfirms, cond, div_lt_iff₀ hE]

omit [Fintype Ω] in
/-- Confirmation is symmetric in the two events. -/
theorem confirms_comm (hE : 0 < prob p E) (hH : 0 < prob p H) :
    Confirms p E H ↔ Confirms p H E := by
  rw [confirms_iff hE, confirms_iff hH, mul_comm, inter_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The conditional probability of the negation of `H` is `1 - P(H | E)`. -/
theorem cond_compl (hE : prob p E ≠ 0) :
    cond p Hᶜ E = 1 - cond p H E := by
  rw [cond, cond, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hE, add_comm, inter_comm,
    inter_comm _ E, ← sdiff_eq_inter_compl]
  exact prob_inter_add_sdiff p E H

/-- `E` confirms the negation of `H` iff it disconfirms `H`. -/
theorem confirms_compl (hp : IsDistribution p) (hE : prob p E ≠ 0) :
    Confirms p E Hᶜ ↔ Disconfirms p E H := by
  rw [Confirms, Disconfirms, cond_compl hE, prob_compl hp]
  constructor <;> intro h <;> linarith

/-- `P(E)` is a mean of `P(E | H)` and `P(E | ¬H)`. -/
theorem prob_eq_cond_add_cond (hp : IsDistribution p) (E H : Finset Ω) :
    prob p E = cond p E H * prob p H + cond p E Hᶜ * (1 - prob p H) := by
  rw [← prob_compl hp, cond_mul_prob hp.1, cond_mul_prob hp.1, ← sdiff_eq_inter_compl]
  exact (prob_inter_add_sdiff p E H).symm

/-- `E` confirms `H` iff `E` is more probable given `H` than given `¬H`. -/
theorem confirms_iff_cond_lt (hp : IsDistribution p) (hE : 0 < prob p E) (hH : 0 < prob p H)
    (hH' : prob p H < 1) : Confirms p E H ↔ cond p E Hᶜ < cond p E H := by
  have h₁ := prob_eq_cond_add_cond hp E H
  have h₂ := cond_mul_prob hp.1 E H
  rw [confirms_iff hE, inter_comm, ← h₂, mul_comm, mul_lt_mul_iff_left₀ hH]
  constructor
  · intro h
    by_contra h'
    nlinarith
  · intro h
    nlinarith

/-- **Qualitative agreement.** The difference, ratio, likelihood and Kemeny–Oppenheim measures agree
on whether `E` confirms `H`. The assumptions exclude that a probability in question is `0`, or that
`H` is certain. -/
theorem confirms_tfae (hp : IsDistribution p) (hE : 0 < cond p E Hᶜ) (hH : 0 < prob p H)
    (hH' : prob p H < 1) :
    [Confirms p E H, 0 < difference p E H, 1 < ratio p E H, 1 < likelihood p E H,
      0 < kemenyOppenheim p E H].TFAE := by
  have hE' : 0 < prob p E := by
    have := prob_eq_cond_add_cond hp E H
    have := mul_nonneg (cond_nonneg hp.1 E H) hH.le
    have := mul_pos hE (sub_pos.mpr hH')
    linarith
  have hsum : 0 < cond p E H + cond p E Hᶜ := add_pos_of_nonneg_of_pos (cond_nonneg hp.1 _ _) hE
  tfae_have 1 ↔ 2 := sub_pos.symm
  tfae_have 1 ↔ 3 := (one_lt_div hH).symm
  tfae_have 1 ↔ 4 := (confirms_iff_cond_lt hp hE' hH hH').trans (one_lt_div hE).symm
  tfae_have 1 ↔ 5 := by
    rw [confirms_iff_cond_lt hp hE' hH hH', kemenyOppenheim, div_pos_iff_of_pos_right hsum, sub_pos]
  tfae_finish

/-- The likelihood measure and that of Kemeny and Oppenheim also agree on all comparisons. Two
hypotheses, two pieces of evidence and even two distributions can be compared. -/
theorem kemenyOppenheim_lt_iff {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {p' : Ω' → K}
    {E' H' : Finset Ω'} (hp : 0 ≤ p) (hp' : 0 ≤ p') (h : 0 < cond p E Hᶜ)
    (h' : 0 < cond p' E' H'ᶜ) :
    kemenyOppenheim p E H < kemenyOppenheim p' E' H' ↔ likelihood p E H < likelihood p' E' H' := by
  have hx := cond_nonneg hp E H
  have hx' := cond_nonneg hp' E' H'
  rw [kemenyOppenheim, kemenyOppenheim, likelihood, likelihood, div_lt_div_iff₀ (by positivity)
    (by positivity), div_lt_div_iff₀ h h']
  constructor <;> intro <;> nlinarith

/-! ### The measures order hypotheses differently -/

/-- A distribution on five worlds, for the comparison of measures. -/
def modelA : Fin 5 → ℚ := ![1 / 7, 1 / 7, 1 / 7, 1 / 7, 3 / 7]

/-- Another distribution on five worlds. -/
def modelB : Fin 5 → ℚ := ![1 / 7, 1 / 7, 2 / 7, 1 / 7, 2 / 7]

/-- `modelA` is a distribution. -/
theorem isDistribution_modelA : IsDistribution modelA :=
  ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩

/-- `modelB` is a distribution. -/
theorem isDistribution_modelB : IsDistribution modelB :=
  ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩

/-- **Ordinal disagreement**: the same evidence confirms `H` more than `H'` by the difference
measure, and less by the ratio measure. -/
theorem difference_ratio_disagree : ∃ p : Fin 5 → ℚ, IsDistribution p ∧ ∃ E H H' : Finset (Fin 5),
    Confirms p E H ∧ Confirms p E H' ∧ difference p E H' < difference p E H ∧
      ratio p E H < ratio p E H' :=
  ⟨modelA, isDistribution_modelA, {0, 1, 2}, {0, 1, 3}, {0}, by decide +kernel⟩

/-- **Ordinal disagreement** of the difference and the likelihood measure. -/
theorem difference_likelihood_disagree : ∃ p : Fin 5 → ℚ, IsDistribution p ∧
    ∃ E H H' : Finset (Fin 5), Confirms p E H ∧ Confirms p E H' ∧
      0 < cond p E Hᶜ ∧ 0 < cond p E H'ᶜ ∧ difference p E H' < difference p E H ∧
      likelihood p E H < likelihood p E H' :=
  ⟨modelA, isDistribution_modelA, {0, 1, 2}, {0, 1, 3}, {0}, by decide +kernel⟩

/-- **Ordinal disagreement** of the ratio and the likelihood measure. -/
theorem ratio_likelihood_disagree : ∃ p : Fin 5 → ℚ, IsDistribution p ∧
    ∃ E H H' : Finset (Fin 5), Confirms p E H ∧ Confirms p E H' ∧
      0 < cond p E Hᶜ ∧ 0 < cond p E H'ᶜ ∧ ratio p E H' < ratio p E H ∧
      likelihood p E H < likelihood p E H' :=
  ⟨modelB, isDistribution_modelB, {0, 1, 2}, {0}, {0, 2, 3}, by decide +kernel⟩

/-! ### Conditions on confirmation -/

omit [Fintype Ω] in
/-- **Entailment condition**: evidence that entails a hypothesis confirms it, if the hypothesis was
not certain. -/
theorem confirms_of_subset (hE : 0 < prob p E) (hH : prob p H < 1) (h : E ⊆ H) :
    Confirms p E H := by
  rw [confirms_iff hE, inter_eq_right.mpr h]
  exact mul_lt_of_lt_one_left hE hH

omit [Fintype Ω] in
/-- **Converse entailment**: a hypothesis is confirmed by its consequences, if they were not
certain. -/
theorem confirms_of_superset (hp : 0 ≤ p) (hH : 0 < prob p H) (hE : prob p E < 1) (h : H ⊆ E) :
    Confirms p E H := by
  rw [confirms_iff (hH.trans_le (prob_mono hp h)), inter_eq_left.mpr h]
  exact mul_lt_of_lt_one_right hH hE

omit [Fintype Ω] in
/-- If `E` confirms two hypotheses, it confirms their conjunction or their disjunction. -/
theorem Confirms.inter_or_union {H' : Finset Ω} (h : Confirms p E H) (h' : Confirms p E H') :
    Confirms p E (H ∩ H') ∨ Confirms p E (H ∪ H') := by
  by_contra! hcon
  obtain ⟨h₁, h₂⟩ := hcon
  simp only [Confirms, not_lt] at *
  have e₁ := prob_union_add_inter p H H'
  have e₂ : cond p (H ∪ H') E + cond p (H ∩ H') E = cond p H E + cond p H' E := by
    simp only [cond, ← add_div]
    rw [union_inter_distrib_right, inter_inter_distrib_right, prob_union_add_inter]
  linarith

/-- **Special consequence fails**: `E` can confirm `H` and not a logical consequence `H'` of `H`; it
can even disconfirm `H'`. -/
theorem not_special_consequence : ∃ p : Fin 5 → ℚ, IsDistribution p ∧
    ∃ E H H' : Finset (Fin 5), Confirms p E H ∧ H ⊆ H' ∧ Disconfirms p E H' :=
  ⟨modelA, isDistribution_modelA, {0, 1, 2}, {0}, {0, 3, 4}, by decide +kernel⟩

/-- **The conjunction condition fails**: `E` can confirm two hypotheses and disconfirm their
conjunction, although the conjunction is possible given `E`. -/
theorem not_conjunction : ∃ p : Fin 5 → ℚ, IsDistribution p ∧
    ∃ E H H' : Finset (Fin 5), Confirms p E H ∧ Confirms p E H' ∧ 0 < cond p (H ∩ H') E ∧
      Disconfirms p E (H ∩ H') :=
  ⟨fun _ => 1 / 5, ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩, {0, 1, 2}, {0, 1, 3},
    {0, 2, 3}, by decide +kernel⟩

/-- **The consistency condition fails**: `E` can confirm two hypotheses that exclude each other. -/
theorem not_consistency : ∃ p : Fin 5 → ℚ, IsDistribution p ∧
    ∃ E H H' : Finset (Fin 5), Confirms p E H ∧ Confirms p E H' ∧ H ∩ H' = ∅ :=
  ⟨modelA, isDistribution_modelA, {0, 1, 2}, {0}, {1}, by decide +kernel⟩

omit [Fintype Ω] in
/-- **Hempel's observation**: no useful relation of confirmation satisfies the entailment condition,
the special consequence condition and the converse consequence condition together. Every proposition
would confirm every other one. -/
theorem confirms_everything (C : Finset Ω → Finset Ω → Prop)
    (entailment : ∀ E H, E ⊆ H → C E H)
    (special : ∀ E H H', C E H → H ⊆ H' → C E H')
    (converse : ∀ E H H', C E H → H' ⊆ H → C E H') (E H : Finset Ω) : C E H :=
  special E (E ∩ H) H (converse E E (E ∩ H) (entailment E E subset_rfl) inter_subset_left)
    inter_subset_right

/-! ### The ravens

An object is drawn. `R` is the event that it is a raven, `B` that it is black, and `H` the
hypothesis that all ravens are black. In a world where `H` is true, a raven that is drawn is black:
`H ∩ R ⊆ B`. -/

section Ravens

variable {R B : Finset Ω}

omit [Fintype Ω] in
/-- **Sampling ravens.** If it is known that the object is a raven, that it is black confirms `H`:
`P(H | R ∩ B) > P(H | R)`. By how much depends on how probable it was that the raven is black:
`P(H | R ∩ B) = P(H | R) / P(B | R)`. -/
theorem ravens_sampled (hp : 0 ≤ p) (h : H ∩ R ⊆ B) (hH : 0 < prob p (H ∩ R))
    (hR : 0 < prob p (R \ B)) : cond p H R < cond p H (R ∩ B) ∧
      cond p H (R ∩ B) = cond p H R / cond p B R := by
  have h₁ := prob_inter_add_sdiff p R B
  have hRB : 0 < prob p (R ∩ B) := hH.trans_le (prob_mono hp fun ω hω =>
    mem_inter.mpr ⟨(mem_inter.mp hω).2, h hω⟩)
  have hR' : 0 < prob p R := by linarith
  have h₂ : H ∩ (R ∩ B) = H ∩ R := by
    rw [← inter_assoc, inter_eq_left.mpr h]
  constructor
  · rw [cond, cond, h₂]
    exact div_lt_div_of_pos_left hH hRB (by linarith)
  · rw [cond, cond, cond, h₂, inter_comm B]
    field_simp

/-- The same for sampling things that are not black: that the object is no raven confirms `H`. This
is `ravens_sampled` for the contrapositive, "everything that is not black is not a raven". -/
theorem nonblack_sampled (hp : 0 ≤ p) (h : H ∩ R ⊆ B) (hH : 0 < prob p (H ∩ Bᶜ))
    (hR : 0 < prob p (Bᶜ \ Rᶜ)) : cond p H Bᶜ < cond p H (Bᶜ ∩ Rᶜ) ∧
      cond p H (Bᶜ ∩ Rᶜ) = cond p H Bᶜ / cond p Rᶜ Bᶜ :=
  ravens_sampled hp (fun _ hω => mem_compl.mpr fun hR' =>
    (mem_compl.mp (mem_inter.mp hω).2) (h (mem_inter.mpr ⟨(mem_inter.mp hω).1, hR'⟩))) hH hR

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- An event is split into ravens, black things that are not ravens, and the rest. -/
theorem three_cells (p : Ω → K) (A R B : Finset Ω) : prob p A =
    prob p (A ∩ R) + prob p (A ∩ (Rᶜ ∩ B)) + prob p (A ∩ (Rᶜ ∩ Bᶜ)) := by
  rw [← prob_inter_add_sdiff p A R, ← prob_inter_add_sdiff p (A \ R) B, ← add_assoc]
  congr 3 <;> ext ω <;> simp only [mem_inter, mem_sdiff, mem_compl] <;> tauto

/-- **A black raven confirms** that all ravens are black, if the hypothesis is not relevant to
whether the object is a raven, and a raven that is not black is possible. -/
theorem black_raven_confirms (hp : IsDistribution p) (h : H ∩ R ⊆ B) (hH : 0 < prob p H)
    (hR : 0 < prob p (R \ B)) (h₁ : cond p R H = prob p R) : Confirms p (R ∩ B) H := by
  have e := prob_inter_add_sdiff p R B
  have hR' : 0 < prob p R := hR.trans_le (prob_mono hp.1 sdiff_subset)
  have e₂ : prob p (H ∩ (R ∩ B)) = prob p R * prob p H := by
    rw [← h₁, cond_mul_prob hp.1, ← inter_assoc, inter_eq_left.mpr h, inter_comm]
  have hRB : 0 < prob p (R ∩ B) :=
    (e₂ ▸ mul_pos hR' hH).trans_le (prob_mono hp.1 inter_subset_right)
  rw [confirms_iff hRB, e₂, mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith) hH

/-- **Something that is neither black nor a raven is neutral**, if the hypothesis is relevant
neither to whether the object is a raven nor to whether it is a black thing other than a raven.
Together with `black_raven_confirms` this separates the two kinds of evidence. The observation is
attributed to M. Coakley in Crupi's article. -/
theorem nonblack_nonraven_neutral (hp : IsDistribution p) (hRB : prob p (Rᶜ ∩ Bᶜ) ≠ 0)
    (h₁ : cond p R H = prob p R) (h₂ : cond p (Rᶜ ∩ B) H = prob p (Rᶜ ∩ B)) :
    cond p H (Rᶜ ∩ Bᶜ) = prob p H := by
  have e₁ : prob p (H ∩ R) = prob p R * prob p H := by rw [← h₁, cond_mul_prob hp.1, inter_comm]
  have e₂ : prob p (H ∩ (Rᶜ ∩ B)) = prob p (Rᶜ ∩ B) * prob p H := by
    rw [← h₂, cond_mul_prob hp.1, inter_comm]
  have e₃ := three_cells p H R B
  have e₄ := three_cells p univ R B
  simp only [univ_inter, prob_univ hp] at e₄
  rw [cond, div_eq_iff hRB]
  linear_combination -e₃ - e₁ - e₂ + prob p H * e₄

/-- **Independent sampling.** Suppose that `H` is relevant neither to whether the object is a raven
nor to whether it is black. Then a black raven and an object that is neither black nor a raven
both confirm `H`, and the black raven confirms it more iff ravens are rarer than things that are not
black. -/
theorem ravens_independent (hp : IsDistribution p) (h : H ∩ R ⊆ B) (hH : 0 < prob p H)
    (hR : 0 < prob p (R \ B)) (h₁ : cond p R H = prob p R) (h₂ : cond p B H = prob p B) :
    Confirms p (R ∩ B) H ∧ Confirms p (Rᶜ ∩ Bᶜ) H ∧
      (cond p H (Rᶜ ∩ Bᶜ) < cond p H (R ∩ B) ↔ prob p R < prob p Bᶜ) := by
  have hconf := black_raven_confirms hp h hH hR h₁
  -- the probabilities of the two observations
  have a₁ : prob p (R ∩ B) = prob p R - prob p (R \ B) := by
    linarith [prob_inter_add_sdiff p R B]
  have a₂ : prob p (Rᶜ ∩ Bᶜ) = prob p Bᶜ - prob p (R \ B) := by
    have := prob_inter_add_sdiff p Bᶜ R
    rw [show Bᶜ ∩ R = R \ B by ext ω; simp; tauto,
      show Bᶜ \ R = Rᶜ ∩ Bᶜ by ext ω; simp; tauto] at this
    linarith
  -- and jointly with `H`
  have e₁ : prob p (H ∩ R) = prob p R * prob p H := by rw [← h₁, cond_mul_prob hp.1, inter_comm]
  have e₂ : prob p (H ∩ B) = prob p B * prob p H := by rw [← h₂, cond_mul_prob hp.1, inter_comm]
  have b₁ : prob p (H ∩ (R ∩ B)) = prob p H * prob p R := by
    rw [← inter_assoc, inter_eq_left.mpr h, e₁, mul_comm]
  have b₂ : prob p (H ∩ (Rᶜ ∩ Bᶜ)) = prob p H * prob p Bᶜ := by
    have c₁ := three_cells p H R B
    have c₂ := prob_inter_add_sdiff p (H ∩ B) R
    rw [show H ∩ B ∩ R = H ∩ R by rw [inter_right_comm, inter_eq_left.mpr h],
      show (H ∩ B) \ R = H ∩ (Rᶜ ∩ B) by ext ω; simp; tauto] at c₂
    rw [prob_compl hp]
    linarith
  have hRB : 0 < prob p (R ∩ B) := by
    refine lt_of_lt_of_le (b₁ ▸ mul_pos hH ?_) (prob_mono hp.1 inter_subset_right)
    exact hR.trans_le (prob_mono hp.1 sdiff_subset)
  have hRB' : 0 < prob p (Rᶜ ∩ Bᶜ) := by
    refine lt_of_lt_of_le (b₂ ▸ mul_pos hH ?_) (prob_mono hp.1 inter_subset_right)
    exact hR.trans_le (prob_mono hp.1 fun ω hω => mem_compl.mpr (mem_sdiff.mp hω).2)
  refine ⟨hconf, ?_, ?_⟩
  · rw [confirms_iff hRB', b₂]
    exact mul_lt_mul_of_pos_left (by linarith) hH
  · rw [cond, cond, b₁, b₂, div_lt_div_iff₀ hRB' hRB, a₁, a₂]
    constructor
    · intro h'
      by_contra! hle
      nlinarith [mul_pos hH hR, mul_le_mul_of_nonneg_left hle (mul_pos hH hR).le]
    · intro h'
      nlinarith [mul_lt_mul_of_pos_left h' (mul_pos hH hR)]

end Ravens

/-- **A black raven can disconfirm** that all ravens are black. In this model, after an idea of
Good, there are many more black ravens in the worlds where some raven is not black. The five
cases are, in this order: a black raven or another object, if all ravens are black; and a
black raven, a white raven or another object, if not. -/
theorem black_raven_disconfirms : ∃ p : Fin 5 → ℚ, IsDistribution p ∧
    ∃ H R B : Finset (Fin 5), H ∩ R ⊆ B ∧ 0 < prob p (H ∩ R) ∧ 0 < prob p (R \ B) ∧
      Disconfirms p (R ∩ B) H :=
  ⟨![1 / 20, 9 / 20, 8 / 20, 1 / 20, 1 / 20],
    ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩, {0, 1}, {0, 2, 3}, {0, 2},
    by decide +kernel⟩

end FormalEpistemology
