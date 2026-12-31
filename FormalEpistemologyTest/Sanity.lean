/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalEpistemology
import Mathlib.Tactic.FinCases

/-! Sanity checks: positive and negative instances of the definitions, models that meet the
hypotheses of the main theorems, and examples that show that hypotheses are needed. -/

namespace FormalEpistemologyTest.Sanity

open FormalEpistemology Finset

/-! ### Distributions -/

example : IsDistribution (fun _ : Fin 6 => (1 / 6 : ℚ)) :=
  ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩

/-- The values have the sum 1, but one is negative. -/
example : ¬ IsDistribution (![2, -1] : Fin 2 → ℚ) := fun h => by
  have := h.1 1
  revert this
  decide +kernel

/-- There is no distribution on the empty space. -/
example (p : Fin 0 → ℚ) : ¬ IsDistribution p := fun h => by simpa using h.2

/-- A conditional probability on an event of probability 0 is 0 in Lean, by division by zero. -/
example : cond (![1, 0] : Fin 2 → ℚ) univ {1} = 0 := by decide +kernel

/-! ### Confirmation -/

/-- A fair die. -/
def die : Fin 6 → ℚ := fun _ => 1 / 6

/-- That the number is even (the faces 1, 3 and 5 here stand for 2, 4 and 6) confirms that it is not
the lowest, disconfirms that it is the lowest, and is neutral to its being one of the lowest two. -/
example : Confirms die {1, 3, 5} {0}ᶜ ∧ Disconfirms die {1, 3, 5} {0} ∧
    ¬ Confirms die {1, 3, 5} {0, 1} ∧ ¬ Disconfirms die {1, 3, 5} {0, 1} := by
  unfold Confirms Disconfirms
  decide +kernel

/-- The hypotheses of `confirms_tfae` can be met, and all its measures are then above their neutral
values. -/
example : 0 < cond die {1, 3, 5} ({1, 3} : Finset (Fin 6))ᶜ ∧ 0 < prob die {1, 3} ∧
    prob die {1, 3} < 1 ∧ difference die {1, 3, 5} {1, 3} = 1 / 3 ∧
    ratio die {1, 3, 5} {1, 3} = 2 ∧ likelihood die {1, 3, 5} {1, 3} = 4 ∧
    kemenyOppenheim die {1, 3, 5} {1, 3} = 3 / 5 := by decide +kernel

/-- If the evidence excludes the negation of the hypothesis, the likelihood ratio is 0 in Lean, by
division by zero. This is why `confirms_tfae` assumes `P(E | ¬H) > 0`. -/
example : Confirms die {1} {1, 3} ∧ likelihood die {1} {1, 3} = 0 := by
  unfold Confirms
  decide +kernel

/-! ### Ravens

The worlds are pairs: is the law true, and which object is seen (a black raven, a raven that is not
black, a black shoe, a white shoe). -/

def ravens : Bool × Fin 4 → ℚ
  | (true, 0) => 2 / 20
  | (true, 1) => 0
  | (true, 2) => 3 / 20
  | (true, 3) => 5 / 20
  | (false, 0) => 1 / 20
  | (false, 1) => 1 / 20
  | (false, 2) => 3 / 20
  | (false, 3) => 5 / 20

/-- The law, without the impossible world in which it is true and a raven is not black. -/
def law : Finset (Bool × Fin 4) := {ω | ω.1 ∧ ω.2 ≠ 1}
def raven : Finset (Bool × Fin 4) := {ω | ω.2 = 0 ∨ ω.2 = 1}
def isBlack : Finset (Bool × Fin 4) := {ω | ω.2 = 0 ∨ ω.2 = 2}

/-- The hypotheses of `black_raven_confirms` and `nonblack_nonraven_neutral` can be met together. -/
example : law ∩ raven ⊆ isBlack ∧ 0 < prob ravens law ∧ 0 < prob ravens (raven \ isBlack) ∧
    cond ravens raven law = prob ravens raven ∧
    cond ravens (ravenᶜ ∩ isBlack) law = prob ravens (ravenᶜ ∩ isBlack) ∧
    prob ravens (ravenᶜ ∩ isBlackᶜ) ≠ 0 := by decide +kernel

/-- So a black raven confirms the law and a white shoe is neutral. -/
example : cond ravens law (raven ∩ isBlack) = 2 / 3 ∧ prob ravens law = 1 / 2 ∧
    cond ravens law (ravenᶜ ∩ isBlackᶜ) = 1 / 2 := by decide +kernel

/-- The hypotheses of `ravens_independent` can be met: the law does not change how probable ravens
and black things are. Four cells for each truth value of the law, in units of 1/40. -/
def ravens₂ : Bool × Fin 4 → ℚ
  | (true, 0) => 4 / 40
  | (true, 1) => 0
  | (true, 2) => 6 / 40
  | (true, 3) => 10 / 40
  | (false, 0) => 2 / 40
  | (false, 1) => 2 / 40
  | (false, 2) => 8 / 40
  | (false, 3) => 8 / 40

example : IsDistribution ravens₂ ∧ law ∩ raven ⊆ isBlack ∧ 0 < prob ravens₂ law ∧
    0 < prob ravens₂ (raven \ isBlack) ∧ cond ravens₂ raven law = prob ravens₂ raven ∧
    cond ravens₂ isBlack law = prob ravens₂ isBlack :=
  ⟨⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- Both kinds of object confirm the law, and the black raven does so more. -/
example : prob ravens₂ law = 1 / 2 ∧ cond ravens₂ law (raven ∩ isBlack) = 2 / 3 ∧
    cond ravens₂ law (ravenᶜ ∩ isBlackᶜ) = 5 / 9 := by decide +kernel

/-! ### Knowledge and agreement -/

/-- Knowledge: an agent who sees whether the die shows more than 3 knows at 4 (the face 5) that it
shows more than 2, but does not know that it shows more than 4. -/
example : (4 : Fin 6) ∈ Knows (Setoid.ker fun ω : Fin 6 => decide (3 ≤ ω)) {ω | 2 ≤ ω} ∧
    (4 : Fin 6) ∉ Knows (Setoid.ker fun ω : Fin 6 => decide (3 ≤ ω)) {ω | 4 ≤ ω} := by
  constructor
  · intro ω' (h : decide _ = decide _)
    change 2 ≤ ω'
    revert ω'
    decide
  · intro h
    have : (4 : Fin 6) ≤ 3 := h 3 (show decide _ = decide _ by decide)
    revert this
    decide

/-- A case in which posteriors are common knowledge, so that `agreement` applies: two agents who
both see whether the die shows more than 3. -/
example : (4 : Fin 6) ∈ CommonKnowledge
    (fun _ : Bool => Setoid.ker fun ω : Fin 6 => decide (3 ≤ ω))
    {ω' | ∀ _ : Bool, cond die {4, 5} (evidence (fun ω : Fin 6 => decide (3 ≤ ω))
      (decide (3 ≤ ω'))) = 2 / 3} := by
  rw [CommonKnowledge, iSup_const]
  intro ω' (h : decide _ = decide _) _
  revert ω'
  decide +kernel

/-- **A common prior is needed.** With different priors two agents without any evidence can have
different posteriors as common knowledge: each event that is certain is common knowledge. -/
example : cond (![1 / 2, 1 / 2] : Fin 2 → ℚ) {0} univ = 1 / 2 ∧
    cond (![1 / 3, 2 / 3] : Fin 2 → ℚ) {0} univ = 1 / 3 ∧
    CommonKnowledge (fun _ : Bool => (⊤ : Setoid (Fin 2))) Set.univ = Set.univ :=
  ⟨by decide +kernel, by decide +kernel, Set.eq_univ_of_forall fun _ _ _ => trivial⟩

/-! ### Juries -/

/-- At competence 1/2 nothing changes, at 1 the majority is always right. -/
example : majority (1 / 2 : ℚ) 2 = 1 / 2 ∧ majority (1 : ℚ) 2 = 1 :=
  ⟨majority_half 2, majority_one 2⟩

/-- The increment formula, checked against the definition. -/
example : majority (3 / 5 : ℚ) 2 - majority (3 / 5) 1 =
    exactly (3 / 5 : ℚ) 3 2 * (1 - 3 / 5) * (2 * (3 / 5) - 1) := by decide +kernel

/-! ### Accuracy -/

/-- Coherence is about the listed events only: 3/5 and 3/5 are coherent for two independent
events. -/
example : Coherent (fun i => if i then {0, 1} else {0, 2} : Bool → Finset (Fin 3))
    (fun _ => (3 / 5 : ℚ)) := by
  refine ⟨![1 / 5, 2 / 5, 2 / 5], ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

/-- The credences 1, 1 in two events that exclude each other are dominated, as
`exists_coherent_dominating` says. -/
example : ∃ c' : Bool → ℝ, Coherent (fun i : Bool => {i}) c' ∧
    ∀ ω, brier (fun i : Bool => {i}) c' ω < brier (fun i : Bool => {i}) (fun _ => (1 : ℝ)) ω := by
  refine exists_coherent_dominating ?_
  rintro ⟨p, hp, h⟩
  have h₁ := h true
  have h₂ := h false
  have h₃ := hp.2
  simp only [prob_singleton, Fintype.sum_bool] at h₁ h₂ h₃
  linarith

/-- The Brier score is a penalty: the truth values themselves have the score 0. -/
example (A : Fin 3 → Finset (Fin 6)) (ω : Fin 6) :
    brier A (fun i => (truthValue (A i) ω : ℚ)) ω = 0 := by simp [brier]

/-- The absolute score is not strictly proper: for an event of probability 2/3 the credence 1 has a
smaller expected penalty than 2/3. This is why the theorems are about the squared distance. -/
example : (2 / 3 : ℚ) * |1 - 1| + 1 / 3 * |1 - 0| <
    2 / 3 * |2 / 3 - 1| + 1 / 3 * |2 / 3 - 0| := by decide +kernel

/-! ### Information -/

/-- Good's theorem is about agents who condition. If the agent follows a bad plan after the
observation, the observation can do harm: here the agent does the opposite of what is best. -/
example : let p : Bool → ℚ := fun _ => 1 / 2
    let u : Bool → Bool → ℚ := fun a ω => if a = ω then 1 else 0
    uninformed p u = 1 / 2 ∧ informed p u (fun ω => ω) = 1 ∧
      expect p (fun ω => u (!ω) ω) = 0 := by decide +kernel

/-- Reflection needs a positive probability: 2 is never a posterior, and the conditional probability
on the empty event is 0 in Lean. -/
example : cond die {0} ({ω | posterior die (fun ω => decide (3 ≤ ω)) {0} ω = 2} : Finset (Fin 6)) =
    0 := by decide +kernel

/-! ### Belief -/

/-- Two believed events with a conjunction that is not believed. -/
example : Believes (threeWorlds (1 / 2 : ℚ)) (3 / 4) {0, 1} ∧
    Believes (threeWorlds (1 / 2 : ℚ)) (3 / 4) {0, 2} ∧
    ¬ Believes (threeWorlds (1 / 2 : ℚ)) (3 / 4) ({0, 1} ∩ {0, 2}) := by decide +kernel

/-- Believed events can even exclude each other, if the threshold is at most 1/2. -/
example : Believes die (1 / 2) {0, 1, 2} ∧ Believes die (1 / 2) {3, 4, 5} := by decide +kernel

/-- The bound in `exists_mem_of_believes` can be met: three beliefs with the threshold 5/6. -/
example : ∃ ω, 0 < die ω ∧ ∀ i ∈ (univ : Finset (Fin 3)), ω ∈ ({Fin.castLE (by decide) i}ᶜ :
    Finset (Fin 6)) :=
  exists_mem_of_believes (t := 5 / 6) ⟨by rw [Pi.le_def]; decide +kernel, by decide +kernel⟩ _ _
    (by decide +kernel) (by norm_num)

/-! ### Conditioning and expectation -/

/-- After the observation that the number is even, the three even faces have the probability 1/3 and
the others 0. -/
example : (given die {1, 3, 5}) = ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3] := by decide +kernel

/-- Conditioning on what is certain changes nothing. Conditioning on the empty event does not give a
distribution. -/
example : (given die univ) = die ∧ (given die ∅) = 0 := by decide +kernel

/-- The mean of a die is 7/2, and 5 if it shows more than 3. -/
example : expect die (fun ω => ω.val + 1) = 7 / 2 ∧
    condExpect die (fun ω => ω.val + 1) {3, 4, 5} = 5 := by decide +kernel

/-! ### The models that separate the measures -/

/-- The evidence in both models is `{0, 1, 2}`. In `modelA` the difference is larger for `{0, 1,
3}`, and the ratio and the likelihood ratio are larger for `{0}`. -/
example : [{0, 1, 3}, {0}].map (difference modelA {0, 1, 2}) = [5 / 21, 4 / 21] ∧
    [{0, 1, 3}, {0}].map (ratio modelA {0, 1, 2}) = [14 / 9, 7 / 3] ∧
    [{0, 1, 3}, {0}].map (likelihood modelA {0, 1, 2}) = [8 / 3, 3] := by decide +kernel

/-- In `modelB` the ratio is larger for `{0}`, and the likelihood ratio for `{0, 2, 3}`. -/
example : [{0}, {0, 2, 3}].map (ratio modelB {0, 1, 2}) = [7 / 4, 21 / 16] ∧
    [{0}, {0, 2, 3}].map (likelihood modelB {0, 1, 2}) = [2, 9 / 4] := by decide +kernel

/-! ### Common knowledge as a fixed point -/

/-- Two agents and three worlds: the first cannot tell `0` from `1`, the second `1` from `2`. -/
def line (b : Bool) : Setoid (Fin 3) :=
  Setoid.ker fun ω => if b then decide (ω = 2) else decide (ω = 0)

instance (b : Bool) (ω ω' : Fin 3) : Decidable (line b ω ω') :=
  inferInstanceAs (Decidable ((if b then decide (ω = 2) else decide (ω = 0)) =
    if b then decide (ω' = 2) else decide (ω' = 0)))

/-- One step takes `{0, 1}` to what is in it and known to everybody to be in it: only `0`. The next
step takes `{0}` to the empty set. So nobody has common knowledge of `{0, 1}`, although at `0`
everybody knows it. -/
example : commonStep line {0, 1} {0, 1} = {0} ∧ commonStep line {0, 1} {0} = ∅ ∧
    CommonKnowledge line {0, 1} = ∅ := by
  have h₁ : commonStep line {0, 1} {0, 1} = {0} := by
    ext ω
    change ω ∈ ({0, 1} : Set (Fin 3)) ∩ Everybody line _ ↔ _
    simp only [Set.mem_inter_iff, mem_everybody]
    revert ω
    decide
  have h₂ : commonStep line {0, 1} {0} = ∅ := by
    ext ω
    change ω ∈ ({0, 1} : Set (Fin 3)) ∩ Everybody line _ ↔ _
    simp only [Set.mem_inter_iff, mem_everybody]
    revert ω
    decide
  refine ⟨h₁, h₂, Set.subset_empty_iff.mp ?_⟩
  -- the greatest fixed point is below its images under the steps
  rw [commonKnowledge_eq_gfp]
  have h₀ : (commonStep line {0, 1}).gfp ≤ {0, 1} := by
    rw [← OrderHom.map_gfp]
    exact Set.inter_subset_left
  calc (commonStep line {0, 1}).gfp = commonStep line {0, 1} (commonStep line {0, 1}
        (commonStep line {0, 1} (commonStep line {0, 1}).gfp)) := by simp only [OrderHom.map_gfp]
    _ ≤ commonStep line {0, 1} (commonStep line {0, 1} (commonStep line {0, 1} {0, 1})) :=
        (commonStep line {0, 1}).mono ((commonStep line {0, 1}).mono
          ((commonStep line {0, 1}).mono h₀))
    _ ≤ ∅ := by
        rw [h₁, h₂]
        exact fun ω h => h.1.elim (fun h' => (mem_everybody.mp h.2 true ω rfl).elim)
          fun h' => (mem_everybody.mp h.2 true ω rfl).elim

/-- What is certain is common knowledge, and it is a fixed point of the step. -/
example : commonStep line Set.univ Set.univ = Set.univ ∧
    CommonKnowledge line Set.univ = Set.univ :=
  ⟨Set.eq_univ_of_forall fun _ => ⟨trivial, mem_everybody.mpr fun _ _ _ => trivial⟩,
    Set.eq_univ_of_forall fun _ _ _ => trivial⟩

/-! ### Plans and scores -/

/-- A coin is thrown, and the proposition is that it shows heads. Four plans with their expected
scores: to believe what one sees, 0; to keep the credence 1/2, 1/4; to believe the opposite, 1; and
to be certain of heads whatever one sees, 1/2. -/
example : [fun s _ => if s then 1 else 0, fun _ _ => 1 / 2, fun s _ => if s then 0 else 1,
      fun _ _ => 1].map (planScore (fun _ : Bool => (1 / 2 : ℚ))
        (fun _ : Unit => {true}) fun ω => ω) = [0, 1 / 4, 1, 1 / 2] := by decide +kernel

/-- An agent who sees nothing has only one credence, and the expected score of the plan is that of
the credence. -/
example (c : ℚ) : planScore die (fun _ : Unit => {4, 5}) (fun _ => ()) (fun _ _ => c) =
    expect die (brier (fun _ : Unit => {4, 5}) fun _ => c) := rfl

/-- For an event and its negation, the coherent credences are the pairs of numbers that are not
negative and have the sum 1. -/
theorem mem_coherentSet_iff (c : EuclideanSpace ℝ Bool) :
    c ∈ coherentSet (fun b : Bool => {b}) ↔ 0 ≤ c true ∧ 0 ≤ c false ∧ c true + c false = 1 := by
  constructor
  · rintro ⟨p, hp, h⟩
    simp only [prob_singleton] at h
    rw [h, h, ← Fintype.sum_bool]
    exact ⟨hp.1 _, hp.1 _, hp.2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨c, ⟨by rintro (_ | _) <;> assumption, (Fintype.sum_bool _).trans h₃⟩,
      fun i => (prob_singleton _ i).symm⟩

/-! ### Counting votes -/

/-- With 3 voters of competence 2/3: at least one is right except with the probability 1/27, at
least two are right with the probability 20/27, and all three with 8/27. Never are four of three
right. -/
example : [0, 1, 2, 3, 4].map (atLeast (2 / 3 : ℚ) 3) = [1, 26 / 27, 20 / 27, 8 / 27, 0] ∧
    [0, 1, 2, 3, 4].map (exactly (2 / 3 : ℚ) 3) = [1 / 27, 6 / 27, 12 / 27, 8 / 27, 0] := by
  decide +kernel

end FormalEpistemologyTest.Sanity
