/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalEpistemology
import Mathlib.Tactic.FinCases

/-! Worked examples from the literature. The numbers are rational and are computed by Lean's
kernel. -/

namespace FormalEpistemologyTest.Examples

open FormalEpistemology Finset

/-! ### Confirmation: drawing a card

The worlds are the 52 cards. The card `n` has the suit `n / 13` and the rank `n % 13`. -/

/-- A card from a shuffled pack. -/
def cards : Fin 52 → ℚ := fun _ => 1 / 52

def spade : Finset (Fin 52) := {n | n.val / 13 = 0}
def black : Finset (Fin 52) := {n | n.val / 13 ≤ 1}
def ace : Finset (Fin 52) := {n | n.val % 13 = 0}
def aceOfSpades : Finset (Fin 52) := {0}

/-- That the card is black confirms that it is a spade. -/
example : prob cards spade = 1 / 4 ∧ cond cards spade black = 1 / 2 ∧
    difference cards black spade = 1 / 4 ∧ ratio cards black spade = 2 ∧
    likelihood cards black spade = 3 ∧ kemenyOppenheim cards black spade = 1 / 2 := by
  decide +kernel

/-- That it is black says nothing about whether it is an ace. -/
example : ¬ Confirms cards black ace ∧ ¬ Disconfirms cards black ace := by
  unfold Confirms Disconfirms
  decide +kernel

/-- The special consequence condition fails for a pack of cards: that the card is black confirms
that it is the ace of spades, and this entails that it is an ace, which is not confirmed. -/
example : Confirms cards black aceOfSpades ∧ aceOfSpades ⊆ ace ∧ ¬ Confirms cards black ace := by
  unfold Confirms
  decide +kernel

/-! ### A medical test

One person in 100 has the disease. The test finds 9 of 10 cases, and gives a false alarm for 1 of 11
healthy people. The worlds are pairs: is the person ill, is the test positive. -/

def test : Bool × Bool → ℚ
  | (true, true) => 9 / 1000
  | (true, false) => 1 / 1000
  | (false, true) => 90 / 1000
  | (false, false) => 900 / 1000

/-- A positive test confirms the disease, but its probability is only 1/11. -/
example : prob test {ω | ω.1} = 1 / 100 ∧ cond test {ω | ω.1} {ω | ω.2} = 1 / 11 := by
  decide +kernel

/-- Reflection: the present probability is the mean of the two later ones. -/
example : expect test (posterior test (fun ω => ω.2) {ω | ω.1}) = 1 / 100 := by
  decide +kernel

/-! ### Agreement

This is the example in Aumann's paper. There are four worlds with equal probability, and the event
is `{0, 3}`. One agent can tell `{0, 1}` from `{2, 3}`, the other `{0, 1, 2}` from `{3}`. -/

def fourWorlds : Fin 4 → ℚ := fun _ => 1 / 4
def firstSees (ω : Fin 4) : Fin 2 := ![0, 0, 1, 1] ω
def secondSees (ω : Fin 4) : Fin 2 := ![0, 0, 0, 1] ω
def event : Finset (Fin 4) := {0, 3}

/-- At the world 0 the agents have the posteriors 1/2 and 1/3. -/
example : posterior fourWorlds firstSees event 0 = 1 / 2 ∧
    posterior fourWorlds secondSees event 0 = 1 / 3 := by decide +kernel

/-- What the agents see, as partitions. -/
def sees : Bool → Setoid (Fin 4)
  | true => Setoid.ker firstSees
  | false => Setoid.ker secondSees

/-- The event that the posteriors are 1/2 and 1/3. -/
def theyDiffer : Set (Fin 4) := {ω | posterior fourWorlds firstSees event ω = 1 / 2 ∧
  posterior fourWorlds secondSees event ω = 1 / 3}

/-- Both agents know both posteriors at the world 0. -/
example : (0 : Fin 4) ∈ Everybody sees theyDiffer := by
  rw [mem_everybody]
  rintro (_ | _) ω' h
  · replace h : secondSees 0 = secondSees ω' := h
    change posterior fourWorlds firstSees event ω' = 1 / 2 ∧
      posterior fourWorlds secondSees event ω' = 1 / 3
    revert ω'
    decide +kernel
  · replace h : firstSees 0 = firstSees ω' := h
    change posterior fourWorlds firstSees event ω' = 1 / 2 ∧
      posterior fourWorlds secondSees event ω' = 1 / 3
    revert ω'
    decide +kernel

/-- But the posteriors are not common knowledge: the world 3 cannot be excluded in two steps. So the
theorem of Aumann is not violated, and mutual knowledge is not enough for it. -/
example : (0 : Fin 4) ∉ CommonKnowledge sees theyDiffer := by
  rw [mem_commonKnowledge_iff_reachable]
  intro h
  have h₁ : sees false 0 2 := show secondSees 0 = secondSees 2 by decide
  have h₂ : sees true 2 3 := show firstSees 2 = firstSees 3 by decide
  have : posterior fourWorlds secondSees event 3 = 1 / 3 :=
    (h 3 (.tail (.single ⟨false, h₁⟩) ⟨true, h₂⟩)).2
  revert this
  decide +kernel

/-- Two worlds, one of which has probability 0. The first agent can tell them apart, the second
cannot. -/
def nullWorld : Fin 2 → ℚ := ![1, 0]

def distinguishes (b : Bool) (ω : Fin 2) : Fin 2 := if b then ω else 0

/-- In the world of probability 0, the first agent has the posterior 0 by convention, although the
event is certain. So the hypothesis of `agreement` fails, but that of `agreement_of_pos` holds. -/
example :
    (∀ ω b, 0 < prob nullWorld (evidence (distinguishes b) (distinguishes b ω)) →
      cond nullWorld univ (evidence (distinguishes b) (distinguishes b ω)) = 1) ∧
    cond nullWorld univ (evidence (distinguishes true) (distinguishes true 1)) = 0 := by
  decide +kernel

/-! ### Juries -/

/-- Three voters who are right with probability 3/5 have a majority that is right with
probability 81/125, five voters with 2133/3125. -/
example : majority (3 / 5 : ℚ) 0 = 3 / 5 ∧ majority (3 / 5 : ℚ) 1 = 81 / 125 ∧
    majority (3 / 5 : ℚ) 2 = 2133 / 3125 := by
  refine ⟨by simp, ?_, ?_⟩ <;> decide +kernel

/-- If the voters are right with probability 2/5 only, the majority is worse than each of them. -/
example : majority (2 / 5 : ℚ) 1 = 44 / 125 := by decide +kernel

/-- Independence matters. If three voters always vote alike, their majority is as good as one of
them. -/
def copied : (Fin 3 → Bool) → ℚ := fun v =>
  if v = fun _ => true then 3 / 5 else if v = fun _ => false then 2 / 5 else 0

example : prob copied {v | v 0} = 3 / 5 ∧ prob copied {v | 3 < 2 * correct v} = 3 / 5 := by
  decide +kernel

/-! ### Accuracy

The credences 3/5 in rain and 3/5 in no rain are incoherent. The credences 1/2 and 1/2 have a
smaller Brier score, whether it rains or not. -/

/-- The world `true` is rain. -/
def rain : Bool → Finset Bool := fun i => {i}

example : ∀ ω, brier rain (fun _ => (1 / 2 : ℚ)) ω < brier rain (fun _ => 3 / 5) ω := by
  decide +kernel

example : brier rain (fun _ => (1 / 2 : ℚ)) true = 1 / 2 ∧
    brier rain (fun _ => (3 / 5 : ℚ)) true = 13 / 25 := by decide +kernel

example : ¬ Coherent rain (fun _ => (3 / 5 : ℚ)) := by
  rintro ⟨p, hp, h⟩
  have h₁ := h true
  have h₂ := h false
  have h₃ := hp.2
  simp only [rain, prob_singleton, Fintype.sum_bool] at h₁ h₂ h₃
  linarith

/-! ### The value of information

Take the umbrella or not. It rains with probability 2/5, and the forecast is always right. -/

/-- The world `true` is rain, the act `true` is to take the umbrella. -/
def weather : Bool → ℚ := fun ω => if ω then 2 / 5 else 3 / 5

def comfort : Bool → Bool → ℚ
  | true, _ => 6
  | false, true => 0
  | false, false => 10

/-- Without the forecast both acts have the expected utility 6. With it the expected utility is
42/5. -/
example : uninformed weather comfort = 6 ∧ informed weather comfort (fun ω => ω) = 42 / 5 := by
  decide +kernel

/-- An observation that never varies has no value. -/
example : informed weather comfort (fun _ => ()) = 6 := by decide +kernel

/-! ### The lottery and the preface -/

/-- With the threshold 99/100, one believes of each of 100 tickets that it loses. That all of them
lose has probability 0. -/
example : (∀ i, Believes (fair ℚ 100) (99 / 100) {i}ᶜ) ∧
    prob (fair ℚ 100) (univ.inf fun i : Fin 100 => {i}ᶜ) = 0 :=
  ⟨(lottery_sharp (by norm_num)).1, by rw [inf_loses, prob_empty]⟩

/-- An author is sure to 19/20 of each of 50 independent claims. That all are true has a probability
below 1/12. -/
example : (∀ i, prob (votes (19 / 20 : ℚ) 50) (claim i) = 19 / 20) ∧
    prob (votes (19 / 20 : ℚ) 50) (univ.inf claim) < 1 / 12 :=
  ⟨prob_claim _, by rw [prob_all_claims]; norm_num⟩

end FormalEpistemologyTest.Examples
