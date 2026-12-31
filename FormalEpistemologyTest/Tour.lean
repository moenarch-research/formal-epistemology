/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalEpistemology

/-!
# The test is positive

One person in 100 has a certain disease. A test finds 9 of 10 cases. It also gives a false alarm
for 1 of 11 healthy people. Your test is positive. How worried should you be?

The test is evidence for the disease. But that does not mean that you probably have it.
**Formal epistemology** describes with the means of probability theory how strongly one should
believe something, and what evidence does to a belief. This page asks a few of its questions about
patients and doctors.
-/

namespace FormalEpistemologyTest.Tour

open FormalEpistemology Finset Filter Topology

/-!
# Confirmed, and still improbable

Think of 1000 people.

```figure
all (0,1) "1000" "people"
ill (1.1,0) "10" "ill"
well (1.1,2) "990" "healthy"
ip (2.3,-0.5) "9" "positive" .accent
in (2.3,0.45) "1" "negative"
hp (2.3,1.55) "90" "positive" .accent
hn (2.3,2.5) "900" "negative"
all -> ill
all -> well
ill -> ip
ill -> in
well -> hp
well -> hn
caption: Of the 99 people with a positive test, 9 are ill.
```

So after a positive test the probability of the disease is 9/99 = 1/11. In the library a
probability distribution on finitely many possibilities is a function, and an event is a finite
set of possibilities. `prob p A` is the probability of `A`, and `cond p A B` is the probability of
`A` given `B`.
-/

/-- The four kinds of people: is the person ill, and is the test positive? -/
def people : Bool × Bool → ℚ
  | (true, true) => 9 / 1000
  | (true, false) => 1 / 1000
  | (false, true) => 90 / 1000
  | (false, false) => 900 / 1000

def ill : Finset (Bool × Bool) := {ω | ω.1}
def positive : Finset (Bool × Bool) := {ω | ω.2}

example : prob people ill = 1 / 100 ∧ cond people ill positive = 1 / 11 := by
  decide +kernel

/-!
Evidence **confirms** a hypothesis if it raises its probability. The positive test does that: from
1/100 to 1/11. How strongly it confirms can be measured in several ways. One can take the
difference of the two probabilities, or their ratio, or ask how much more often the test is
positive for the ill than for the healthy.
-/

example : difference people positive ill = 89 / 1100 ∧
    ratio people positive ill = 100 / 11 ∧
    likelihood people positive ill = 99 / 10 := by decide +kernel

/-- These measures agree on whether there is confirmation at all. But they can put two hypotheses
in opposite orders of strength. -/
example : ∃ p : Fin 5 → ℚ, IsDistribution p ∧ ∃ E H H' : Finset (Fin 5),
    Confirms p E H ∧ Confirms p E H' ∧
      difference p E H' < difference p E H ∧ ratio p E H < ratio p E H' :=
  difference_ratio_disagree

/-!
# What the test is worth

A treatment costs 10 points, whether one is ill or not. The disease costs 200 points if it is not
treated. Without the test the best choice is to wait: the expected loss is 200/100 = 2. With the
test one can treat those who are positive and wait for the others.
-/

/-- The utility of treating (`true`) or waiting (`false`), if the disease costs `d` points. -/
def utility (d : ℚ) (treat : Bool) (ω : Bool × Bool) : ℚ :=
  if treat then -10 else if ω.1 then -d else 0

/-- The expected utility without the test and with it. The test saves 81/100 points. -/
example : uninformed people (utility 200) = -2 ∧
    informed people (utility 200) (fun ω => ω.2) = -119 / 100 := by decide +kernel

/-- If the disease costs only 50 points, the test is worth nothing: one would wait even after a
positive result. -/
example : uninformed people (utility 50) = -1 / 2 ∧
    informed people (utility 50) (fun ω => ω.2) = -1 / 2 := by decide +kernel

/-!
The theorem of Good says that a free observation never makes the expected utility smaller, for an
agent who then conditions on what was seen and chooses a best act. It leaves it the same exactly if
one act is best after every result that can occur (`informed_eq_uninformed_iff`).
-/

example {Ω S Act : Type} [Fintype Ω] [Fintype S] [DecidableEq S] [Fintype Act]
    [Nonempty Act] {p : Ω → ℚ} (hp : 0 ≤ p) (u : Act → Ω → ℚ) (f : Ω → S) :
    uninformed p u ≤ informed p u f := uninformed_le_informed hp u f

/-!
Can one know in advance in which direction the test will move one’s belief? No. The probability
after the test is 1/11 or 1/901, depending on the result, and its expected value is what one
believes now.
-/

example : expect people (posterior people (fun ω => ω.2) ill) = prob people ill :=
  expect_posterior (by rw [Pi.le_def]; decide +kernel) _ _

/-!
# Two doctors cannot agree to disagree

Now there are four equally probable cases, 0 to 3. The patient is ill in the cases 0 and 3. Doctor A
has a test that tells 0 and 1 from 2 and 3. Doctor B has one that tells only 3 from the rest.

```figure
c0 (0,0) "0" "ill" .accent
c1 (0.8,0) "1" "healthy"
c2 (1.6,0) "2" "healthy"
c3 (2.4,0) "3" "ill" .accent
c0 -- c1 "A, B"
c1 -- c2 "B"
c2 -- c3 "A"
caption: A line joins two cases that a doctor cannot tell apart. B cannot tell 0 from 2 either.
```

In case 0, A says 1/2 and B says 1/3. Both have started from the same probabilities, and both are
right by their own evidence.
-/

def cases : Fin 4 → ℚ := fun _ => 1 / 4
def illCases : Finset (Fin 4) := {0, 3}

/-- What the doctors see: `true` is A and `false` is B. -/
def sees (doctor : Bool) : Fin 4 → Fin 2 :=
  if doctor then ![0, 0, 1, 1] else ![0, 0, 0, 1]

/-- info: ([1 / 2, 1 / 2, 1 / 2, 1 / 2], [1 / 3, 1 / 3, 1 / 3, 1]) -/
#guard_msgs in
#eval ((List.finRange 4).map (posterior cases (sees true) illCases),
  (List.finRange 4).map (posterior cases (sees false) illCases))

/-- In case 0 each doctor knows both numbers: they are the same in all cases that the doctor
considers possible. -/
example : ∀ doctor ω, sees doctor 0 = sees doctor ω →
    posterior cases (sees true) illCases ω = 1 / 2 ∧
    posterior cases (sees false) illCases ω = 1 / 3 := by decide +kernel

/-!
But does B know that A knows B’s number? B thinks that it may be case 2. In case 2, A thinks that
it may be case 3, and there B would say 1. So the two numbers are not **common knowledge**:
something is common knowledge if everybody knows it, everybody knows that everybody knows it, and so
on. In the picture it must be true wherever one can get along the lines.

Aumann proved that this gap is needed. If it is common knowledge which probability each doctor gives
to the event, and all started with the same probabilities, then they all give it the same one.
-/

example {Ω I : Type} {S : I → Type} [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (S i)] {p : Ω → ℚ} (hp : 0 ≤ p) (f : ∀ i, Ω → S i)
    (A : Finset Ω) (q : I → ℚ) {ω : Ω} (hω : 0 < p ω)
    (h : ω ∈ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, cond p A (evidence (f i) (f i ω')) = q i}) (i j : I) : q i = q j :=
  agreement hp f A q hω h i j

/-!
# Asking many doctors

Suppose that each doctor is right with probability 3/5, and that they judge independently. Three
doctors vote. How often is the majority right? `majority c k` computes it for `2 k + 1` doctors.
-/

/-- One, three, five and seven doctors. -/
example : [0, 1, 2, 3].map (majority (3 / 5 : ℚ)) =
    [3 / 5, 81 / 125, 2133 / 3125, 11097 / 15625] := by decide +kernel

/-!
![The majority of more and more doctors: up for 3/5, down for 2/5](docs/jury.svg)

This is the **jury theorem** of Condorcet. If each doctor is right with the same probability above
1/2, but not with certainty, then each two further doctors make the majority better, and its
probability of being right tends to 1. Below 1/2 it is the other way round: a larger group is worse.
-/

example {c : ℝ} (h₀ : 1 / 2 < c) (h₁ : c < 1) :
    StrictMono (majority c) ∧ Tendsto (majority c) atTop (𝓝 1) :=
  ⟨strictMono_majority h₀ h₁, tendsto_majority h₀ h₁.le⟩

example {c : ℝ} (h₀ : 0 < c) (h₁ : c < 1 / 2) : StrictAnti (majority c) :=
  strictAnti_majority h₀ h₁

/-!
That the doctors are independent is essential. If all of them repeat what the first one says, their
majority is right just as often as the first one.

# Beliefs that do not fit together

A careless doctor gives probability 3/5 to “the patient is ill” and also 3/5 to “the patient is
healthy”. No probability distribution does that. What is so bad about it?

![Pairs of credences in a square, with the coherent ones on a diagonal](docs/credences.svg)

Measure how far the doctor is from the truth by the **Brier score**: the sum of the squared
distances to 1 for what is true and to 0 for what is false. A small score is good. With 1/2 and 1/2
the doctor would be closer to the truth, whether the patient is ill or not.
-/

/-- The two propositions: `true` is “ill” and `false` is “healthy”. -/
def proposition : Bool → Finset Bool := fun b => {b}

example : ∀ truth, brier proposition (fun _ => (1 / 2 : ℚ)) truth = 1 / 2 ∧
    brier proposition (fun _ => (3 / 5 : ℚ)) truth = 13 / 25 := by decide +kernel

/-!
This is so in general. Credences in finitely many propositions, over finitely many possibilities,
are **coherent** if they come from a probability distribution. They are coherent if and only if no
other credences have a smaller Brier score in every possible case.
-/

example {Ω I : Type} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Nonempty Ω]
    (A : I → Finset Ω) (c : I → ℝ) :
    Coherent A c ↔ ¬ ∃ c', ∀ ω, brier A c' ω < brier A c ω :=
  coherent_iff_not_dominated A c

/-!
# Fifty safe diagnoses, one unsafe list

A doctor has made 50 independent diagnoses, and each is right with probability 19/20. Say that one
believes what has a probability of at least 9/10. Then the doctor believes each diagnosis. But the
probability that all 50 are right is less than 1/12, so the doctor also believes that there is a
mistake somewhere.
-/

example : (∀ i, prob (votes (19 / 20 : ℚ) 50) (claim i) = 19 / 20) ∧
    prob (votes (19 / 20 : ℚ) 50) (univ.inf claim) < 1 / 12 :=
  ⟨prob_claim _, by rw [prob_all_claims]; norm_num⟩

/-!
This is the **paradox of the preface**, named after authors who stand by each sentence of their book
and apologise in the preface for the errors that remain. Would another threshold help? Only a
trivial one. “If you believe `A` and believe `B`, you believe both together” holds for all
distributions on three possibilities only if one believes everything, or only what is certain.
-/

example (t : ℚ) : (∀ p : Fin 3 → ℚ, IsDistribution p → ∀ A B,
    Believes p t A → Believes p t B → Believes p t (A ∩ B)) ↔ t ≤ 0 ∨ 1 ≤ t :=
  closed_under_conjunction_iff t

end FormalEpistemologyTest.Tour
