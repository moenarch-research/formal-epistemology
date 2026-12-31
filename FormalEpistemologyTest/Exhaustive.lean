/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalEpistemology

/-!
Exhaustive checks on a space of four worlds: all events, all partitions, and all credences on a
grid.

The `#guard` checks are evaluated by the Lean interpreter and not checked by the kernel.
-/

namespace FormalEpistemologyTest.Exhaustive

open FormalEpistemology Finset

/-- The event with the bits of `k`. -/
def event (k : ℕ) : Finset (Fin 4) := {ω | k.testBit ω}

/-- All 16 events. -/
def events : List (Finset (Fin 4)) := (List.range 16).map event

/-! ### Confirmation -/

/-- Four worlds with different probabilities. -/
def prior : Fin 4 → ℚ := ![1 / 10, 2 / 10, 3 / 10, 4 / 10]

/- For all pairs of events with `P(E) > 0`: `E` confirms `H` exactly if they are positively
correlated, and disconfirms `H` exactly if they are negatively correlated. -/
#guard events.all fun E => events.all fun H => prob prior E = 0 ||
  let joint := prob prior (E ∩ H) - prob prior E * prob prior H
  decide (Confirms prior E H) = decide (0 < joint) &&
  decide (Disconfirms prior E H) = decide (joint < 0) &&
  prob (given prior E) H = cond prior H E

/- For all pairs with `P(E | ¬H) > 0` and `0 < P(H) < 1` the four measures agree with this. -/
#guard events.all fun E => events.all fun H =>
  let joint := prob prior (E ∩ H) - prob prior E * prob prior H
  cond prior E Hᶜ ≤ 0 || prob prior H ≤ 0 || 1 ≤ prob prior H ||
    [decide (0 < difference prior E H), decide (1 < ratio prior E H),
      decide (1 < likelihood prior E H), decide (0 < kemenyOppenheim prior E H)].all
        (· = decide (0 < joint))

/-! ### Common knowledge and agreement -/

/-- The 15 partitions of four worlds, by numbers of cells. -/
def partitions : List (Fin 4 → Fin 4) := do
  let b ← [0, 1]
  let c ← if b = 0 then [0, 1] else [0, 1, 2]
  let m := max b c
  let d ← [0, 1, 2, 3].filter (· ≤ m + 1)
  return ![0, b, c, d]

#guard partitions.length = 15

/-- What two agents can tell apart. -/
def sees (f g : Fin 4 → Fin 4) (b : Bool) : Setoid (Fin 4) := Setoid.ker (bif b then f else g)

/-- An event is common knowledge at `ω` iff it contains an event `X` with `ω ∈ X` that everybody
knows whenever it holds. This is the reading as a shared situation. -/
theorem mem_commonKnowledge_iff (f g : Fin 4 → Fin 4) (E : Finset (Fin 4)) (ω : Fin 4) :
    ω ∈ CommonKnowledge (sees f g) E ↔ ∃ X : Finset (Fin 4), ω ∈ X ∧ X ⊆ E ∧
      ∀ a ∈ X, ∀ b, f a = f b ∨ g a = g b → b ∈ X := by
  classical
  constructor
  · refine fun h => ⟨univ.filter (· ∈ CommonKnowledge (sees f g) E), by simpa using h,
      fun a ha => ?_, ?_⟩
    · exact (commonKnowledge_subset (by simpa using ha)).1
    · intro a ha b hab
      have := mem_everybody.mp (commonKnowledge_subset (by simpa using ha)).2
      simpa using hab.elim (this true b) (this false b)
  · rintro ⟨X, hω, hX, h⟩
    refine subset_commonKnowledge (X := ↑X) (fun a ha => ⟨hX ha, mem_everybody.mpr ?_⟩) hω
    rintro (_ | _) b hab
    exacts [h a ha b (.inr hab), h a ha b (.inl hab)]

instance (f g : Fin 4 → Fin 4) (E : Finset (Fin 4)) (ω : Fin 4) :
    Decidable (ω ∈ CommonKnowledge (sees f g) E) :=
  decidable_of_iff _ (mem_commonKnowledge_iff f g E ω).symm

instance (f g : Fin 4 → Fin 4) (E : Finset (Fin 4)) (ω : Fin 4) :
    Decidable (ω ∈ Everybody (sees f g) E) :=
  decidable_of_iff (∀ b ω', (bif b then f else g) ω = (bif b then f else g) ω' → ω' ∈ E) <|
    (mem_everybody (r := sees f g) (E := ↑E)).symm

/-- The event that everybody knows `E`. -/
def everybody (f g : Fin 4 → Fin 4) (E : Finset (Fin 4)) : Finset (Fin 4) :=
  {ω | ω ∈ Everybody (sees f g) E}

/- For all pairs of partitions and all events: three rounds of “everybody knows” are enough for
common knowledge among four worlds. Two are not always enough. -/
#guard partitions.all fun f => partitions.all fun g => events.all fun E =>
  univ.filter (· ∈ CommonKnowledge (sees f g) E) = (everybody f g)^[3] E
#guard partitions.any fun f => partitions.any fun g => events.any fun E =>
  univ.filter (· ∈ CommonKnowledge (sees f g) E) ≠ (everybody f g)^[2] E

/-- The event that both agents have the posterior credences in `A` that they have at `ω`. -/
def samePosteriors (p : Fin 4 → ℚ) (f g : Fin 4 → Fin 4) (A : Finset (Fin 4)) (ω : Fin 4) :
    Finset (Fin 4) :=
  {ω' | posterior p f A ω' = posterior p f A ω ∧ posterior p g A ω' = posterior p g A ω}

/-- Four worlds with the same probability. -/
def uniform : Fin 4 → ℚ := fun _ => 1 / 4

/- Aumann’s theorem for two priors, all pairs of partitions, all events and all worlds: if the two
posteriors are common knowledge, they are equal. It is not enough that everybody knows them. -/
#guard [prior, uniform].all fun p => partitions.all fun f => partitions.all fun g =>
  events.all fun A => (List.finRange 4).all fun ω => posterior p f A ω = posterior p g A ω ||
    !decide (ω ∈ CommonKnowledge (sees f g) (samePosteriors p f g A ω))
#guard partitions.any fun f => partitions.any fun g => events.any fun A =>
  (List.finRange 4).any fun ω => posterior uniform f A ω ≠ posterior uniform g A ω &&
    ω ∈ everybody f g (samePosteriors uniform f g A ω)

/-! ### Accuracy -/

/-- The Brier scores in the two worlds, for the credences `a` in an event and `b` in its negation.
-/
def scores (a b : ℚ) : ℚ × ℚ :=
  (brier (fun i : Bool => {i}) (fun i => bif i then a else b) true,
    brier (fun i : Bool => {i}) (fun i => bif i then a else b) false)

/- For all credences that are multiples of 1/4, from 0 to 1: `a + b = 1` exactly if no pair of
multiples of 1/8 has smaller scores in both worlds. -/
#guard (List.range 5).all fun i => (List.range 5).all fun j =>
  let (x, y) := scores (i / 4) (j / 4)
  decide (i + j = 4) = !(List.range 9).any fun k => (List.range 9).any fun l =>
    let (x', y') := scores (k / 8) (l / 8)
    x' < x && y' < y

/- Among all plans with credences 0, 1/4, …, 1 after each of two observations, the least expected
score is that of conditioning. The proposition is `{0, 3}`, and one sees whether the world is less
than `2`. The conditional probabilities 1/3 and 4/7 are not on the grid, so the plans are worse. -/
#guard
  let f := fun ω : Fin 4 => decide (ω.val < 2)
  let best := planScore prior (fun _ : Unit => {0, 3}) f fun s _ => cond prior {0, 3} (evidence f s)
  best = 3 / 10 * (2 / 9) + 7 / 10 * (12 / 49) &&
  (List.range 5).all fun i => (List.range 5).all fun j =>
    best < planScore prior (fun _ : Unit => {0, 3}) f fun s _ => bif s then i / 4 else j / 4

end FormalEpistemologyTest.Exhaustive
