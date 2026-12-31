/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalEpistemology.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.FixedPoints

/-!
# Common knowledge and agreement

What an agent can distinguish is given by a partition of the worlds, here as a `Setoid`: `r ω ω'`
says that the agent cannot tell `ω` and `ω'` apart. The agent knows an event at `ω` if it holds at
all worlds that cannot be told from `ω`.

An event is common knowledge if everybody knows it, everybody knows that everybody knows it, and so
on. Three definitions are proved to be equivalent: by the finest partition that is coarser than all
partitions of the agents (this is Aumann's definition), by the infinite iteration, and as a greatest
fixed point. The set of worlds that the agents' ignorance can lead to is a least fixed point.

## Main statements

* `commonKnowledge_eq_iInter`: common knowledge is the infinite iteration of "everybody knows".
* `commonKnowledge_eq_gfp`: it is the greatest fixed point of `X ↦ E ∩ everybody knows X`;
  `lfp_everybody` shows that the least fixed point is empty.
* `reachable_eq_lfp`: the worlds that are reachable from `ω` are a least fixed point.
* `agreement`: **Aumann's theorem**. Agents with a common prior, whose posterior probabilities for
  an event are common knowledge, have the same posterior probabilities.
* `agreement_of_pos`: the same if the posteriors are required only in cells of positive probability.
* `agreement_condExpect`: the same as `agreement` for expectations of a random variable.
* `not_commonKnowledge_disagree`, `no_bet`: it cannot be common knowledge that two agents
  have different posteriors `q₁` and `q₂`, or that both expect to win a bet with each other.

## References

* R. J. Aumann, *Agreeing to Disagree*, The Annals of Statistics 4, 1976
* J. Barwise, *Three views of common knowledge*, 1988
* P. Milgrom and N. Stokey, *Information, trade and common knowledge*, Journal of Economic Theory
  26, 1982
* P. Vanderschraaf and G. Sillari, *Common Knowledge*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace FormalEpistemology

open Finset

/-! ### Knowledge -/

section Knowledge

variable {Ω ι : Type*}

/-- The event that the agent with the partition `r` knows `E`. -/
def Knows (r : Setoid Ω) (E : Set Ω) : Set Ω := {ω | ∀ ω', r ω ω' → ω' ∈ E}

/-- What is known is true. -/
theorem Knows.subset (r : Setoid Ω) (E : Set Ω) : Knows r E ⊆ E := fun ω h => h ω (r.refl ω)

/-- Who knows an event knows every event that follows from it. -/
theorem Knows.mono (r : Setoid Ω) {E F : Set Ω} (h : E ⊆ F) : Knows r E ⊆ Knows r F :=
  fun _ hω ω' h' => h (hω ω' h')

/-- What is known is known to be known. -/
theorem Knows.knows (r : Setoid Ω) (E : Set Ω) : Knows r (Knows r E) = Knows r E :=
  (Knows.subset r _).antisymm fun _ hω _ h₁ _ h₂ => hω _ (r.trans h₁ h₂)

/-- What is not known is known not to be known. -/
theorem Knows.knows_compl (r : Setoid Ω) (E : Set Ω) : Knows r (Knows r E)ᶜ = (Knows r E)ᶜ :=
  (Knows.subset r _).antisymm fun _ hω _ h₁ h₂ => hω fun _ h₃ => h₂ _ (r.trans (r.symm h₁) h₃)

variable (r : ι → Setoid Ω) (E : Set Ω)

/-- The event that everybody knows `E`. -/
def Everybody : Set Ω := ⋂ i, Knows (r i) E

/-- The event that `E` is common knowledge, after Aumann: `E` holds in the whole cell of the finest
partition that is coarser than the partitions of all agents. (Aumann calls this partition the meet.
In Mathlib's order on setoids it is the supremum.) -/
def CommonKnowledge : Set Ω := Knows (⨆ i, r i) E

variable {r E}

/-- Everybody knows `E` at `ω` iff `E` holds at all worlds that some agent cannot tell from `ω`. -/
theorem mem_everybody {ω : Ω} : ω ∈ Everybody r E ↔ ∀ i ω', r i ω ω' → ω' ∈ E := Set.mem_iInter

/-- If everybody knows an event, everybody knows every event that follows from it. -/
theorem Everybody.mono {F : Set Ω} (h : E ⊆ F) : Everybody r E ⊆ Everybody r F :=
  Set.iInter_mono fun i => Knows.mono (r i) h

/-- Two worlds are in one cell of the common partition iff the agents' ignorance leads from one to
the other in finitely many steps. -/
theorem iSup_iff_reflTransGen {ω ω' : Ω} :
    (⨆ i, r i) ω ω' ↔ Relation.ReflTransGen (fun a b => ∃ i, r i a b) ω ω' := by
  have : Std.Symm fun a b => ∃ i, r i a b := ⟨fun _ _ ⟨i, h⟩ => ⟨i, (r i).symm h⟩⟩
  rw [← Relation.eqvGen_eq_reflTransGen, iSup, Setoid.sSup_eq_eqvGen]
  change Relation.EqvGen _ ω ω' ↔ _
  simp only [Set.exists_range_iff]

/-- An event is common knowledge at `ω` iff it holds at all worlds that are reachable from `ω`. -/
theorem mem_commonKnowledge_iff_reachable {ω : Ω} : ω ∈ CommonKnowledge r E ↔
    ∀ ω', Relation.ReflTransGen (fun a b => ∃ i, r i a b) ω ω' → ω' ∈ E := by
  simp only [CommonKnowledge, Knows, Set.mem_ofPred_eq, iSup_iff_reflTransGen]

/-- What is common knowledge is true, and everybody knows that it is common knowledge. -/
theorem commonKnowledge_subset :
    CommonKnowledge r E ⊆ E ∩ Everybody r (CommonKnowledge r E) := by
  intro ω h
  refine ⟨Knows.subset _ _ h, mem_everybody.mpr fun i ω' h' ω'' h'' => ?_⟩
  exact h ω'' ((⨆ i, r i).trans (le_iSup r i h') h'')

/-- **Induction**: if `X` implies `E` and that everybody knows `X`, it implies that `E` is common
knowledge. -/
theorem subset_commonKnowledge {X : Set Ω} (h : X ⊆ E ∩ Everybody r X) :
    X ⊆ CommonKnowledge r E := by
  intro ω hω
  refine mem_commonKnowledge_iff_reachable.mpr fun ω' h' => (h ?_).1
  induction h' with
  | refl => exact hω
  | tail _ h' ih => exact let ⟨i, h'⟩ := h'; mem_everybody.mp (h ih).2 i _ h'

/-- **Common knowledge as iteration**: `E` holds, everybody knows it, everybody knows that
everybody knows it, and so on. -/
theorem commonKnowledge_eq_iInter : CommonKnowledge r E = ⋂ n : ℕ, (Everybody r)^[n] E := by
  apply subset_antisymm
  · refine Set.subset_iInter fun n => ?_
    induction n with
    | zero => exact fun ω h => (commonKnowledge_subset h).1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun ω h => Everybody.mono ih (commonKnowledge_subset h).2
  · refine subset_commonKnowledge fun ω h => ⟨Set.mem_iInter.mp h 0, ?_⟩
    refine mem_everybody.mpr fun i ω' h' => Set.mem_iInter.mpr fun n => ?_
    have := Set.mem_iInter.mp h (n + 1)
    rw [Function.iterate_succ_apply'] at this
    exact mem_everybody.mp this i ω' h'

/-- The map `X ↦ E ∩ everybody knows X`. -/
def commonStep (r : ι → Setoid Ω) (E : Set Ω) : Set Ω →o Set Ω where
  toFun X := E ∩ Everybody r X
  monotone' _ _ h := Set.inter_subset_inter_right E (Everybody.mono h)

/-- **Common knowledge as a greatest fixed point.** -/
theorem commonKnowledge_eq_gfp : CommonKnowledge r E = (commonStep r E).gfp :=
  le_antisymm ((commonStep r E).le_gfp commonKnowledge_subset)
    (subset_commonKnowledge (commonStep r E).map_gfp.ge)

/-- The least fixed point of the same map is empty, so it does not define common knowledge. -/
theorem lfp_everybody [Nonempty ι] : (commonStep r E).lfp = ∅ := by
  refine Set.subset_empty_iff.mp ((commonStep r E).lfp_le ?_)
  rintro ω ⟨_, h⟩
  exact (mem_everybody.mp h (Classical.arbitrary ι) ω ((r _).refl ω)).elim

/-- **Reachability as a least fixed point**: the cell of `ω` in the common partition is the least
set that contains `ω` and, with a world, all worlds that some agent cannot tell from it. -/
theorem reachable_eq_lfp (ω : Ω) : {ω' | (⨆ i, r i) ω ω'} =
    (⟨fun X => {ω} ∪ {b | ∃ a ∈ X, ∃ i, r i a b}, fun _ _ h => Set.union_subset_union_right _
      fun _ ⟨a, ha, h'⟩ => ⟨a, h ha, h'⟩⟩ : Set Ω →o Set Ω).lfp := by
  apply subset_antisymm
  · intro ω' h
    replace h := iSup_iff_reflTransGen.mp h
    induction h with
    | refl => rw [← OrderHom.map_lfp]; exact .inl rfl
    | tail _ h ih => rw [← OrderHom.map_lfp]; exact .inr ⟨_, ih, h⟩
  · refine OrderHom.lfp_le _ ?_
    rintro ω' (rfl | ⟨a, ha, i, h⟩)
    · exact (⨆ i, r i).refl _
    · exact (⨆ i, r i).trans ha (le_iSup r i h)

end Knowledge

/-! ### Agreement -/

section Agreement

variable {Ω K : Type*} [Fintype Ω] [DecidableEq Ω] [Field K]

/-- The expectation of `X` under `p`, given the event `B`. -/
def condExpect (p : Ω → K) (X : Ω → K) (B : Finset Ω) : K := (∑ ω ∈ B, p ω * X ω) / prob p B

omit [Fintype Ω] in
/-- The conditional probability of an event is the conditional expectation of its indicator
function. -/
theorem condExpect_ite (p : Ω → K) (A B : Finset Ω) :
    condExpect p (fun ω => if ω ∈ A then 1 else 0) B = cond p A B := by
  simp only [condExpect, cond, prob, mul_ite, mul_one, mul_zero, sum_ite_mem, inter_comm]

variable [LinearOrder K] [IsStrictOrderedRing K] {p : Ω → K}

omit [Fintype Ω] [DecidableEq Ω] in
/-- Every partition of the worlds is given by an observation `f`: the agent sees the value `f ω`. -/
theorem exists_observation (r : Setoid Ω) : ∃ f : Ω → Quotient r, Setoid.ker f = r :=
  ⟨Quotient.mk r, Setoid.ker_mk_eq r⟩

omit [DecidableEq Ω] in
/-- If the expectation of `X` is `q` in all cells of positive probability that lie in `M`, and `M`
is a union of cells, then the mean over `M` is `q` too. -/
theorem sum_eq_of_condExpect_eq {S : Type*} [DecidableEq S] (hp : 0 ≤ p) {f : Ω → S} {X : Ω → K}
    {M : Finset Ω} {q : K} (hM : ∀ ω ∈ M, ∀ ω', f ω = f ω' → ω' ∈ M)
    (h : ∀ ω ∈ M, 0 < prob p (evidence f (f ω)) → condExpect p X (evidence f (f ω)) = q) :
    ∑ ω ∈ M, p ω * X ω = q * prob p M := by
  have key : ∀ s ∈ M.image f, ∑ ω ∈ M with f ω = s, p ω * X ω =
      ∑ ω ∈ M with f ω = s, q * p ω := by
    intro s hs
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hs
    have hcell : M.filter (f · = f ω) = evidence f (f ω) := by
      ext ω'
      simp only [mem_filter, mem_evidence, and_iff_right_iff_imp]
      exact fun h' => hM ω hω ω' h'.symm
    rw [hcell, ← mul_sum]
    change _ = q * prob p _
    rcases (prob_nonneg hp (evidence f (f ω))).eq_or_lt with h₀ | h₀
    · rw [← h₀, mul_zero]
      refine sum_eq_zero fun ω' hω' => ?_
      rw [le_antisymm ((le_prob hp hω').trans_eq h₀.symm) (hp ω'), zero_mul]
    · rw [← h ω hω h₀, condExpect, div_mul_cancel₀ _ h₀.ne']
  rw [← sum_fiberwise_of_maps_to (g := f) (fun ω hω => mem_image_of_mem f hω), sum_congr rfl key,
    sum_fiberwise_of_maps_to (g := f) (fun ω hω => mem_image_of_mem f hω), ← mul_sum, prob]

variable {ι : Type*} {S : ι → Type*} [∀ i, DecidableEq (S i)]

omit [DecidableEq Ω] in
/-- If it is common knowledge at a world of positive probability that the agent `i` expects `X` to
be `q i`, for each `i`, then there is one mean of `X` that all these numbers are equal to: the mean
over the cell of the common partition. -/
theorem exists_mean (hp : 0 ≤ p) (f : ∀ i, Ω → S i) (X : Ω → K) (q : ι → K) {ω : Ω}
    (hω : 0 < p ω) (h : ω ∈ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, 0 < prob p (evidence (f i) (f i ω')) →
        condExpect p X (evidence (f i) (f i ω')) = q i}) :
    ∃ M : Finset Ω, ω ∈ M ∧ ∀ i, q i = condExpect p X M := by
  classical
  let M : Finset Ω := {ω' | (⨆ i, Setoid.ker (f i)) ω ω'}
  have hωM : ω ∈ M := by simp [M]
  refine ⟨M, hωM, fun i => ?_⟩
  have hsum := sum_eq_of_condExpect_eq hp (f := f i) (X := X) (M := M) (q := q i)
    (fun a ha b hab => by
      simp only [M, mem_filter, mem_univ, true_and] at ha ⊢
      exact (⨆ i, Setoid.ker (f i)).trans ha (le_iSup (fun i => Setoid.ker (f i)) i hab))
    (fun a ha => h a (by simpa [M] using ha) i)
  rw [condExpect, hsum, mul_div_cancel_right₀ _ (hω.trans_le (le_prob hp hωM)).ne']

omit [DecidableEq Ω] in
/-- **Agreement for expectations.** The agents have the common prior `p`, and agent `i` observes
`f i`. If it is common knowledge at a world of positive probability that agent `i` expects `X` to be
`q i`, for each `i`, then all these expectations are equal. In a cell of probability 0 the
expectation counts as 0 here; `exists_mean` leaves such cells out. -/
theorem agreement_condExpect (hp : 0 ≤ p) (f : ∀ i, Ω → S i) (X : Ω → K) (q : ι → K) {ω : Ω}
    (hω : 0 < p ω) (h : ω ∈ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, condExpect p X (evidence (f i) (f i ω')) = q i}) (i j : ι) : q i = q j := by
  obtain ⟨M, -, hM⟩ := exists_mean hp f X q hω
    (Knows.mono (E := {ω' | ∀ i, condExpect p X (evidence (f i) (f i ω')) = q i})
      (F := {ω' | ∀ i, 0 < prob p (evidence (f i) (f i ω')) →
        condExpect p X (evidence (f i) (f i ω')) = q i}) _ (fun _ h' i _ => h' i) h)
  rw [hM i, hM j]

/-- **Aumann's agreement theorem.** The agents have the common prior `p`, and agent `i` observes
`f i`. If it is common knowledge at a world of positive probability that agent `i` gives the event
`A` the posterior probability `q i`, for each `i`, then all these probabilities are equal.

Aumann assumes that no cell has probability 0. Here such cells are allowed, but the posterior in
them counts as 0. In `agreement_of_pos` nothing is required of them. -/
theorem agreement (hp : 0 ≤ p) (f : ∀ i, Ω → S i) (A : Finset Ω) (q : ι → K) {ω : Ω}
    (hω : 0 < p ω) (h : ω ∈ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, cond p A (evidence (f i) (f i ω')) = q i}) (i j : ι) : q i = q j :=
  agreement_condExpect hp f (fun ω => if ω ∈ A then 1 else 0) q hω
    (by simpa only [condExpect_ite] using h) i j

/-- **Aumann's theorem with cells of probability 0.** It is enough that the posteriors of agent `i`
are `q i` in those of the cells in question that have positive probability. -/
theorem agreement_of_pos (hp : 0 ≤ p) (f : ∀ i, Ω → S i) (A : Finset Ω) (q : ι → K) {ω : Ω}
    (hω : 0 < p ω) (h : ω ∈ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, 0 < prob p (evidence (f i) (f i ω')) →
        cond p A (evidence (f i) (f i ω')) = q i}) (i j : ι) : q i = q j := by
  obtain ⟨M, -, hM⟩ := exists_mean hp f (fun ω => if ω ∈ A then 1 else 0) q hω
    (by simpa only [condExpect_ite] using h)
  rw [hM i, hM j]

/-- **Agents cannot agree to disagree**: it is not common knowledge that two agents have the
posteriors `q i ≠ q j`. -/
theorem not_commonKnowledge_disagree (hp : 0 ≤ p) (f : ∀ i, Ω → S i) (A : Finset Ω) (q : ι → K)
    {i j : ι} (hq : q i ≠ q j) {ω : Ω} (hω : 0 < p ω) :
    ω ∉ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, cond p A (evidence (f i) (f i ω')) = q i} :=
  fun h => hq (agreement hp f A q hω h i j)

omit [DecidableEq Ω] in
/-- The mean of a random variable over a union of cells is positive, if it is positive in each of
the cells. -/
theorem sum_pos_of_condExpect_pos {S : Type*} [DecidableEq S] (hp : 0 ≤ p) {f : Ω → S}
    {X : Ω → K} {M : Finset Ω} (hM : ∀ ω ∈ M, ∀ ω', f ω = f ω' → ω' ∈ M)
    (h : ∀ ω ∈ M, 0 < condExpect p X (evidence f (f ω))) (hne : M.Nonempty) :
    0 < ∑ ω ∈ M, p ω * X ω := by
  rw [← sum_fiberwise_of_maps_to (g := f) (fun ω hω => mem_image_of_mem f hω)]
  refine sum_pos (fun s hs => ?_) (hne.image f)
  obtain ⟨ω, hω, rfl⟩ := mem_image.mp hs
  have hcell : M.filter (f · = f ω) = evidence f (f ω) := by
    ext ω'
    simp only [mem_filter, mem_evidence, and_iff_right_iff_imp]
    exact fun h' => hM ω hω ω' h'.symm
  rw [hcell]
  have := h ω hω
  rw [condExpect] at this
  rcases (prob_nonneg hp (evidence f (f ω))).eq_or_lt with h₀ | h₀
  · rw [← h₀, div_zero] at this
    exact absurd this (lt_irrefl 0)
  · exact (div_pos_iff_of_pos_right h₀).mp this

omit [DecidableEq Ω] in
/-- **No bet between agents with a common prior.** Let `X` be what the first agent gets from the
second. It cannot be common knowledge that both expect a gain. (This is a simple case of the theorem
of Milgrom and Stokey: two agents who care only about the expected amount.) -/
theorem no_bet {S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂] (hp : 0 ≤ p) (f : Ω → S₁)
    (g : Ω → S₂) (X : Ω → K) (ω : Ω) :
    ω ∉ CommonKnowledge (fun b : Bool => bif b then Setoid.ker f else Setoid.ker g)
      {ω' | 0 < condExpect p X (evidence f (f ω')) ∧
        0 < condExpect p (fun x => -X x) (evidence g (g ω'))} := by
  classical
  intro h
  set r := fun b : Bool => bif b then Setoid.ker f else Setoid.ker g with hr
  let M : Finset Ω := {ω' | (⨆ b, r b) ω ω'}
  have hM (ω' : Ω) : ω' ∈ M ↔ (⨆ b, r b) ω ω' := by simp [M]
  have hne : M.Nonempty := ⟨ω, (hM ω).mpr ((⨆ b, r b).refl ω)⟩
  have h₁ := sum_pos_of_condExpect_pos hp (f := f) (X := X) (M := M)
    (fun a ha b hab => (hM b).mpr ((⨆ b, r b).trans ((hM a).mp ha) (le_iSup r true hab)))
    (fun a ha => (h a ((hM a).mp ha)).1) hne
  have h₂ := sum_pos_of_condExpect_pos hp (f := g) (X := fun x => -X x) (M := M)
    (fun a ha b hab => (hM b).mpr ((⨆ b, r b).trans ((hM a).mp ha) (le_iSup r false hab)))
    (fun a ha => (h a ((hM a).mp ha)).2) hne
  simp only [mul_neg, sum_neg_distrib] at h₂
  linarith

end Agreement

end FormalEpistemology
