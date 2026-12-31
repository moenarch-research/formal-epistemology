# formal-epistemology

[![CI](https://github.com/moenarch-research/formal-epistemology/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/formal-epistemology/actions/workflows/ci.yml)

Formal epistemology on finite probability spaces, in Lean 4 on top of Mathlib: confirmation, agreement, juries, accuracy, the value of information, and belief as high probability.

**[Tour with examples](https://moenarch-research.github.io/formal-epistemology/)** · [all definitions and theorems](https://moenarch-research.github.io/formal-epistemology/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`FormalEpistemology.Basic`](FormalEpistemology/Basic.lean) | distributions on a finite type, with values in an ordered field; conditional probability, Bayes’ theorem, expectation, observations |
| [`FormalEpistemology.Confirmation`](FormalEpistemology/Confirmation.lean) | the difference, ratio, likelihood and Kemeny–Oppenheim measures; where they agree and where they order hypotheses differently; Hempel’s conditions; the ravens |
| [`FormalEpistemology.Agreement`](FormalEpistemology/Agreement.lean) | knowledge from partitions; common knowledge by reachability, by iteration and as a greatest fixed point; Aumann’s agreement theorem |
| [`FormalEpistemology.Jury`](FormalEpistemology/Jury.lean) | Condorcet’s jury theorem: growth with the size of the jury, the limit, and the reverse below one half |
| [`FormalEpistemology.Accuracy`](FormalEpistemology/Accuracy.lean) | the Brier score: strict propriety, dominance of incoherent credences, conditioning as the plan with the best expected accuracy |
| [`FormalEpistemology.Information`](FormalEpistemology/Information.lean) | Good’s theorem on free information; reflection and the tower property |
| [`FormalEpistemology.Belief`](FormalEpistemology/Belief.lean) | belief with a threshold and conjunction; the lottery and the preface; how many beliefs are always consistent |

For example:

```lean
theorem agreement (hp : 0 ≤ p) (f : ∀ i, Ω → S i) (A : Finset Ω) (q : ι → K) {ω : Ω}
    (hω : 0 < p ω) (h : ω ∈ CommonKnowledge (fun i => Setoid.ker (f i))
      {ω' | ∀ i, cond p A (evidence (f i) (f i ω')) = q i}) (i j : ι) : q i = q j

theorem strictMono_majority (h₀ : 1 / 2 < c) (h₁ : c < 1) : StrictMono (majority c)

theorem coherent_iff_not_dominated [Nonempty Ω] (A : ι → Finset Ω) (c : ι → ℝ) :
    Coherent A c ↔ ¬ ∃ c', ∀ ω, brier A c' ω < brier A c ω
```

Distributions can have rational values, so concrete cases can be computed:

```lean
example : majority (3 / 5 : ℚ) 1 = 81 / 125 := by decide +kernel
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FormalEpistemology"
git = "https://github.com/moenarch-research/formal-epistemology"
rev = "v0.1.0"
```

Then `import FormalEpistemology`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

All probability spaces are finite. The values lie in any ordered field, except in the dominance theorems and in the limits for juries, which are for the real numbers. The theorems on the lottery and the preface that need large numbers assume that the field is Archimedean. Finite sums are used instead of Mathlib’s measures, so that examples can be computed.

`P(A | B)` is 0 if `P(B) = 0`, by Lean’s division. Theorems for which this matters assume that the probability is positive.

Accuracy is measured by the Brier score only. The general theorem of Predd and others for all continuous strictly proper scores is not covered. The propositions need not form an algebra. If they are all events, coherence is the same as the axioms of probability (`coherent_iff_axioms`).

The jury theorem is for voters who are independent and equally competent, and for juries of odd size.

Aumann’s theorem is stated for a finite space, any set of agents, and a world of positive probability. Aumann assumes that no agent has a cell of probability 0; here such cells are allowed (`agreement_of_pos`). `no_bet` is only a simple case of the theorem of Milgrom and Stokey.

The theorems on ravens state their assumptions as hypotheses. The library does not say which of them are right for real ravens.

Reflection is proved for agents who will condition on an observation, not as a norm for all changes of credence. Dutch books are not covered.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The numerical examples are proved with `decide +kernel`: Lean’s kernel computes the rational numbers.

## Related work

* [GameTheory](https://github.com/elazarg/GameTheory) proves Aumann’s theorem for probability mass functions (`GameTheory/Epistemic/Agreement.lean`).
* [avon-fe-common-knowledge-no-trade-lean4](https://github.com/ronak14p/avon-fe-common-knowledge-no-trade-lean4) has Aumann’s theorem, the no-trade theorem of Milgrom and Stokey, and bounds for finite dialogues.
* [avon-fe-scoring-rules-lmsr-amm-lean4](https://github.com/ronak14p/avon-fe-scoring-rules-lmsr-amm-lean4) proves that the quadratic, spherical and logarithmic scores are strictly proper, and goes on to prediction markets.
* [vbm](https://github.com/witt3rd/vbm) treats proper scoring rules, among them the Brier score, in its part on forecasts.

## Origin

Written for moenarch-research.

## References

* R. J. Aumann, *Agreeing to Disagree*, The Annals of Statistics 4 (1976)
* V. Crupi, *Confirmation*, Stanford Encyclopedia of Philosophy
* I. J. Good, *The White Shoe is a Red Herring*, British Journal for the Philosophy of Science 17 (1967)
* I. J. Good, *On the Principle of Total Evidence*, British Journal for the Philosophy of Science 17 (1967)
* H. Greaves and D. Wallace, *Justifying Conditionalization: Conditionalization Maximizes Expected Epistemic Utility*, Mind 115 (2006)
* J. M. Joyce, *A Nonpragmatic Vindication of Probabilism*, Philosophy of Science 65 (1998)
* D. C. Makinson, *The Paradox of the Preface*, Analysis 25 (1965)
* R. Pettigrew, *Epistemic Utility Arguments for Epistemic Norms*, Stanford Encyclopedia of Philosophy
* J. B. Predd and others, *Probabilistic Coherence and Proper Scoring Rules*, IEEE Transactions on Information Theory 55 (2009)
* P. Vanderschraaf and G. Sillari, *Common Knowledge*, Stanford Encyclopedia of Philosophy

## Licence

[Apache 2.0](LICENSE)
