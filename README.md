# A One-Pass Approximation Scheme for Maximum-Weight Matching in Random-Order Streams

Alireza Farhadi, Mohammadtaghi Hajiaghayi, and Mohammad Mahdavi

For every fixed $0<\epsilon<1$ and every $0<\delta<1$, a randomized one-pass algorithm returns a matching of weight at least $(1-\epsilon)\mathrm{OPT}$ with probability at least $1-\delta$. The edges of a simple graph on a known vertex set arrive in uniformly random order. Edge weights may be arbitrary positive rationals, and the algorithm needs neither the stream length nor the weight range in advance.

Theorem 1.1 bounds peak space by $O_\epsilon(n\Lambda^{C_\epsilon}(B+\Lambda))$ bits, where $\Lambda=1+\log(2n/\delta)$ and $B$ is the largest width of a supplied binary numerator or denominator ($B=1$ for an empty stream). For fixed $\epsilon$, the running time is polynomial in $n$, $B$, and $\Lambda$. Word-sized weights and inverse-polynomial failure probability give semi-streaming space.

[Read the paper](main.pdf) · [LaTeX source](paper/main.tex) · [Lean project](lean/)

## Verify the theorem

The declaration `MatchingPTAS.random_order_matching_ptas` verifies Theorem 1.1, including feasibility on every run, the approximation probability, and worst-case bit operations and peak working space for the same execution. The unit-weight and bipartite guarantees follow by specialization. [Main theorem](lean/MatchingPTAS/WeightRandomOrderPTAS.lean) · [Guarantee on the input words](lean/MatchingPTAS/WeightInputGuarantee.lean) · [Cardinality and bipartite corollaries](lean/MatchingPTAS/WeightOnlineReceipt.lean)

From the repository root, run the following commands with Lean's Elan toolchain manager installed. The project pins Lean 4.33.0 and Mathlib. The cache command downloads precompiled Mathlib dependencies.

```sh
cd lean
lake exe cache get
lake build
```

To inspect the axioms used by the main theorem, run this command from `lean/`.

```sh
printf '%s\n' 'import MatchingPTAS' '#print axioms MatchingPTAS.random_order_matching_ptas' | lake env lean --stdin
```

Lean reports `propext`, `Classical.choice`, and `Quot.sound`.

## Build the paper

From the repository root, run the following command with Tectonic to regenerate [main.pdf](main.pdf).

```sh
tectonic --outdir . paper/main.tex
```

## Guide to the formal proof

<details>
<summary>Proof components and their Lean files</summary>

| Part of the proof | What Lean checks |
| --- | --- |
| Stream and matching model | Every permutation of the original weighted edges has probability exactly `1/m!`. Drawing binomial window sizes on that permutation has the same law as independently marking the remaining edges, including the order of both the prefix and suffix. For a graph with matching number ν, an edge buffer of size 2nν suffices. [Stream](lean/MatchingPTAS/Stream.lean) · [Window law](lean/MatchingPTAS/QuotaSequence.lean) · [Buffer](lean/MatchingPTAS/SmallMatching.lean) |
| Unknown stream length | For bounded integer weights, a one-pass machine transfers the fixed-length guarantee to the completed prefix selected at end of stream. When the input fits in the buffer, a bounded local search returns original records. [Prefix machine](lean/MatchingPTAS/UnknownLengthGuarantee.lean) · [Buffer decoder](lean/MatchingPTAS/WeightOperationalBuffer.lean) |
| Local improvements | Two matchings with a large weight gap admit many vertex-disjoint improving paths or even cycles of bounded length. On bounded-degree graphs, the randomized routine returns a feasible matching on every tape and reaches the additive target with exponentially small failure probability. [Short-improvement lemma](lean/MatchingPTAS/ImprovementTheorem.lean) · [Randomized local matching theorem](lean/MatchingPTAS/ImprovementSeedTheorem.lean) |
| Dual progress | Bipartite duality and the increase in the regularized potential imply a finite-round matching guarantee, conditional on sampling success and the stated bounds on missed edges and changed eligibility. [Inner rounds](lean/MatchingPTAS/PriceRoundIteration.lean) · [Potential](lean/MatchingPTAS/PriceMinimum.lean) · [Vertex deletion](lean/MatchingPTAS/PriceRestriction.lean) · [Local price convergence](lean/MatchingPTAS/PriceOptimalityIteration.lean) |
| Random cuts | With a fresh random vertex coloring, the proof bounds the probability that the inner routine succeeds but the outer round makes too little progress. A finite sequence of successful rounds gives a retained matching of weight at least (1−ε)OPT. [One-round bound](lean/MatchingPTAS/OuterCutSeed.lean) · [Conditional final guarantee](lean/MatchingPTAS/OuterCut.lean) |
| Sampling | Lean bounds the moments of surviving neighborhoods after endpoint sampling and verifies a rational-polynomial approximation of the degree cutoff. A single initial sample bounds total score error, squared error, maximum vertex weight, and the degree moment needed by later stages. This also holds for the empty starting graph. For one degree-capped stage, Lean bounds the total weight of vertices whose observed two-interval estimates differ too much from the true sum of neighbor scores. Given the conditional training error bounds, the one-pass suffix sampler returns original edges. One probability bound covers too small a matching, too many accepted records before the cap, and too large a returned archive. [Neighborhood bound](lean/MatchingPTAS/CensorMoments.lean) · [Total score error](lean/MatchingPTAS/PatternSurrogate.lean) · [Initial sample](lean/MatchingPTAS/ReferenceReady.lean) · [Estimator coefficients](lean/MatchingPTAS/PatternSamplingTarget.lean) · [Estimates on the physical interval](lean/MatchingPTAS/PhysicalStage.lean) · [Bound for the original graph](lean/MatchingPTAS/FullStage.lean) · [Capped suffix sampler](lean/MatchingPTAS/SamplingAcquisitionConfidence.lean) |
| Adaptive sampling | The degree-test window propagates a bound on the size and weighted degrees of the next candidate graph. The same window bounds the number of low-degree vertices removed by mistake. The probability that the initial sample or any load or degree test exceeds its error budget across S adaptive stages is at most [3+5n+S(3+4n)] exp(−ℓ). Up to a vertex’s first inaccurate estimate, its true load stays within the threshold error. Lean bounds the subsequent total load charged to exceptional vertices in terms of the per-stage error budgets. [Degree transition](lean/MatchingPTAS/TrainingDegreeTransition.lean) · [Joint training probability](lean/MatchingPTAS/TrainingJointLaw.lean) · [Choice of sampling parameters](lean/MatchingPTAS/AcquisitionParameters.lean) · [Total interval length](lean/MatchingPTAS/TrainingSchedule.lean) · [First-failure bound](lean/MatchingPTAS/SamplingFirstFailure.lean) · [Sum across stages](lean/MatchingPTAS/SamplingScaleBudget.lean) |
| Arbitrary weights | A one-pass machine accepts positive rational weights with unknown range. Given the bounded-integer guarantee on each live block, it returns original edges forming a matching and achieves the requested approximation and confidence. The number of live blocks is logarithmic in n for fixed ε. [Accuracy and confidence](lean/MatchingPTAS/WeightAllWeights.lean) · [Original records](lean/MatchingPTAS/WeightBlockProbability.lean) · [Live blocks](lean/MatchingPTAS/WeightLiveBank.lean) |

The operational proofs cover a [bounded-retry rational coin](lean/MatchingPTAS/ResourceCoins.lean), [enumeration of fixed-size edge sets](lean/MatchingPTAS/ResourcePatterns.lean), [construction of a local neighborhood by scanning stored edges](lean/MatchingPTAS/ResourceView.lean), and [a polynomial bound on the number of candidate masks examined by the final matching decoder](lean/MatchingPTAS/ResourceDecoderCost.lean).

The [known-length controller](lean/MatchingPTAS/ResourceKnownController.lean) processes each original record and decodes a matching from stored records. Lean proves the [window law for its complete execution](lean/MatchingPTAS/CausalMarkedHistory.lean). The [single-call theorem](lean/MatchingPTAS/SamplingLargeRank.lean) bounds the failure probability of both finding a matching and respecting the archive cap. For original matching number r and eligible matching number m, the call finds a matching of size at least m/33 − 3κr outside the failure event. The theorem applies above a confidence-dependent rank threshold. A [full-input buffer](lean/MatchingPTAS/SmallRankController.lean) handles smaller ranks at any known horizon.

The [arbitrary-weight algorithm](lean/MatchingPTAS/WeightOutputFeasible.lean) returns a feasible matching on every run. The [large-rank reduction](lean/MatchingPTAS/AllWeightsFromLarge.lean) transfers accuracy and confidence from bounded integer weights to arbitrary positive rationals. For the fully configured algorithm, Lean [bounds the bits needed to encode the state between records](lean/MatchingPTAS/CausalPublicSpace.lean), including every active weight block and stream-length guess. The bound is $O_\epsilon(n\Lambda^{C_\epsilon}(B+\Lambda))$, with $\Lambda=1+\log(2n/\delta)$.

The [all-graph accuracy theorem and the cardinality and bipartite corollaries](lean/MatchingPTAS/Approximation.lean) use a single one-pass algorithm for arbitrary positive rational weights and unknown stream length and weight range. It returns a feasible matching on every run. For every graph, the returned weight is at least $(1-\epsilon)\mathrm{OPT}$ with probability at least $1-\delta$.

The dense-case proof analyzes all price tests on [one random ordering of the original edges](lean/MatchingPTAS/CausalMasterHistory.lean). Whenever the preceding tests pass, the next archive fits. This [bounds the probability of the first failed test](lean/MatchingPTAS/SamplingCapacityRisk.lean). If every test passes, the algorithm [reaches the end of the stream](lean/MatchingPTAS/SamplingCapacityEOF.lean), and each archive [contains a matching of the required size](lean/MatchingPTAS/CausalCertifiedRanks.lean). The [joint confidence bound](lean/MatchingPTAS/CausalMasterConfidence.lean) combines those events with the losses from sampling and the random cuts.

The [one-pass algorithm in Section 6](lean/MatchingPTAS/WeightOriginalRouter.lean) keeps each original rational weight as long as one of its copies retains the corresponding edge. Lean proves that comparing the final candidates using those stored weights returns exactly the same matching as comparing them using the input graph’s weights, including ties. It proves feasibility and the $(1-\epsilon)$ approximation with probability at least $1-\delta$ for this implementation, using the [smallest power of two at least $20/\epsilon$](lean/MatchingPTAS/WeightManuscriptBase.lean).

Algorithm 1 recovers a matching by flipping short improving alternating paths or even cycles. Lean verifies its stopping rule: once no such improvement exists, the matching has at least the required fraction of the stored optimum. The formalized decoder searches bounded vertex sets and may install several improvements at once. [Stopping rule](lean/MatchingPTAS/ManuscriptAugmentations.lean) · [Decoder](lean/MatchingPTAS/ResourceDecoder.lean)

The [one-pass implementation using fair random bits](lean/MatchingPTAS/WeightFairAccuracy.lean) has the same approximation, confidence, and between-record storage bounds. Every coin toss uses a public, finite retry limit. Lean bounds the [total random bits](lean/MatchingPTAS/WeightCopyBitBudget.lean) over all weight blocks and length guesses, including discarded copies. The [physical output decoder](lean/MatchingPTAS/WeightRouterEOFExecution.lean) reads the retained records in their stored order. Lean proves the [approximation and confidence bound for its returned matching](lean/MatchingPTAS/WeightRouterEOFAccuracy.lean). It also gives a [polynomial bound](lean/MatchingPTAS/WeightOuterPolynomial.lean) on the combined cost of routing the stream and merging the final reports, including table transfers. The [input adapter](lean/MatchingPTAS/ResourceInputFractions.lean) accepts unreduced positive fractions and charges for reducing each arriving weight. The [one-pass program](lean/MatchingPTAS/WeightPackedInput.lean) tracks the largest binary field width seen so far. At the end of the stream it reads the stored weights to compare the candidate matchings. Its resource bound includes this comparison, the decoder’s temporary registers, and the space occupied while replacing stored records. [Running width](lean/MatchingPTAS/WeightRunningWidthRun.lean) · [Final comparison](lean/MatchingPTAS/WeightPackedFinish.lean) · [Decoder workspace](lean/MatchingPTAS/WeightPackedDecoderPeak.lean)

</details>
