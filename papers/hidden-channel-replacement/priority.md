# Priority review for What does the graph decide?

**Kernel R · 19 December 2026** · [Manuscript](paper.pdf) · [Search log](search-log.md) · [Reproduction](README.md)

## Assessment

Several broad claims have close precedents. Channel replacement, comparison through entire classes of decisions, preserving a distribution for each message with shared randomness, and searching exponentially many positions at a divergence threshold all predate this draft. Earlier Kernel R papers also supply the graph fraction and the sharp numerical optima used here.

The review found no earlier statement among the sources examined that gives the same two directions of simulation and transmission under the four specified tests, assistance rules and order of limits. The strongest question for further review concerns the split movie. Can the passive constraint alone, with bounded local dynamics and noise, yield a single simulator for the whole sublinear relative-entropy class and a code with stationary inputs for each message? A second question concerns detection and localization at overlapping edges of one path. Both proposed answers depend on precisely stated assumptions.

A comparison below describes the passages that bear on a claim. It cannot certify first discovery, correctness or independence. Reference numbers follow [pages 23–25](paper.pdf#page=23). Dates identify the cited versions or first postings where available. Dates of earlier related arguments can differ.

## What was already in Kernel R

| Source | Existing result used here | Consequence for attribution |
| --- | --- | --- |
| [Graph paper, Zenodo v1](https://zenodo.org/records/25321004) [1], 17 December 2026 | The induced expansion fraction, graph partition, local masks and an extremal arrow of time. | Treat the geometry and the sharp local arrow as inputs. The related [memory paper](https://zenodo.org/records/25330732) explains the graph law for hidden memory. |
| [Tomography manuscript at the merge of PR 126](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/24df0515d1877121cdfb3a7c96529cc9ca7d2231/papers/local-arrow-of-time/tomography.tex) [2], merged 19 December | Theorem A simulates calls to a device known by label to the sender with free quantum feedback. Theorem B gives three capacities and the exact recovery of physical uses. Corollary 8 gives the classical prepared-message and stationary memory maxima even under an averaged test. Corollary 9 allows classical feedback for label simulation. | Credit these rates and the Pauli construction to [2]. The present sender supplies an input to a known channel. The upper simulation uses forward communication only. A capacity converse by itself need not provide that simulator. |
| [PR 138 at c441420](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/c441420a457a174731d1e9c57ae418b51977610e/papers/seeing-times-arrow) [3,4], 19 December | Distributed tests on independent pairs and on a single path. The half-rate paper supplies the two-step reset for the independence test, the bounds on memory and time asymmetry, the joint endpoint and the constructions. | All uses of those estimates are conditional on that separate draft. The present conclusions do not independently confirm its proofs. Its [own priority assessment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/c441420a457a174731d1e9c57ae418b51977610e/papers/seeing-times-arrow/priority.md) discusses common randomness, sampling and erasure entropy. |

The geometry has further antecedents in [Schramm](https://arxiv.org/abs/0711.3808), [Elek](https://arxiv.org/abs/1204.0449) [41], [Baspin, Proposition 19](https://arxiv.org/abs/2309.16411) [42] and [Baspin and Williamson](https://arxiv.org/abs/2410.10194) [45]. Hyperfiniteness, expansion arguments and graph-constrained codes have long histories. The present draft takes the quantitative graph results from [1,2].

## Claim by claim

### 1. Replacement and task comparison, pages 3–4 and 17–18

- [Shannon, 1958](https://doi.org/10.1016/S0019-9958%2858%2990239-0) [46] defines channel inclusion. [Raginsky, 2011, Theorem 1](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf) [24] bounds the loss in code error by Shannon deficiency. [Nasser, 2017, Theorem 2](https://arxiv.org/abs/1705.01394) [25] characterizes exact inclusion by achievable payoffs in communication games. [Jenčová](https://arxiv.org/abs/1512.07016) [47] studies quantum comparisons via postprocessing. These precedents rule out a general claim of first comparison by tasks.
- [Koetter, Effros and Médard, Corollary 5](https://arxiv.org/abs/1007.1033) [20] replace a memoryless point-to-point link in a network at capacity. [Jalali and Effros, Theorem 2](https://arxiv.org/abs/1110.3559) [21] compare distortion regions for memoryless sources and networks of independent point-to-point channels. Here the large parameter is the size of one graph device. Its transition can have correlated coordinates. Its construction must also pass a passive test.
- The step from simulation to bounded external scores follows by contraction and composition. The cost formula (2) and the graph comparison follow once both directions of Theorem 1 hold. A related computational formulation of risk transfer appears in [Akdemir](https://arxiv.org/abs/2512.24860). The present simulation allows unbounded local computation.

**Scope.** The first direction applies to every admissible sequence. For transmission one selects good devices on suitable subsequences, independently of the external task. The result orders optimal first-order task densities for a fixed row with matching assistance and a positive limiting ordinary cost. It gives no Blackwell order between individual devices and makes no equal-size guarantee. The zero-rate case can leave a one-bit task undecided.

### 2. Classical inputs and the stationary movie, pages 6–9

[Harsha et al.](https://doi.org/10.1109/TIT.2009.2034824) [6] and [Cao et al., Theorems 2 and 4](https://arxiv.org/abs/2212.11666) [7] precede the rejection sampler and one-use simulation comparison. [Tyagi et al., Theorem 7](https://arxiv.org/abs/1504.05666) [26] give an information-spectrum expression for simulation of general protocol sequences with specified input distributions. [Verdú and Han](https://doi.org/10.1109/18.335960) [9] supply the coding framework. The review assigns no priority to the sampler, threshold decoder or information-spectrum method.

| Question | Earlier text | Comparison with this draft |
| --- | --- | --- |
| What if a memoryless channel must have a prescribed product input law? | [Yu and Tan, v3, Definition 15 and Theorem 9](https://arxiv.org/abs/1712.06804v3) [27] obtain Gács–Körner common information. | The decoder in that model has no common codebook randomness with the encoder. On page 8 both parties know a fresh random codebook. Each fixed message has the target law after averaging those coins. Conditioning on their realized value would break the assertion. |
| Can shared coins preserve the law separately for every message? | [Chen and Gündüz, v2, Theorems 1 and 2](https://arxiv.org/html/2610.15976v2) [28]. First posted 11 October 2026, revised 25 November. The policy law is preserved given state, past common coins and message. A fixed transmitted message is recovered along a growing trajectory under Assumptions 1 and 2. | This is a direct precedent for the preservation principle. Here one spatial transition transports an exponentially growing message set at fixed positive rate slack. Its full input word has law π for each message. The converse covers an entire class of input laws simultaneously. |

The particular argument to check in Lemma 2 starts with the reset already established in [4]. Three updates from a deterministic start give the last stationary pair. Bounded differences for the site-time seeds gives an exponential tail, and binary relative-entropy contraction transfers it to every input with divergence at most a prescribed sublinear allowance. The simulator is common to this class. The allowance concerns the actual input law. The proof replaces calls from last to first so each original input marginal is still available. Hiding only reversal does not imply the reset used here.

### 3. Quantum simulation and the dynamic region, pages 10–12 and 14–17

[The quantum reverse Shannon theorem, Theorem 3(d)](https://arxiv.org/abs/0912.5537) [13] and [Cheng, Gao and Berta, Remark 5.5](https://arxiv.org/abs/2304.12056) [30] already cover coherent feedback with the environment kept at the sender. [Cao, Jain and Tomamichel, Proposition 3](https://arxiv.org/abs/2403.14416) [29] study worst-case receiver simulation with a reference. For [Oufkir, Fawzi and Berta](https://arxiv.org/abs/2410.08140) [31] the comparison uses the corrected Section 5, especially Proposition 5.2, taking account of the erratum on page 3.

Lemma 3 is an application of convex splitting and continuity of dilations. Its role is to retain the sender's systems for the remaining channel uses. The steps to audit are the forward cut of the output circuit and the accumulated completely positive domination bound (10). A sum of local trace distances need not vanish. [Noisy quantum data hiding](https://arxiv.org/abs/1507.06038) [43] puts restrictions on output measurements, a different observation rule from the local Choi test.

[Wilde and Hsieh, Theorem 1](https://arxiv.org/abs/1004.0458) [19] give the ordinary dynamic region. [Leung and Smith](https://arxiv.org/abs/0810.4931) [22] provide the continuity technique. Theorem 5 isolates sufficient conditions on a channel quantity. Corollary 6 keeps a common ensemble for all three inequalities through the graph cut. It uses signed resources and regularizes each fixed device first. At zero graph fraction the ordinary conversion cone remains. Free prior entanglement in Theorem 1 cannot by itself justify Corollary 6.

### 4. Simultaneous alternatives and mixtures, pages 12–14

[Benoist et al., Theorem 2.3](https://arxiv.org/abs/1607.00162) [32] relate time reversal and a Stein exponent in repeated measurements. [Roldán et al.](https://doi.org/10.1103/PhysRevLett.115.250602) [48] study sequential decisions on time direction. [Han and Nomura](https://doi.org/10.3390/e20030174) [33] treat mixed memoryless sources. [Brandão et al., Theorem 2](https://arxiv.org/abs/1308.6702) [34] address adversarial testing. Binary formation and extraction draw on [Wang and Wilde](https://arxiv.org/abs/1905.11629) [15] and [Buscemi, Sutter and Tomamichel](https://arxiv.org/abs/1907.08539) [16].

The feature to check is one forward acceptance event with a separate exponent for each temporal word over the three kernels and each mixture. Summing absolute score deviations makes the error uniform in the number of transitions. Temporal words are fixed alternatives. No adaptive adversary is allowed. The scale is per site and transition. For a single changed transition the error bound on that scale can exceed the signal. This motivated the next result. The unresolved low-noise sector with more resets than reversals remains open.

### 5. One local reversal, pages 18–21

- [Chandar, Tchamkerten and Wornell, 2007 preprint](https://arxiv.org/abs/0708.2911) [35] give the synchronization threshold for an unknown start in a memoryless background. [Chandar, Tchamkerten and Tse, Theorem 5](https://arxiv.org/abs/1007.4872) [36] address nonuniform arrival times in asynchronous communication. Exponential horizons, divergence thresholds and unequal arrival laws have precedents.
- [Li, Nitinawarat and Veeravalli](https://arxiv.org/abs/1302.4776) [37] study outlying sequences. [Qi, Wang and Wilde](https://arxiv.org/abs/1704.01361) [38] develop position-based coding. [Cheng and Gao](https://arxiv.org/abs/2304.12055) [39] give tight convex-splitting estimates.
- [Wilde, 19 November 2026](https://arxiv.org/html/2611.25496v1) [40] is particularly close. Equations (2.2)–(2.4) put a signal at one position with product background registers and a reference. Theorem 3.3 allows two arbitrary position distributions. Theorem D.1 gives a classical sample-size result. The general idea of hiding a position with an arbitrary prior is already explicit there.

In Theorem 7 the candidate observations share frames on a single stationary path. A replacement kernel preserves the stationary marginal. Every unchanged edge keeps its forward marginal even next to the change. Conditional centering of truncated weighted likelihoods yields orthogonal increments under the forward law. This gives bounds for both detection and localization without temporal independence or a mixing-time estimate.

Corollary 8 combines this calculation with [4]. A central observer sees the whole path and searches for exactly one transition generated with the reversed kernel. The two laboratories constrain the device through separate tests on entire movies. The rate is a supremum for a uniform position. The strong converse above the threshold uses the independence test. With reversal alone the proof only rules out convergence to perfect performance above the threshold. The value at equality is open.

## Limits of this assessment

The [search log](search-log.md) records databases, search strings, controls and observed limitations. The review compares stated results and selected proofs. It leaves open equivalent formulations in other literatures, particularly conditional anomaly detection, constrained channel synthesis and channel comparison. The numerical checks only verify finite identities. Independent review of the upstream arguments and of the proposed extensions remains necessary.
