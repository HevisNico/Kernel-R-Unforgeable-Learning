# Prior work on one-bit leakage and consensus avoidance

**Search date** 16 December 2026 · [Manuscript](consensus.pdf) · [Search log](consensus-searches.csv) · [Reproduction](README.md#reproduction)

## Assessment

The search found no external source giving Theorem 1 for the binary shift model, the combination of Theorems 1 and 2, or Theorem 3 for the stated search relation. The most plausible contributions are the quantitative bound for a fixed nonlinear projection under arbitrary binary shifts, the matching additive order of the recovery construction in that class, and the adaptive reduction with explicit tables. Corollary 5 isolates what the reduction gives for an explicit multi-output circuit.

This is a scoped assessment of priority. The two preliminary notes in [PR 109](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/109) already record the single-bit result, the recovery example and the adaptive reduction. This manuscript consolidates those arguments. It adds several simultaneous output bits and a bound for each prescribed output value, with explicit dependence on the output length. An earlier equivalent result in another model or terminology could change this assessment.

## What was compared

The [log](consensus-searches.csv) records 76 web searches, eight searches of indexed arXiv text and two searches of the Consensus research index. The entries include bibliographic lookups and unsuccessful searches. A returned result can be irrelevant or a duplicate. Counts refer to query strings, not papers or independent confirmations. The log omits direct source opens and searches within a document.

The comparison used primary papers, proceedings pages, ECCC reports and arXiv records. The comparison used statements from the full texts of Sun–Wootters, Hwang–Maji–Shkredov–Ye, Venkitesh and Lu–Oliveira–Ren–Santhanam. For Nguyen and Zhang–Wang–Kong the available evidence consisted of the abstracts and indexed summaries of passages. For Li–Yang it consisted of the arXiv abstract. The direct full texts of these three recent preprints were unavailable. The scope comparisons below therefore make no assertion about every lemma in them. Unindexed work, other languages, alternate terminology and revisions after the search date remain possible gaps.

## One-bit observations

Compare the field, the family of linear maps, the observer's output and the quantifiers. In [Theorem 1](consensus.pdf#page=2) the index is uniform, every group of at most $t$ shifts is uniform jointly, and one arbitrary Boolean function is fixed per address. The same projection works for all these systems. In [Section 12](consensus.pdf#page=13), a randomized encoding also permits a prescribed message. In [Theorem 2](consensus.pdf#page=14), one carefully chosen system reveals the index at a larger constant in the square-root term.

| Closest source | Overlap | What changes here |
| --- | --- | --- |
| [Benhamouda, Degwekar, Ishai and Rabin](https://eprint.iacr.org/2019/653), introduction and Shamir results. [Guruswami and Wootters](https://arxiv.org/abs/1509.04764), linear repair | One local bit and linear recovery. In characteristic two, a reconstructed binary linear form can be exposed exactly. | The target is a fixed projection of a seventh power. The recovery example allows arbitrary binary shift matrices. It gives no matching impossibility for Reed–Solomon evaluation sets alone. |
| [Sun and Wootters](https://arxiv.org/abs/2610.12357), Theorem 1.3 and Appendix A | Arbitrary and biased local maps, Fourier estimates and a threshold below one half. | Their Shamir theorem uses prime fields and compares secrets. Here the index is binary, and even in the Shamir application the shared field element is randomized within a prescribed fibre. |
| [Nguyen](https://arxiv.org/abs/2610.17711), abstract and indexed summary of Theorem 5 | Decomposition by supports, dual-code list recovery, higher-order uniformity. | An additive binary character can have unit Fourier mass at one point. The proof counts near-binary words using their supports, and controls a whole ball of parities with a single polynomial factor. |
| [Zhang, Wang and Kong](https://arxiv.org/abs/2611.12325), abstract and proof overview | Weighted estimates split by support and bias give a sufficient rate of 0.489 for prime fields. | We make no improvement claim about this rate. Here the half-width scale refers to the number of binary observations versus the guaranteed independence, with a square-root additive term. |
| [Hwang, Maji, Shkredov and Ye](https://www.cs.purdue.edu/homes/hmaji/papers/HMSY26.pdf), abstract and introduction | One-bit local functions, Reed–Solomon codes and higher-order Fourier analysis. | Their result treats almost all evaluation sets over large prime fields. The bound here is uniform over the allowed binary linear systems and concerns particular nonlinear information. |
| [Venkitesh](https://doi.org/10.4230/LIPIcs.ITC.2026.12), Sections 1 and 3. [Gupta and Mahdavifar](https://arxiv.org/abs/2405.04622), Section IV | Extension fields, physical probes or specified noisy channels. | The observation of each address can be any chosen Boolean function. The application allows every set of distinct nonzero evaluation points within the width bound. |
| [Kumar, Meka and Zuckerman](https://eccc.weizmann.ac.il/report/2020/055/), introduction | Constructing leakage-resilient schemes from extractors. | The theorem starts with a given family of shifts and leaves all maps unchanged. In the Shamir example only the encoding of the constant term changes. |

The most important distinction is between hiding a function of $x$ and hiding $x$ itself. A projection of the form $A((x')^7)$ can be close to uniform given the entire vector of local bits even when some other function of $x$ is exactly determined. The upper construction limits fixed targets against unrestricted voters. It gives no general lower bound against algorithms that inspect the supplied voter.

## Avoidance and derandomization

| Closest source | Comparison with Sections 15–22 |
| --- | --- |
| [Lu, Oliveira, Ren and Santhanam, full version](https://eccc.weizmann.ac.il/report/2024/115/download/), Theorem 1.6 | They give a derandomization implication for a fast low-depth solver for implicit samplers. The present solver can take polynomial time without a depth condition. Its inputs contain explicit tables or all the output wires of a circuit. |
| [The same work, Definition 5.13 and Theorem 5.14](https://eccc.weizmann.ac.il/report/2024/115/download/#page=43) | Their barrier applies to a single Levin reduction from search-GAP-SAT. Here the reduction issues $mB$ adaptive calls. A later test uses the answers to earlier calls, so taking a short list of answers to one query does not give a short list of complete transcripts. |
| [The same work, Conjecture 5.15](https://eccc.weizmann.ac.il/report/2024/115/download/#page=44) | The conjecture concerns a succinct circuit computing any requested output bit. A small voter that reads $N$-bit tables still has access to a large explicit input. No succinct implementation of the earlier answers is obtained. |
| [Li and Yang](https://arxiv.org/abs/2612.15900), definition of generalized range avoidance | Their preimage cutoff and the output length are related. For $r$ seed bits the cutoff here is $2^r-2^{\lfloor r^\gamma\rfloor}$ allowed preimages, and $N$ may greatly exceed $r$. A qualifying word can occur on nearly every seed. |
| [Kernel R, PR 100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/100) and [PR 103](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/103) | The earlier project notes study missing words and sequential choices. The present invariant is the probability that a random table passes one fresh evaluation test on each previous polynomial slice. It yields no missing-word guarantee for those earlier search tasks. |

A precise proposed contribution is the combination of full-table recovery using one common tape, tests of previously chosen slices at independent points, linear amplification of a whole-word probability, and an affine lookup implementation meeting all rank, degree and size promises simultaneously. A polynomial-time solution for the unrestricted query widths is still missing.

## Tools with established precedents

The manuscript makes no priority claim for repeated Cauchy–Schwarz, the Delsarte linear program, the odd-power Weil bound, the Fourier inversion step, polynomial interpolation, the hybrid argument, local list decoding or Trevisan extraction. The relevant references are linked in [the bibliography](consensus.pdf#page=25). In particular, [Linial and Loyfer, Section 2.1](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.48) describe the dual program and [Kopparty, Shaltiel and Silbak, Theorem 4.6](https://eccc.weizmann.ac.il/report/2019/090/revision/2/download/#page=27) state the trace estimate.

## Questions for independent review

- Does an earlier result give a fixed nonlinear projection with the same guarantee for arbitrary binary shift systems, or for every binary Shamir evaluation set with this encoding?
- Does an earlier proof already control a whole Hamming ball of parities by the product-law second moment of one polynomial correction, including biased local functions?
- Is an adaptive equivalence known at the almost-unanimous preimage threshold for explicit circuits of size $N^{1+\alpha}$? A result for ordinary missing words alone would not answer this question.
- Can the slice tests be implemented in a genuinely sublinear implicit sampler? This would affect the comparison with Conjecture 5.15.

The comparison concerns public statements available on the search date. It neither certifies priority nor substitutes for checking the proofs.
