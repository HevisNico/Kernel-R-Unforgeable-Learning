# Priority review for The cost of hidden memory on graphs

17 December 2026 · [Manuscript](bridge.pdf) · [Proofs](bridge.tex) · [Checks](check_bridge.py) · [Recorded output](bridge.txt)

## Finding and scope

The binary curve, the degraded broadcast parametrization, the possibility of hiding irreversibility from small observations and the use of expansion in coding have clear antecedents. No equivalent of the **joint statement** in Theorems 1, 2 and 7 was located in this search. This is a working assessment. It does not settle priority. In particular, a result expressed in terms of constrained image sizes, common randomness or local limits could have been missed.

The setting fixes a family of bounded-degree graphs in advance. The update uses fixed-radius functions of the state and independent local seeds, with independent final bit flips. The global uniform law is stationary. A word can be prepared globally and is decoded from one snapshot at its specified positive delay. The limits first keep the update radius and the delays fixed, with graph size and observation width growing, then take the closure over finite radii. Theorem 7 replaces the observation requirement by convergence to independent coins on fixed neighborhoods in spatial average. The graph family is optimized over subsequences.

### What comes from the earlier manuscripts

| Earlier manuscript | Used here | Additional question |
| --- | --- | --- |
| [How much irreversibility can local observations miss?](capacity.pdf) | The parameter $\theta$, the partition into small pieces and an expanding remainder, local low-rank masks, the copy and cycle updates, the sharp stationary arrow and one-step mutual information | Can the same graph family support **reliably decodable chosen words** at arbitrary fixed delays, subject to a preparation budget? |
| [What does a reliable memory require?](records.pdf) | The distinction between stationary reading, writing and waiting, the entropy-deficit cost, the stationary spectral bound and the path comparison | What is the exact extensive rate curve on general bounded-degree families? |
| [How rare is a reliable record?](eligibility.pdf) | Prior selection of an event and a fair message, with no future information in the decision | Can one match the exponent for a tuple of messages at positive density with the same implementation that meets the writing bound? |

The companion papers are part of the same research program. Their inclusion documents dependencies. They provide no independent validation of the new argument. The new manuscript repeats the geometric steps needed for its main assertions. The spectral and pure-path comparisons on pages 22–23 cite the earlier manuscript separately.

## Closest mathematical precedents

### 1. The scalar formula has a direct antecedent

[Wyner and Ziv, part I](https://doi.org/10.1109/TIT.1973.1055107) give the binary entropy inequality known as Mrs. Gerber's lemma. [Wyner, part II](https://doi.org/10.1109/TIT.1973.1055108) applies it in multi-user communication. [Asoodeh and Calmon, equation (24)](https://doi.org/10.3390/e22111325) give the binary information bottleneck. Setting their input bias to one half, the crossover to $p_T$, and the bottleneck rate to $z/s$ gives exactly $F_{s,T}(z)/s$ for $0\le z\le s$. The scalar formula itself should be credited to that literature.

The proposed step on [page 8](bridge.pdf#page=8) is to bound the deficit after every autonomous transition by the **same smaller dimension** $N$, for arbitrary input laws and conditioning variables. Peeling does not guarantee independent outputs across the discarded and retained sets. Revealing the ideal interior to bound the remaining entropy handles that dependence. Neither the encoder mixture nor the success-conditioned law has to be stationary. In particular the cost $n-H(X_0\mid M)$ can include a nonzero divergence of the mixture from uniform.

### 2. Several readout times give a familiar broadcast region

[Bergmans](https://doi.org/10.1109/TIT.1973.1054980) and [Gallager](https://www.mit.edu/~gallager/papers/paper3.pdf) are the classical references for superposition and degraded broadcast channel capacity. In the effective binary channel the receivers at different times are ordered by degradation. The parameters and entropy differences on [page 6](bridge.pdf#page=6) are exactly of this kind. [Csiszár and Körner, Chapter 15](https://doi.org/10.1017/CBO9780511921889.018) is relevant background for the relation between entropy and image sizes.

For the converse an arbitrary permitted graph update can mix coordinates nonlinearly. The proof bounds a conditional entropy deficit recursively, spending the bits due at each readout. For achievability one common mask must pass the parent and child tests on [pages 15–16](bridge.pdf#page=15). The parent test controls the denominator in the packing estimate even for an incorrect mask. The expurgation on [page 17](bridge.pdf#page=17) produces disjoint equally sized unions of entire cosets. This supplies exact initial privacy, maximal error control and an eligibility event with the required exponent.

### 3. Fixed error and the meaning of the budget

[Tyagi and Watanabe](https://arxiv.org/abs/1805.04625) develop strong converses by a change of probability measure. [Oohama](https://arxiv.org/abs/1504.05941) gives a strong converse exponent outside the degraded broadcast region for discrete memoryless channels. [Hoeffding](https://doi.org/10.1080/01621459.1963.10500830) provides the bounded-variable exponential estimate. The distinction between long-term and short-term constraints at nonzero error has a precedent in the power-constrained setting of [Yang, Caire, Durisi and Polyanskiy](https://arxiv.org/abs/1406.5422).

The calculation on [pages 9–11](bridge.pdf#page=9) allows both local kernels and noise to change under conditioning on correct decoding. The entropy loss over a fixed interval is $O(\lambda+\sqrt{n\lambda})$ for $\lambda$ equal to the negative logarithm of joint success. The instantaneous comparison uses a bounded-differences argument **conditional on the ideal frame**. Treating the mixture as independent noise would be unjustified. The result gives exponential decay outside the region for peak density and waiting. For an average deficit one can spend the error allowance by preparing independent fair bits on some runs. A success-conditioned entropy bound rules out a larger saving.

### 4. Local randomness, graphs and secrecy

- [Schramm](https://arxiv.org/abs/0711.3808) and [Elek](https://arxiv.org/abs/1204.0449) give context on hyperfiniteness, amenability and graph limits. [Csóka, Harangi and Virág](https://arxiv.org/abs/1811.09560) connect entropy and expansion for outputs generated from independent inputs.
- [Hutchcroft, Rospuskova and Tamuz](https://arxiv.org/abs/2602.12571) and [Peretz and Kraizberg](https://arxiv.org/abs/2606.01963) are particularly relevant to the limits of local coordination. Their questions motivate comparison with a prescribed network and local randomness. Theorem 7 uses a spatial average of errors in two-frame laws, followed by a fixed-scale argument before sending the expansion cutoff to infinity.
- [Baspin](https://arxiv.org/abs/2309.16411) relates the structure of linear codes to embedded expanders. [Dodis, Lovett and Wichs](https://eccc.weizmann.ac.il/report/2026/059/) study high independence with local evaluation. The geometric mask used here is inherited from [the companion capacity result](capacity.pdf#page=10). [Mazumdar](https://arxiv.org/abs/1408.4862) studies storage with local repair of a failed node. Here the repair operation is absent and the readout is global.
- [Ozarow and Wyner](https://doi.org/10.1002/j.1538-7305.1984.tb00072.x) study observation of bounded subsets of transmitted coordinates. [Cachin](https://doi.org/10.1016/j.ic.2004.02.003) provides a comparison with statistical concealment in steganography. This manuscript imposes a conditional coin law on each transition in the exact version, with uniformity on observed initial coordinates achieved separately. The global law of the prepared frame can differ substantially from uniform.

### 5. Memory, noise and the arrow of time

[Aharonov, Ben-Or, Impagliazzo and Nisan](https://arxiv.org/abs/quant-ph/9611028) and [Taati](https://arxiv.org/abs/2105.00725) study information loss under repeated noisy dynamics. [Lynn, Holmes, Bialek and Schwab](https://arxiv.org/abs/2203.01916) study how irreversibility enters at higher orders of observation. The [earlier priority review](priority.md) discusses additional precedents for the stationary extremum.

Here there is an exact finite equivalence of all the readout experiments under a known time-dependent permutation of coordinates, while stationary reversal is evaluated with site labels fixed. The same rate and cost can occur at zero arrow or at the extremal arrow in the closed region. Any interpretation as a strictly positive heat cost of remembering would need additional physical hypotheses.

## Points to check in independent review

1. **Quantifiers.** The radius stays fixed as the observation width grows. For Theorem 7 the graph limit precedes the limit in the peeling cutoff. Inverting noise at a growing cutoff with an unspecified observational error would fail.
2. **Change of measure.** The KL divergence on the trajectory must include the ideal frames and the messages. Ordinary independence cannot be assumed after selecting successful runs.
3. **Coding.** Trimming must preserve all the code tree branch sizes, the common coset invariance of the future and uniformity of the message tuple on the waiting set.
4. **Converse scope.** Time symmetry of local pairs alone is insufficient for storage. A noisy copy on a path is a counterexample. Full uniform stationarity and fixed positive delays are retained in both versions.
5. **Scale.** A family with $\theta=0$ can still contain arbitrarily large small expanders. The statement concerns rates per site. It does not classify the cost of a single bit or a growing sequence of deadlines at a fixed radius.

## Search record

The search used web results, arXiv literature queries, journal metadata, author copies, ECCC and the three companion reviews. Representative search strings are listed below. Some records were accessible only as abstracts or indexed descriptions. The review was targeted, with no exhaustive citation graph, patent search or claim of completeness.

- `"Mrs Gerber" information bottleneck binary symmetric input channel fixed entropy conditional entropy information rate binary convolution Wyner Ziv`
- `binary symmetric degraded broadcast channels capacity region superposition coding Bergmans gallager Cover Mrs Gerber lemma conditional entropy code satellite strong converse arxiv`
- `"strong converse" "degraded broadcast" feedback Ahlswede Korner Oohama Tyagi Watanabe discrete memoryless physically degraded capacity`
- `wiretap channel type II degraded broadcast secrecy superposition bounded observations imperfect secrecy subset finite block exact secrecy weak wiretap constrained randomness capacity region`
- `'image size' characterization sets broadcast channel Körner Marton Ahlswede change of measure Hamming converse stochastic encoder conditional entropy typical decoding entropy size`
- `hidden memory capacity graphs hyperfinite Baspin locally embeddable expander codes rate memory local secret sharing bounded degree graphs noisy reversible capacity limits`
- `"Baspin" "expander" locally embedded rate distance codes hyperfinite bounded degree local checks separators connectivity arxiv`
- `"local" memory capacity "k-wise" independent noisy automata graph expanders capacity noisy reversible storage "entropy" error correction bits graphs`
- `cellular automata cryptic hidden higher order memories reversible parity correlations mutual information global localization time transfer storage capacity graph time reversal rate`
- `information-theoretic coding for noisy storage graph locality 'storage capacity' coding graphical storage memory networks hyperfinite locally recoverable storage constrained graphs storage capacity binary codes Mazumdar`

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
