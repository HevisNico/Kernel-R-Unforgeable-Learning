# Priority review for The cost of hidden memory on graphs

Version 2, revised · 17 December 2026 · [Manuscript](bridge.pdf) · [BibTeX](bridge.bib) · [Proofs](bridge.tex) · [Checks](check_bridge.py) · [Recorded output](bridge.txt)

## Full-text correction on Tanabe [37]

**Tanabe is a direct precedent.** The previous assessment used the abstract and understated the overlap. This revision uses [the full 31-page manuscript](https://borowiecki.dev/pdf/2611.35518) of K. Tanabe, [*Thermodynamic limits of information storage under persistent noise*](https://arxiv.org/abs/2611.35518), dated 26 November 2026. Page numbers below refer to that PDF, including the supplementary notes. See also [the comparison in the paper](bridge.pdf#page=37).

| Question | Tanabe [37] | What this changes for Theorem 8 |
| --- | --- | --- |
| What sets the binary-channel ceiling? | [Pp. 2–4, Eqs. (1)–(2)](https://borowiecki.dev/pdf/2611.35518#page=3) give $1-h(q_*)$ with $q_*=\lambda/(2\lambda+\kappa)$, writing $\kappa$ for his repair-rate cap. The converse permits global state dependence, auxiliary variables and time-dependent repair. | The functional form has a direct storage precedent. Our imposed final crossover $p$ is a different parameter. The graph factor and the local observation constraint enter a different optimization. |
| How is information stored? | [Pp. 5–6, Eqs. (7)–(10)](https://borowiecki.dev/pdf/2611.35518#page=5) give an autonomous linear-code memory. The repair rate depends on whether a flip decreases distance to the code. | An autonomous code with no access to the original message is already present. Our update samples a posterior or takes a hard decision, adds a graph-generated mask and writes a new noisy codeword. |
| What is reversible? | [P. 6 and Methods, p. 13](https://borowiecki.dev/pdf/2611.35518#page=13) establish exact aggregate detailed balance. Noise and repair have opposite currents with positive channel-resolved dissipation. See also [Supplementary Note 1](https://borowiecki.dev/pdf/2611.35518#page=22). | Aggregate reversibility combined with reliable coding is prior work. Our $\sigma$ is a divergence of two consecutive observed states. It cannot certify the entropy production of separately resolved physical channels. |
| How is the word prepared? | [Pp. 6 and 13](https://borowiecki.dev/pdf/2611.35518#page=6) condition the stationary law on the intended decoded message, with a consistent coset leader for each syndrome. Uniform averaging returns the full stationary law exactly. | This already implies both stationary-reference preparation costs equal the number of message bits at finite size, as shown below. In our packing the unused cosets can prevent exact equality at finite size. |
| How long, and how local? | [Pp. 6–7](https://borowiecki.dev/pdf/2611.35518#page=7), [p. 14](https://borowiecki.dev/pdf/2611.35518#page=14) and [Supplementary Note 5](https://borowiecki.dev/pdf/2611.35518#page=28) allow logarithmic block lengths for polynomial retention at fixed slack and dissipation accuracy. With a fixed gap and sufficiently large codes the construction also permits exponential times. A physical implementation of fixed range and bounded degree is left open. | Our fixed-radius operations are correction and mask generation. The final readout and the initial encoding can use the whole graph. The deadlines are fixed before the graph limit. The radius can depend on their values and on the target accuracy. This does not resolve Tanabe's physical implementation problem. |
| Which costs and errors are bounded? | [P. 2 and pp. 4–5](https://borowiecki.dev/pdf/2611.35518#page=4) exclude the initial preparation from the retention interval, bound maintenance dissipation and require vanishing error throughout a growing interval. The paper explicitly leaves a strong converse at nonzero block error unclaimed. | Theorem 8 prices preparation or selection and imposes joint error at specified deadlines. Its strong converse for peak cost and waiting applies to that discrete experiment. |

### What follows from the preparation in [37]

Use the notation of this paper, with $2^m$ equally likely messages. Tanabe's stationary measure $\pi_{\mathcal C}$ is invariant under translation by any codeword. The decoding basins $A_a$ partition the state space into translates with probability $2^{-m}$. For $\nu_a=\pi_{\mathcal C}(\cdot\mid A_a)$,

$$
\frac{d\nu_a}{d\pi_{\mathcal C}}=2^m {\bf 1}_{A_a},\qquad D(\nu_a\Vert\pi_{\mathcal C})=D_{\max}(\nu_a\Vert\pi_{\mathcal C})=m.
$$

This identity is our translation of Tanabe's construction into the two budgets. Tanabe does not need to formulate the budget problem for the identity to hold. Theorem 8 gives one bit of preparation per reliable bit **in the closure**, under the additional observation constraint. If the selected bundles together have mass $\alpha$, our message mixture is $\pi$ conditioned on that union, and the extra cost is $\log_2(1/\alpha)$. A vanishing extra cost per site does not imply $\alpha\to1$.

### What distinguishes the experiments

[Corollary 10, p. 38](bridge.pdf#page=38) pairs the posterior copy with an independent reset from the very same stationary distribution. The reset uses one fresh uniform label per short block and the same final flips. Both devices are reversible. The entire stationary distribution of one frame and all transcripts of bounded queries per frame coincide, even over arbitrarily many frames. The capacity gap can approach $\theta[1-h(p)]$ for any fixed positive delay. The common profile is constructed for the comparison. A prescribed stationary law need not have this property. The reset comparison has a one-step analogue within the program in [Kernel R, pp. 42–43](tomography.pdf#page=42).

[Proposition 11, p. 39](bridge.pdf#page=39) tests the specific reversible, time-homogeneous aggregate dynamics of [37]. At any fixed positive sampling lag $t$, each spin's two-time total variation distance from independence is bounded below by $2q_*(1-q_*)e^{-2(\lambda+\kappa)t}$. This follows from the classical spectral representation in [Aldous and Fill, Eq. (3.51)](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch3.S5.html) and stationary flux balance. Thus sampling that process with fixed rates at a fixed lag cannot give the local independence required for Theorem 8. This comparison concerns the attaining reversible example, not every generator allowed in Tanabe's converse.

[Proposition 12, p. 40](bridge.pdf#page=40) addresses a different class. For time-homogeneous, bounded-range single-spin dynamics on a bounded-degree graph with every spin observed and all flip rates between two fixed positive constants, some finite ball retains positive two-time dependence uniformly in graph size. The proof gives an explicit, potentially very large radius and a potentially tiny lower bound. [Chazottes, Collet and Redig, Sect. 4.1, Corollary 4.1](https://doi.org/10.1007/s10955-021-02796-0) already prove injectivity for finite-range translation-invariant lattice spin flips using analytic vectors. Here a finite Taylor estimate controls the support and order needed to detect a trace on arbitrary finite graphs. The conclusion does not cover arbitrary unobserved controllers, externally timed rates or sampling lags diverging with graph size.

**Revised priority assessment.** The defensible claim concerns the joint dependence on a prescribed graph, the observation law, the preparation or waiting constraint, several fixed deadlines and the attainable interval of reversal divergences. The review found no equivalent joint theorem. Priority for a binary-channel storage formula, autonomous linear correction, aggregate detailed balance or conditioning on the decoded message is not claimed. The additional comparisons use established spectral and analyticity arguments. Independent assessment of the bounds and priority remains necessary.

## What changes in version 2

[Pages 26–36](bridge.pdf#page=26) answer a question left open after the one-step calculation in [Kernel R, Corollary 8, p. 43](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/7feb779030b176a963dda358698a4c99dbe62295/papers/local-arrow-of-time/tomography.pdf#page=43). At stationarity we compare the two-frame law on each ball with **the product of that ball's own marginals**. The spatial average of the total variation distances must vanish for every fixed ball radius. The one-frame law can contain spatial correlations. Theorem 7 imposes the additional condition of a uniform global stationary law.

Let $C=1-h(p)$. For every fixed finite list of positive deadlines Theorem 8 proposes the exact closed region

$$
\sum_i \rho_i\le\min\{\theta C,b_{\rm eff}\},\qquad 0\le\sigma\le\theta\Gamma .
$$

Here $\Gamma=(1/2-p)\log_2((1-p)/p)$. For peak density and waiting, $b_{\rm eff}=b$. For average divergence, $b_{\rm eff}=b/(1-\epsilon)$ at tolerated error $\epsilon<1$. Writing can be priced against the stationary law or against uniform coins, as separate experiments. Waiting always uses the stationary law. With the stationary reference, exact detailed balance is compatible with the optimal rate. The alternative construction for the uniform reference approaches zero reversal divergence in the closure.

| Claim | Antecedent | Assessment |
| --- | --- | --- |
| First-step ceiling $\theta C$ and local conditioning | Kernel R [26], Corollary 8 | Already explicit, including stationary information. The argument on pp. 28–29 gives a uniform likelihood bound, exponential converse and simultaneous deadlines. |
| Correct a noisy word between successive readings | Taylor, Kuznetsov, Chilappagari and Vasic, Varshney | Established principle. The model here allows arbitrary noiseless computation inside a fixed ball before the final independent flips. |
| Reversible update using conditional sampling | Data augmentation and reversible intermediate kernels. Tanabe [37] for reversible aggregate storage with code-based repair and conditional initialization | Established mechanism. Its role here is to preserve the correlated stationary law while retaining both the prescribed final flips and small error on logical labels. |
| Exact cost at multiple deadlines while concealing the preparation and fixing the reversal rate | Tanabe [37] for the stationary conditioning identity. Combination in [Theorem 8](bridge.pdf#page=26) | No equivalent joint theorem was located in the sources checked. This is the proposed contribution. |
| Arbitrarily high stationary entropy density and fair marginals of any prescribed finite order | Random linear coding and Fano's inequality | A consequence of the construction. The panel order and entropy tolerance are chosen before the radius. |
| A reversible three-site block at ten steps | Repetition coding and the posterior transition | A worked separation. The three-site rule is used with a mask and a global code. It gives an achievable rate, without a claim of optimality among three-site rules. |

The distinction is already visible at $p=0.1$ and $\theta=1$. At ten steps the uniform ceiling is $0.008332625$ bit per site. The three-site construction yields $0.028552720$ in the closure and the unrestricted stationary optimum is $0.531004406$. The three-site block looks fair one site at a time, yet two sites in the block agree with probability $0.82$. The comparison does **not** show that one fixed set of perfectly fair local observations at every radius admits both optima. Every fixed deadline may use a different finite radius.

## Finding and scope for the uniform case

The binary curve, the degraded broadcast parametrization, the possibility of hiding irreversibility from small observations and the use of expansion in coding have clear antecedents. No equivalent of the **joint statement** in Theorems 1, 2 and 7 was located in this search. This is a working assessment. It does not settle priority. In particular, a result expressed in terms of constrained image sizes, common randomness or local limits could have been missed.

The setting fixes a family of bounded-degree graphs in advance. The update uses fixed-radius functions of the state and independent local seeds, with independent final bit flips. The global uniform law is stationary. A word can be prepared globally and is decoded from one snapshot at its specified positive delay. The limits first keep the update radius and the delays fixed, with graph size and observation width growing, then take the closure over finite radii. Theorem 7 replaces the observation requirement by convergence to independent coins on fixed neighborhoods in spatial average. The graph family is optimized over subsequences.

### What comes from the earlier manuscripts

| Earlier manuscript | Used here | Additional question |
| --- | --- | --- |
| [How much irreversibility can local observations miss?](https://zenodo.org/records/25321004) | The parameter $\theta$, the partition into small pieces and an expanding remainder, local low-rank masks, the copy and cycle updates, the sharp stationary arrow and one-step mutual information | Can the same graph family support **reliably decodable chosen words** at arbitrary fixed delays, subject to a preparation budget? |
| [What does a reliable memory require?](records.pdf) | The distinction between stationary reading, writing and waiting, the entropy-deficit cost, the stationary spectral bound and the path comparison | What is the exact extensive rate curve on general bounded-degree families? |
| [How rare is a reliable record?](eligibility.pdf) | Prior selection of an event and a fair message, with no future information in the decision | Can one match the exponent for a tuple of messages at positive density with the same implementation that meets the writing bound? |
| [How much can all local observations miss?](tomography.pdf#page=43) | Fixed-size blocks in Lemma 1 and the one-step passive bound in Corollary 8 | Can a graph sustain this rate at every fixed deadline, including with a stationary preparation budget and a prescribed arrow? |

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
- [Baspin](https://arxiv.org/abs/2309.16411) relates the structure of linear codes to embedded expanders. [Dodis, Lovett and Wichs](https://eccc.weizmann.ac.il/report/2026/059/) study high independence with local evaluation. The geometric mask used here is inherited from [the companion capacity result](capacity.pdf#page=10). [Mazumdar](https://arxiv.org/abs/1408.4862) studies storage with local repair of a failed node. Here the readout is global. The correction step of Theorem 8 acts after distributed noise, without a designated failed node.
- [Ozarow and Wyner](https://doi.org/10.1002/j.1538-7305.1984.tb00072.x) study observation of bounded subsets of transmitted coordinates. [Cachin](https://doi.org/10.1016/j.ic.2004.02.003) provides a comparison with statistical concealment in steganography. This manuscript imposes a conditional coin law on each transition in the exact version, with uniformity on observed initial coordinates achieved separately. The global law of the prepared frame can differ substantially from uniform.

### 5. Memory, noise and the arrow of time

[Aharonov, Ben-Or, Impagliazzo and Nisan](https://arxiv.org/abs/quant-ph/9611028) and [Taati](https://arxiv.org/abs/2105.00725) study information loss under repeated noisy dynamics. [Lynn, Holmes, Bialek and Schwab](https://arxiv.org/abs/2203.01916) study how irreversibility enters at higher orders of observation. The [earlier priority review](priority.md) discusses additional precedents for the stationary extremum.

In the uniform construction there is an exact finite equivalence of all the readout experiments under a known time-dependent permutation of coordinates, while stationary reversal is evaluated with site labels fixed. The same rate and cost can occur at zero arrow or at the extremal arrow in the closed region. Any interpretation as a strictly positive heat cost of remembering would need additional physical hypotheses.

### 6. Reliable storage with periodic correction

The closest precedents for the mechanism in Theorem 8 are [Taylor (1968)](https://www.nokia.com/bell-labs/publications-and-media/publications/reliable-information-storage-in-memories-designed-from-unreliable-components/) and [Kuznetsov (1973)](https://www.mathnet.ru/eng/ppi913). The latter explicitly treats correcting blocks for random memory errors at positive relative capacity. [Chilappagari and Vasic](https://arxiv.org/abs/0705.0044) use expansion in a Tanner graph for repeated LDPC correction under transient faults. Their Section I also reviews the earlier model. [Varshney](https://arxiv.org/abs/0806.1215) analyzes faulty iterative decoding. His [2015 converse](https://doi.org/10.1109/ITWF.2015.7360745) considers entropy generation and removal with constraints on circuit complexity.

These precedents rule out a priority claim for periodic refresh, positive rates with faulty components or the use of expansion in reliable memory. Theorem 8 fixes the host graph family first. It permits ideal logic of arbitrary complexity inside a bounded neighborhood. The proof uses expansion to supply low-rank local randomness that conceals logical labels. Error correction takes place separately inside short blocks. The outer decoder sees the whole graph. The bounds for faulty gates or indefinite operation are not transferred to this model.

### 7. A reversible correction step

The symmetry calculation on [page 34](bridge.pdf#page=34) is an instance of a reversible data augmentation kernel with a symmetric intermediate step. See [Choi and Hobert (2016)](https://doi.org/10.1214/16-EJS1106). The classical coding input is the binary symmetric channel argument of [Elias (1955)](https://archive.computerhistory.org/resources/access/text/2022/08/102805040-05-037-acc.pdf). The uniform conditional projections are related to [Goldfeld, Cuff and Permuter](https://arxiv.org/abs/1509.03619), who study secrecy when selected transmitted coordinates can be observed and the main channel is noisy.

The ingredients play different roles. A posterior draw on a copied block allows exact detailed balance after a mask and a noisy emission. Deterministic decoding on rotated blocks controls the reverse cross entropy. The common error argument only counts the affected blocks at each step. It does not require the posterior discrepancy and the preceding noise error to be independent. In the exact three-site example they are counted as a single transition at each intermediate frame. The endpoints each contribute a separate majority error.

### 8. Physical dynamics and length of retention

[Gács](https://arxiv.org/abs/math/0003117) studies fault-tolerant cellular automata and persistent information under local randomness. [Goldfeld, Bresler and Polyanskiy](https://arxiv.org/abs/1805.03027) study the information retained by a stochastic Ising model with a specified Glauber evolution. [Tanabe (2026)](https://borowiecki.dev/pdf/2611.35518) treats continuous-time noise and bounded repair. The full-text comparison above credits his coded construction, its stationary initialization and the distinction between state reversal and physical entropy production.

In the present problem $p$ is the final flip probability at a discrete update. There is no bound on repair speed or work within a step. Exact detailed balance is asserted for the observed Markov chain. A thermodynamic implementation would have to account for the reset of ancillary degrees of freedom, local computation and control. The result gives no zero-energy storage claim.

The graphs, observation scales and constraints differ in all these comparisons. In particular Theorem 8 optimizes over stationary laws compatible with the observation condition. A specified stationary law, a growing delay at fixed radius, and fair spatial limits on every fixed neighborhood without global uniform stationarity are still separate questions.

### Evidence and reproducibility

[The check script](check_bridge.py) enumerates four noise probabilities for two three-site blocks with a common label mask. It checks stationarity and exact one-block projection laws for every input, the detailed-balance identities for posterior copies, and the forward and reverse entropy terms for hard copies and rotated groups. Integer and rational arithmetic give 32,768 transition entries and 240 parity error comparisons through ten steps. The rotation test uses independence of the groups in the reverse expectation. Its value is for a cycle of three block pairs. A separate six-symbol example tests the quotient packing, all allowed single-symbol errors and the cost of different message bundles. Entropies and plotted coordinates use floating point. The revised checks compare the posterior update to a matched reset and construct small instances of Tanabe's equation (8). They verify 750 directed flux identities and 33 conditional basin laws in exact arithmetic. Uniformization checks 117 one-site bounds and a nonreversible four-state example numerically. A further 495 rational sums test the backward Taylor estimate. These tests are finite and the asymptotic proof still needs independent review.

## Points to check in independent review

1. **Quantifiers.** The radius stays fixed as the observation width grows. For Theorem 7 the graph limit precedes the limit in the peeling cutoff. Inverting noise at a growing cutoff with an unspecified observational error would fail.
2. **Change of measure.** The KL divergence on the trajectory must include the ideal frames and the messages. Ordinary independence cannot be assumed after selecting successful runs.
3. **Coding.** Trimming must preserve all the code tree branch sizes, the common coset invariance of the future and uniformity of the message tuple on the waiting set.
4. **Converse scope.** Time symmetry of local pairs alone is insufficient for storage. A noisy copy on a path is a counterexample. Full uniform stationarity is retained in Theorems 1, 2 and 7. Theorem 8 imposes temporal independence in spatial average and allows arbitrary stationary laws. All deadlines stay fixed.
5. **Scale.** A family with $\theta=0$ can still contain arbitrarily large small expanders. The statement concerns rates per site. It does not classify the cost of a single bit or a growing sequence of deadlines at a fixed radius.

6. **Reference law.** Posterior sampling has controlled initial error under the stationary block distribution. Uniform pricing uses hard decisions on all blocks. The two preparations must be analyzed separately.
7. **Reversal.** Each group in a cycle is independent of its own reverse parent. Independence between all the distances in the reverse test would be stronger and is unnecessary.
8. **Limits.** Choose the inner code and mask slack before the graph limit. A small fixed entropy deficit per site differs from a deficit required to vanish along one sequence at a fixed radius.

## Search record

The search used web results, arXiv literature queries, journal metadata, author copies, ECCC and the companion reviews. Representative search strings are listed below. Some records were accessible only as abstracts or indexed descriptions. The review was targeted, with no exhaustive citation graph, patent search or claim of completeness.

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

The version 2 update also searched for explicit capacity claims with error correction, privacy at each update, and laws for nonuniform stationary systems. Representative additional queries were

- `"Reliable Information Storage in Memories Designed from Unreliable Components" Taylor proof redundancy DOI 1968 abstract`
- `reliable memories built faulty components capacity noisy storage periodic correction Shannon bound`
- `noisy finite graph local memory storage reliable capacity expander cellular automata refresh error correction adversarial noise`
- `hidden storage masking noisy memory capacity private locally secret sharing wiretap II noisy code graph correlation independence`
- `Gibbs sampling data augmentation reversible Markov chain Hobert Marchev "sandwich" algorithm reversible`
- `"Information Storage" stochastic dynamics Ising capacity information storage retention coding dynamical noise zero temperature Glauber memories`
- `"Thermodynamic limits of information storage under persistent noise" Tanabe repair bit flips heat theorem proof rate expander memory storage noisy thermal`
- `stationary stochastic processes storage temporal independence secret sharing masking local observers hidden capacity graph memory noisy dynamics stationary privacy codes`

The full-text update checked the main argument, Methods and Supplementary Notes 1 and 5 of [37]. Searches on reversible autocorrelation, Dirichlet forms, finite-range spin-flip semigroups, non-degeneracy and analytic vectors led to [38] and [39]. The one-site bound uses the standard exponential mixture under detailed balance. The local argument is a quantitative application of the analytic-vector method. No claim is made to originate that method.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
