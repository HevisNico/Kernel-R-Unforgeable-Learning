# Priority search log

**18 December 2026** · [Assessment](priority.md) · [Article](continuity.pdf)

This is a record of the targeted search. Each line below is one search string as submitted, grouped by the question it was meant to test. General web search and an arXiv literature index were used for discovery. The queries are English-language and the coverage is selective. Dates in the strings are search terms. The search did not impose a lower publication-date cutoff. Searches on similar mechanisms do not certify absence of an earlier result.

## How sources were checked

- Compared the paper's assumptions with the actual theorem statements and proofs in Kernel R #117, #121, #124, #125 and #126. Checked the current PDFs, source paths or both at the revisions linked in the [assessment](priority.md).
- Read the relevant parts of Golowich and Kaufman, Sections 3.2–3.4, and the induced-chain argument in Levin, Peres and Wilmer. For the contraction step checked Eq. (16), Propositions 14–16, Theorem 20 and Remark 6 of Polyanskiy and Wu, and Theorem V and Corollary VII of Madiman and Tetali. Traced the attribution in Theorem 20 back to Samorodnitsky, Theorem 1.7, Corollary 1.9 and Remark 1.11.
- Used article pages, abstracts and selected full-text passages to compare the other results, including the coupling interpretation in Lorberbom et al. For Tanabe and Hui et al. the comparison is limited to indexed abstracts and available excerpts. Neither preprint supplies a proof step here.
- Compared candidate results by input law, noise assumption, time horizon, observer power and cost measure. A lower bound for circuit depth alone was not counted as a theorem about expected total probes. A claim about fixed time was not counted as uniform control over diverging delays.

## General search

### Sampling and information loss

```text
"decision forests" sampling entropy lower bounds mutual information random bits decision tree distribution sampling expected probes separator 2026
"memory" "sampling" log Sobolev first return hypercube adaptive generators sampling lower bound expected probes distribution latent variable
"New Sampling Lower Bounds via the Separator" "decision forests" Viola local sampler lower bounds statistical distance 2023
lower bounds "decision forests" expected probes sampling lossless encoding Hamming code entropy direct sum lower bound locally samplable distributions De Watson 2026
pushforward logarithmic Sobolev inequality Hellinger distance Fisher information posterior relative entropy mutual information Lipschitz transport local sampling lower bounds expected queries random bits
Hellinger distance posterior logarithmic Sobolev entropy mutual information data processing strong Markov kernels pairwise overlap upper bound mutual information decay
"posterior" strong data processing mutual information loss relative entropy overlap channels coupling total variation Dobrushin nearby inputs Polyanskiy Wu nonlinear constraints lower bound
"logarithmic Sobolev" induced chains trace Hellinger entropy random tape decision trees sampling first return hitting argument
"Gibbs states" lower bound on circuit depth preparation mixed states mutual information McGinley sampling lifetime relationship 2026
circuit complexity sampling codewords Hamming distance separated distributions classical lower bound local sampling codes Lipschitz sampling spaces Hamming balls output distance
"sampling separated distributions" "decision forests" total probe entropy lower bounds ultrametric separated law HevisNico Kernel R Unforgeable Learning
```

### Memory lifetime and thermal preparation

```text
"memory lifetime" "circuit depth" preparation Gibbs sampler lower bounds thermally stable memory quantum classical 2026
information stored initial state stationary Markov chain lower bound cost sampling equilibrium distribution preparation long term mutual information complexity local memory
"Sampling" "shattering" Gibbs classical memory complexity circuit depth nonlocal reversible chain codes low temperature 2026
Gibbs states finite temperature quantum LDPC codes metastable phases disconnected linear confinement memory low energy passive storage thermodynamic complexity exponential lifetime 2026
Classical LDPC codes dynamical memory long lifetime shattering Gibbs spin glass order thermal clustering circuit lower bounds 2025 2026 Placke expansion
construction "quantum Tanner" linear confinement thermal stability CSS q-ary Golowich Kaufman bottleneck Markov chain low temperature Gibbs self correcting memory
quantum Tanner codes general field q 3 linear confinement small-set (co)boundary expansion errors theorem Golowich Kaufman inconsistency q-ary proof
Markov chain preparation sampling time stationary lower bound self correcting classical code "preparing" "Gibbs states" shallow circuit depth classical lower bound local sampling hidden memory
statistical mechanics long range memory autocorrelation bound sampling cost noisy finite Markov chains initial mutual information metastability sampling lower bounds stochastic Ising model information storage Goldfeld
"mutual information" mixing "Hamming distance" storage exponential Gibbs sampling circuit complexity generating local sampler initial state entropy
```

### Contraction, partial observation and reversal

```text
"strong data-processing inequalities" erasure percolation Polyanskiy Wu joint sources product contraction KL subset fan-out Shearer direct bound
SDPI contraction relative entropy KL channel composed with bounded degree generator product distribution erasure noisy circuit size shared data processing Shearer
"strong data-processing inequalities" Polyanskiy Wu "erasure" channel maximum contraction tensorization erasure binary symmetric (1-2p)^2 less noisy bound Bayesian networks 2017
Alex Samorodnitsky On the entropy of a noisy function arxiv 2015 theorem subset entropy noise operator lambda Theorem 1.7
"Entropy" "Shearer" relative entropy product distributions arbitrary subsets contraction Madiman tetali Caputo Parisi Shearer
entropy production time reversal bound divergence same starting state two independent copies stationary markov chain entropy production two-step return probability inequality activity mismatch KL forward backward
relative entropy lower bounds time reversal hidden entropy production Markov process multiple steps dual transition path relative entropy partial observation Roldan irreversibility
"local" "hidden" time reversal quantum memory Gibbs correlations finite delay sample local audits stationarity conjecture "Kernel R"
```

### Sharing, training and paired replay

```text
nested linear codes dual distance privacy reconstruction relative generalized Hamming weights secret sharing ramp Matsumoto Geil secret sharing schemes 2000 Ozarow Wyner
privacy distance dual uniform linear cosets projected secret sharing schemes relative minimum distance linear encodings binary wiretap ii cosets
"proactive secret sharing" "mobile adversary" refresh arbitrary secret adaptive erasures distributed storage one entire exposure, statistical privacy
changing secrets "proactive secret sharing" dynamic secret sharing information theoretic unconditional mobile private refresh secret at different stages secret update
identifiability training data machine unlearning "Thudi" "Plausible Deniability" forging SGD datasets examples log impossibility audit 2025
theoretical forging machine unlearning auditing data deletion indistinguishable histories weights same data counterfactual SGD 2026
counterfactual effects Markov processes same noise response structural causal model couplings unidentifiable transition equal all interventions causal mechanism design coupling Corenflos Lorberbom 2021
counterfactual partial identification potential outcomes minimum probability benefit total variation causal coupling common random numbers maximal coupling bounds
```

### Additional source checks

```text
Leonard Gross logarithmic Sobolev inequalities 1975 "2373688" JSTOR
```

## arXiv literature search

```text
"local" "hidden irreversibility" stationary observations time asymmetry hidden markov constraint entropy production partial observation
"threshold" "mobile adversary" refresh "secret" adaptive share linear code privacy secret change time
"memory" "Gibbs states" "circuit depth" preparation lower bounds self-correcting memory lifetime dissipative
"sampling lower bounds" "mutual information" stationary distribution slow mixing storage time metastability local sampler
"lower bound" "stationary distribution" "noise" information storage noisy cellular automata refresh local circuits contraction product factor finite range correlation
"strong data processing" read-k functions "erasure" relative entropy subsets product
"decision forest" "sampling" lower bounds expected depth "Hamming"
"sampling" "log-Sobolev" cube Hamming distance cost sampler decision tree sampling lower bounds
```

## Targeted follow-up strings

```text
"Thermodynamic limits of information storage under persistent noise" Tanabe classical storage entropy maintenance arXiv 2611.35518
"Multi-Step Data Forging and Sequential Auditing" Hui Dixit Saab 2612.23851 pdf machine unlearning how differs SGD
Herzberg Jarecki Krawczyk Yung 1995 proactive secret sharing how to cope with perpetual leakage Springer DOI cryptology
Roldán Parrondo 2012 entropy production Kullback divergence time discrete systems 031129 arxiv
Leonard Gross 1975 Logarithmic Sobolev Inequalities 2373688 Markov chains first return harmonic extension theorem 13.20 Levin Peres Wilmer
```
