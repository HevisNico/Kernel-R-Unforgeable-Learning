# What does a reliable memory require?

[Paper](records.pdf) · [Source](records.tex) · [Finite checks](check_records.py) · [Results](records.txt)

**Scope of the priority check, 17 December 2026.** This note distinguishes background results, consequences and candidate contributions. The searches below did not identify an equivalent pair of storage laws or a path contraction with the same width parameter and hypotheses. They cannot establish priority. Some comparisons rely on abstracts and theorem statements. The paper includes the arguments needed to check its mathematical claims independently.

## Claims worth checking first

1. **Path contraction, pp. 14–17.** Does any previous theorem give $D(\mu P\Vert u)\le e^{-c(p,R)k}D(\mu\Vert u)$ uniformly in length for every input distribution? The update preserves uniform measure. The ideal output is a radius-$R$ function of the input and fresh independent site seeds, possibly shared between nearby sites. Final flips are independent. Every group of up to $k$ outputs is jointly uniform given each input. A bound for single-site marginals, total variation from a point mass or infinitesimal perturbations need not give this inequality.
2. **Unrestricted construction, pp. 9–13.** Check the simultaneous dependence on message length $m$, width $k$ and delay $T$. With $q=(1-2p)^2$, a single time-homogeneous kernel achieves order $(m+k)q^{-T}$ in both total space and initial relative entropy. The kernel is allowed to be global. The clock is implemented by position in a chain of registers. The construction has small stationary pair divergence, while the path construction is exactly reversible.
3. **Consequences, pp. 8 and 18–21.** The conversion from a selected starting event to initial information is elementary. The matching realizations make its negative log probability quantitative. The largest mixing time at fixed tolerance is $\ln(1+n/k)/\ln(1/q)+O(1)$ without a range bound and $\Theta(1+\ln(n)/k)$ on a fixed-radius path. The second formula leaves the exponent constant open. Neither statement concerns the mixing time of every chain in the class.

## What is already in the literature?

### A reliable record implies shared information

- [Feder and Merhav, Relations between entropy and error probability](https://www.eng.tau.ac.il/~meir/articles/16%20Relations%20Between%20Entropy%20and%20Error%20Probability.pdf) discuss Fano's inequality and its converse. The first page of mathematics applies the ordinary Fano bound conditionally and then uses the chain rule. Symmetric errors give equality. This is background.
- [Lizier, Prokopenko and Zomaya, Local measures of information storage in complex distributed computation](https://lizier.me/joseph/publications/2012-Lizier-LocalInfoStorage.pdf) study the information shared by a process's past and its next value. The difference $H(X_0)-h$ in the paper is active information storage. See also [application to neural processing](https://doi.org/10.3389/fninf.2014.00001). The present eligibility and readout experiment gives it a simple lower bound with an explicit stationary equality example.
- [Ryabko, Two-faced processes](https://eprint.iacr.org/2015/1217) gives processes with uniform short blocks and lower entropy rates. The interleaved chains on p. 3 are a direct way to prescribe a recall accuracy, lag and eligibility frequency. Uniform finite windows coexisting with temporal structure is a known phenomenon.
- [Witsenhausen, On sequences of pairs of dependent random variables](https://doi.org/10.1137/0128010), [non-interactive correlation distillation](https://doi.org/10.1016/j.tcs.2007.03.007) and [O'Donnell, Analysis of Boolean Functions, Proposition 2.47](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf) provide the background to p. 6. The stationary bound follows from killing the low Fourier levels, applying the noise multiplier and iterating. It is the contrast with prepared storage that motivates the rest of the paper.

### Noise, coding and computation

- [Wyner and Ziv, binary entropy theorem](https://dblp.org/rec/journals/tit/WynerZ73.html) and [Polyanskiy and Wu, strong data processing](https://arxiv.org/abs/1508.06025) are prior art for the contraction by $q$ relative to a uniform input reference. [Ordentlich and Polyanskiy](https://people.lids.mit.edu/yp/homepage/data/isit18_spheremgl.pdf) compare additive spherical and Bernoulli noises. Our caps specify transmitted distributions under an independent final bit channel.
- [Aharonov, Ben-Or, Impagliazzo and Nisan](https://arxiv.org/abs/quant-ph/9611028) established exponential size versus depth for noisy reversible computation. [Taati](https://arxiv.org/abs/2105.00725) shows logarithmic forgetting for noisy surjective cellular automata on growing regions. A logarithmic lifetime from entropy loss is well established. The comparison here varies a second parameter $k$ and includes shared randomness with bounded range on a finite path.
- [Ozarow and Wyner, Wire-tap channel II](https://doi.org/10.1002/j.1538-7305.1984.tb00072.x) is a direct precedent for concealing a word against a bounded number of observed coordinates. Linear masks and coset encoding are standard. Here the conditional projections are prescribed for every input at every transition. Uniform preservation, repeated flips, decoding at a future time and the cost of the selected initial law all enter the optimization.
- [Nayak, Optimal lower bounds for quantum automata and random access codes](https://arxiv.org/abs/quant-ph/9904093) gives a stronger setting for the random access argument than our classical use. The single random query on p. 21 inherits the two geometric costs because the same stored state must support every possible query.

### Spatial mixing and concentration

- [Chazottes, Collet, Külske and Redig](https://arxiv.org/abs/math/0503483) derive concentration inequalities using conditional couplings. [Caputo, Menz and Tetali](https://www.numdam.org/article/AFST_2015_6_24_4_691_0.pdf) and [Caputo and Parisi](https://doi.org/10.1007/s00220-021-04237-1) develop entropy factorization under weak dependence and spatial mixing. The proof here uses ordinary tensorization on the uniform output. A coupling of the posterior on inputs controls a vector of likelihood ratios for single output flips. The entropy chain rule then controls the contraction of the entire channel.
- [Douglas and Mghirbi, November 2026 preprint](https://finite.works/papers/space-time-gibbs/space-time-gibbs-v1.2.0.pdf) relate exponential ergodicity and spatial mixing of space-time Gibbs laws in one dimension. The present argument treats the log likelihood of one noisy transition and quantifies the role of the conditional observation width. A general equivalence of mixing conditions would require a separate quantitative step to imply this result.
- The [companion inference paper](inference.pdf#page=4) provides the two-copy reset cut. The [companion capacity paper](capacity.pdf) uses local reversal symmetry to study stationary pair divergence, mutual information, prediction and coding. The stronger conditional fair-coin hypothesis used here is important. Uniform stationarity is imposed separately. Page 23 explains when local pair tables imply the conditional hypothesis.

### The observer, the arrow of time and active maintenance

- [Mlodinow and Brun](https://doi.org/10.1103/PhysRevE.89.052102), [Wolpert and Kipper](https://doi.org/10.3390/e26020170) and [Wolpert, Rovelli and Scharnhorst](https://doi.org/10.3390/e27121227) examine memory, initial conditions, apparent records and the direction of time. A post hoc match of two random observations does not establish reliability. The paper gives a quantitative frequency bound conditional on a specific noisy dynamics and a selection rule measurable before the delay.
- [Parrondo, Horowitz and Sagawa](https://doi.org/10.1038/nphys3230) review the relation between information and nonequilibrium free energy. [Tanabe, November 2026 preprint](https://arxiv.org/abs/2611.35518) studies retention density and dissipation with bounded active repair. Our initial relative entropy is a state quantity. Maintenance, a thermal implementation and a protected external message can all change the problem.
- [Dambre et al.](https://doi.org/10.1038/srep00514) study the capacity of dynamical systems to reconstruct functions of inputs. [Still et al.](https://doi.org/10.1103/PhysRevLett.109.120604) connect prediction and dissipation. [Kolchinsky and Wolpert](https://arxiv.org/abs/1806.08053) assess the causal contribution of information to viability. The task on p. 21 has an arbitrary readout and a delayed question. It measures the information available to perform that task. It gives no criterion for subjective experience, meaning or survival.

## Search trail and limitations

Searches used the public web, including arXiv, journal pages, conference proceedings, institutional copies and author manuscripts. Representative query combinations are given below so another reader can broaden the search.

| Area | Terms combined |
| --- | --- |
| Memory and temporal inference | reliable records, Boltzmann brains, initial conditions, probability of fluctuation, conditioning, epistemic arrow |
| Entropy rate | active information storage, predictability, Fano, entropy rate, interleaved Markov chains, two-faced processes |
| Reliable computation | noisy reversible computation, storage under persistent noise, no fresh ancillas, bit flips, logarithmic depth, uniform contraction |
| Bounded observations | k-wise uniform, secret sharing, wiretap II, masked code, Hamming ball, noise stability, high Fourier levels |
| Dynamics | probabilistic cellular automata, one-dimensional, strong data processing, Dobrushin, posterior, entropy factorization, coupling, mixing time, cutoff |
| Learning and tasks | random access codes, delayed memory, reservoir processing capacity, predictive information, viability |

This was a targeted search. It did not exhaust subscription databases, unpublished results, non-English terms, coding-theoretic variants of the storage problem, or all possible implications of general spatial-mixing results. A priority claim would require a closer comparison in particular with quantitative entropy contraction for two-block systems and noise-resilient coding under a stationarity constraint.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
