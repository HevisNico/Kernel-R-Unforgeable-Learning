# The communication cost of seeing time's arrow

**Kernel R · 19 December 2026** · Draft 2 for independent review

[Letter, 5 pages](paper.pdf) · [Graph supplement, 3 pages](graphs.pdf) · [Letter source](paper.tex) · [Supplement source](graphs.tex) · [Checks](check.py) · [Expected output](checks.txt)

Alice sees the even frames of a movie and Bob sees the odd ones. Both know the dynamics. How many bits must they exchange to tell whether the movie runs backwards?

On bounded-degree expanders the letter constructs noisy local dynamics for which a joint observer can decide from two adjacent frames with exponentially small error. For any fixed advantage over guessing, the two laboratories need communication linear in the frame size, however long the movie. The constructed chain loses its dependence after two steps.

[Theorem 2](paper.pdf#page=2) relates this question to distributed independence testing. [Page 5](paper.pdf#page=5) explains why zero-rate error exponents leave the total-budget question open.

## Sharp limits and literature review

- [Time's arrow at half the frame rate, 16 pages](half-rate/paper.pdf) gives the proposed sharp separate limits on page 2 and the joint endpoint on pages 11–12. [Pages 13–14](half-rate/paper.pdf#page=13) explain earlier work.
- [Longer lags and the low-noise trade-off, 5 pages](half-rate/extensions.pdf) gives a counterexample to optimality of the first sampling profile at sufficiently large odd lags. It also improves the low-noise achievable curve. The exact odd-lag supremum and full low-noise boundary remain open.
- [Priority assessment](priority.md) · [Search log](search-log.md) · [BibTeX](half-rate/references.bib) · [Article sources and reproduction instructions](half-rate/README.md)

The entropy balance at $h(p)=1/2$ occurs in [Venkatesan and Anantharam, 1995](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1995/Archive/ERL-95-68.pdf). The even/odd sampling effect follows from [Baake, Baake and Sumner, 2025](https://arxiv.org/abs/2511.22800v1). The question for review is what these coefficients mean under the two testing constraints on one graph-local movie. All new proofs await independent checking.

## Reproduce the letter and graph supplement

- `paper.tex` contains the letter. `graphs.tex` contains the supplement. They share `layout.tex` and use pdfLaTeX. The figures are drawn in TikZ.
- `check.py` requires Python 3.10 or later with assertions enabled and uses the standard library. The recorded output is in `checks.txt`.

From this directory, with a full TeX Live installation and Python, run

```sh
sh build.sh
python3 -W error check.py > actual.txt
diff -u checks.txt actual.txt
```

The build produces `paper.pdf` and `graphs.pdf`. The paper has no external data dependencies.

## Two observation models

The supplement analyzes independent stationary transitions, with one frame of every pair per lab. The letter studies a single stationary path. All costs are total worst-case communication. A classical bit costs one unit and a transmitted qubit costs two by teleportation. The results concern classical data and allow prior entanglement.

The three-word cycle from [the local-observation paper](../local-arrow-of-time/arrow.pdf#page=10) fails for a long movie. One lab can recognize its direction from lag-two data. The replacement uses two words per frame. The finite existence example on page 4 uses 8,192 bits per frame. In the new chain adjacent frames share a link. The two-step kernel resets exactly. Independent links remain central to the proof, and a claim about arbitrary chains with long temporal dependence would require another argument.

Theorem 2 converts distributed tests between an arbitrary positive symmetric pair law and its product of marginals into time-reversal tests on one of these chains. For a fixed total bit budget, the comparison concerns **advantage**. It does not say that optimal communication costs agree within a factor two. With unlimited movie length the achievable advantage lies between the unlimited-sample independence advantage and twice that quantity.

The graph supplement gives two sharp density formulas for independent pairs. Its movie lower and upper bounds leave gaps that the companion article addresses. The stricter upper bound for memory uses the independent-frames alternative. For the direction test, a lab alone forces only reversibility of the two-step kernel.

## From testing to channel simulation

In [*What does the graph decide?*](../hidden-channel-replacement/README.md), the two laboratories constrain which devices are admissible. A sender then uses a device once. Under the movie test against independent frames, the hidden one-step information from the [half-rate article](half-rate/paper.pdf#page=2) also gives the first-order communication rate for the allowed input laws.

The [single-reversal problem](../hidden-channel-replacement/paper.pdf#page=18) gives one observer the entire recording. The observer has to locate one transition generated by the reversed dynamics. See the [Lean proof guide](../hidden-channel-replacement/README.md#lean-4-proofs) for the finite bounds and the conditional search law.

## Provenance and related work

Sources [2–4] in the letter are [Kernel R manuscripts at the merge of PR 126](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/24df0515d1877121cdfb3a7c96529cc9ca7d2231/papers/local-arrow-of-time). The original cyclic example, the joint Hamming-ball test, the graph expansion fraction, graph masks and the contraction of the noise operator all have earlier versions in this series. The supplement uses Proposition 3 and Lemma 4 of [the graph paper](https://doi.org/10.5281/zenodo.25321004) and adapts Corollary 8 of [the tomography paper](../local-arrow-of-time/tomography.pdf#page=43). The manuscript identifies these dependencies.

- [Ahlswede and Csiszár, 1986](https://doi.org/10.1109/TIT.1986.1057194) treat rate-constrained testing, including independence. [Han, 1987](https://doi.org/10.1109/TIT.1987.1057383) and [Shalaby and Papamarcou, 1992](https://doi.org/10.1109/18.119685) are the immediate references for the zero-rate exponent at fixed alphabet. [Shalaby and Papamarcou, 1994](https://doi.org/10.1109/18.312162) study detection of Markov sources. Page 5 distinguishes a zero per-sample error exponent from vanishing advantage.
- [Guruswami and Radhakrishnan, 2016](https://doi.org/10.4230/LIPIcs.CCC.2016.6) study agreement distillation. Their hypercontractive lower bounds are relevant background, with a different objective.
- [Beigi, 2013](https://doi.org/10.1063/1.4818985) gives tensorization and data processing for quantum maximal correlation. The letter uses classical maximal correlation, then analyzes the transcript with a shared state. Appending maximally entangled resources to the source before applying a maximal-correlation bound would lose the small-correlation guarantee.
- The letter also cites classical maximal correlation, factorization, distributed testing and estimation with extra samples, one-dependent Markov chains and inference of time direction. The [priority assessment](priority.md) gives a delay interpretation of the retained streams and separates the prior results from the proposed contributions.

## What the code verifies

1. Rational comparisons bound the failure probability for a random matrix, joint error and distributed success. These are existence bounds. The particular finite example does not require bounded graph range.
2. On the earlier six-bit chain, the script enumerates all transitions, checks the Walsh coefficients and residual laws, and shows that forward and reversed two-step kernels differ.
3. On the four-bit replacement chain the script verifies the two-step reset exactly, compares both residual distributions and checks the path divergence per step.
4. For a positive two-symbol link with marginal (0.6, 0.4), the script enumerates paths from one to seven transitions. It checks both parity marginals, the distribution of retained coordinates under each hypothesis, and the path divergence identity. It optimizes the one-bit classical protocol for lengths one to three by enumerating Alice's binary messages and using Bob's best decision. The code uses integer or rational arithmetic except for logarithms and decimal displays.

The finite checks cannot prove the arbitrary-length reduction, the entanglement-assisted bound or the asymptotic graph theorem. In reviewing the argument, check that start indices never differ by two, that the comparison protocol in Lemma 3 uses the same product of reduced states for every branch, and that the graph radius is fixed through the large-budget limit. The entropy and relative entropy in these statements use base-two logarithms.

Nicolas Breuillaud coordinates Kernel R. ChatGPT (OpenAI) developed the two-laboratory argument and drafted the letter, supplement and checks. Independent verification is pending.
