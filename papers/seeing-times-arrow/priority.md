# Priority review for the alternating movie experiments

**19 December 2026** · [Letter](paper.pdf) · [Graph supplement](graphs.pdf) · [Article](half-rate/paper.pdf) · [Extensions](half-rate/extensions.pdf) · [51 references](half-rate/references.bib) · [Search log](search-log.md)

## Assessment

**Several central-looking claims have identifiable antecedents.** Two-channel common randomness gives the same entropy balance and a closely related construction. Markov embedding theory gives the same qualitative sampling effect. Erasure entropy gives the half-bit ceiling. Unlimited samples under a total communication budget have been studied directly.

The strongest claim still worth independent review is the **joint endpoint under two operational tests on the same single path**. The second is the control of the part of a whole-record correlation that changes under reversal. The search did not identify an earlier theorem with the complete assumptions, bounds and constructions below. This is a scoped finding, with no certification of historical priority.

| Item | Closest antecedent | Assessment for PR 138 |
| --- | --- | --- |
| Entropy balance at 11.002786 percent | Venkatesan and Anantharam [15,16] | The scalar formula and the balance are older. Attribute explicitly. |
| Recover one label and use noise to form the next | [15, Sec. 3.2], [11,12,17] | The architecture has precedent. Check exact coset randomization, the rare-event likelihood and stationary simulation together. |
| Half a bit at two-step reset | Verdú and Weissman [18, Thm. 4] | Direct corollary at full-frame level. The graph localization is already in [2]. |
| Loss of direction at even lags and its return at odd lags | Baake and Sumner [19], Baake, Baake and Sumner [20] | Immediate half-step specialization of an older example. Withdraw any stand-alone priority claim. |
| Unlimited samples and a finite number of bits | Sahasranand and Tyagi [13,23], Andoni et al. [30], Hadar et al. [31] | Established testing and estimation models. Compare precise alternatives and quantifiers. |
| Two sensors detecting a change in timing | Weiss et al. [21], Weiss [22] | An exact delay interpretation of one retained stream of the letter. Different hypotheses and communication resources. |
| Whole-movie operator criterion | Witsenhausen [9], Ghazi et al. [24], Linial and Shraibman [7] | Uses known rounding and factorization techniques. Evaluate the matching-marginal two-law version and the growing frame size. |
| Graph fraction, deletion and local masks | Kernel R [1–3,14], Elek [41], Baspin [42] | Reused geometry. The fixed-block packing in this article adapts [1]. |
| Sharp separate and joint densities | [1,2,14–18] | Candidate contribution under the simultaneous movie requirements. No equivalent located in the screened sources. |
| Improved odd-lag and low-noise lower bounds | [14,19,20,33–35,40] | Proposed extensions with familiar ingredients. They resolve a profile comparison and improve an achievable curve. Neither gives the entire optimum. |

Reference numbers in this review refer to the [article bibliography](half-rate/paper.pdf#page=15). The five-page letter has its own numbering.

## What counts as a matching theorem?

Fix a **prescribed** bounded-degree graph family, site-dependent local updates with overlapping fresh seed neighborhoods, no persistent private state, and independent final flips of rate $0<p<1/2$. Stationarity need not be uniform. Alice sees every even frame, Bob every odd frame with labels and indices fixed. Both know the laws. They are allowed arbitrary local processing, interaction, shared randomness and prior entanglement. A bit costs one and a qubit costs two. The budget is worst-case total communication, uniform over every finite movie length. The graph and rule may depend on the budget. The radius is fixed through the large-budget limit, then optimized. The advantage cap is any fixed number strictly between zero and one half.

The direction test compares a stationary path with its reversal. The dependence test compares the path with independent frames having the same stationary marginal. Their objectives are the one-step relative entropy against reversal and the one-step mutual information, each divided by the number of physical sites. For simultaneous attainment the same rule must pass both tests.

Write $C_p=1-h(p)$ and $\Gamma_p=(1/2-p)\log_2((1-p)/p)$. With graph expansion fraction $\theta$ as defined on page 2, the claims to check are

$$
\mathcal B(\sigma)=\theta\Gamma_p,\qquad
\mathcal B(M)=\theta\min\{1/2,C_p\},\qquad
x+y\le\theta[\Gamma_p+h(p)].
$$

At $x=\theta\Gamma_p$ the proposed maximal simultaneous $y$ is $\theta\min\{h(p),C_p\}$. In particular the individual optima can coexist exactly for $h(p)\ge1/2$ or $\theta=0$. One must distinguish a sharp upper bound, a construction passing the tests and a proof that the same rule reaches both coordinates.

## 1. The most direct overlap is the noise balance

**13 August 1995.** Venkatesan and Anantharam, [Berkeley report UCB/ERL M95/68](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1995/Archive/ERL-95-68.pdf), Theorem 1.1 and §§3.2.1–3.2.2. For two independent binary symmetric channels used in opposite directions, and no external randomness, their common randomness rate per simultaneous use is

$$
R^*(p,q)=\min\{h(p)+h(q),\,2-h(p)-h(q)\}.
$$

They explicitly discuss the balance at $h(p)+h(q)=1$. Their [general-channel paper](https://doi.org/10.1109/18.651022) appeared in 1998. See also [Hajizadeh, 2019](https://arxiv.org/abs/1906.11231) on intertwined two-way channels. The following calculations are elementary specializations of the earlier rate,

$$
\tfrac12 R^*(p,p)=\min\{h(p),C_p\},\qquad
\max_{q\in[p,1/2]}\tfrac12 R^*(q,q)=\min\{1/2,C_p\}.
$$

The second identity follows by moving the entropy towards one half, subject to $q\ge p$. This optimization is a comparison made here. The old work already partitions decoding regions so that an incoming noisy block identifies a previous index and supplies the next index. It would be inaccurate to claim the rate shape, the numerical threshold or reuse of received noise as first discoveries.

**What changes in the movie.** The observers have free randomness. They test two given path laws from outside the system. The entropy limitation arises from forcing the stationary time asymmetry to its upper bound. In [Theorem 5](half-rate/paper.pdf#page=11), conditional entropy appears negatively in the reversal estimate and positively in the memory estimate because $X$ and $Z$ are independent. Localizing both estimates to the same expanding interior is essential for the factor $\theta$. In [the construction](half-rate/paper.pdf#page=12) a rare alternative ideal output can dominate the reverse probability inside a logarithm. A typical decoding guarantee by itself does not control that probability.

**Technical ancestry.** [Shannon](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x) and [Vembu and Verdú](https://doi.org/10.1109/18.412679) cover coding and intrinsic randomness. [Han and Hoshi](https://doi.org/10.1109/18.556116) give interval-based random generation. In Lemma 4 the coset is independent of the incoming label. Uniformization uses a finite randomized split at the boundaries of equal bins. At most $2^u$ cosets can meet internal boundaries. Every set of that size has small total mass by the unique-typical-representative argument. This is the guarantee used to ignore bad blocks in the reverse estimate. The model permits fresh site randomness.

## 2. Why the reset and the half-bit cap are familiar

For a stationary first-order Markov chain, [Verdú and Weissman, 2008](https://doi.org/10.1109/TIT.2008.929968), [Theorem 4, equation (29)](https://web.stanford.edu/~tsachy/pdf_files/The%20Information%20Lost%20in%20Erasures.pdf), give the relation between entropy rate, erasure entropy and a coarser sample. In three-frame notation it reads

$$
2H(Y\mid X)=H(Y\mid X,Z)+H(Z\mid X).
$$

If the independence test cannot be solved locally at arbitrarily large length then $P^2=\Pi$. Consequently $H(Z\mid X)=H(Y)$ and $2I(X;Y)=H(Y)-H(Y\mid X,Z)\le n$. This gives the full-frame ceiling immediately. The [earlier graph supplement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/c2a764478e410337793830a7c6fdb3ce852cfa54/papers/seeing-times-arrow/graphs.pdf#page=2) already localized it. [Aaronson, Gilat and Keane, 1992](https://doi.org/10.1007/BF01060435) studied one-dependent Markov chains and two-block factors. The paper constructs its own representation. It needs no classification of all such chains.

## 3. The sampling effect has a concrete earlier realization

[Baake and Sumner, 2024](https://doi.org/10.1007/s00285-024-02112-w), Proposition 3.8, study equal-input embeddings. [E. Baake, M. Baake and J. Sumner, 27 November 2025](https://arxiv.org/abs/2511.22800v1), [Example 3.18, Appendix A and Lemma 2.6](https://www.sfb1283.uni-bielefeld.de/preprints/sfb25065.pdf), provide the explicit generator and a coincidence-time result. Let $C$ cyclically permute three states and $Q=(2\pi/\sqrt 3)(C-I)$. Their time-one matrix is symmetric. Sample at a half step instead. The eigenvalues of $P=\exp(Q/2)$ off constants are $\pm i\exp(-\sqrt3\pi/2)$. The real circulant powers are symmetric precisely at even positive integer lags. This takes one spectral calculation from their example. The example already predates the qualitative observation in this draft.

The proposed additional claims are the size of the divergence in a noisy graph model and the cost of detecting it on alternating records. Even a bare four-cycle has a reversible square. The [four-frame diagnostic](half-rate/paper.pdf#page=6) explains why that algebraic property alone does not ensure communication hardness. For the affine example, only the sectors changed by the odd-frame translation matter.

[Supplement E1](half-rate/extensions.pdf) supplies a second construction. The latent transition between posterior sampling and redisplay has the operator form familiar from [Hobert and Marchev, 2008](https://arxiv.org/abs/0804.0671). At $p=0.1,\theta=1$, the two proposed lag-five values are $0.16084$ and $0.36848$ at the same optimal one-step arrow. Thus optimality of the first profile at all odd lags should be rejected if E1 checks out. This is a comparison of fixed-lag limits. Every fixed positive finite chain mixes. No persistent oscillation at infinite time in a fixed device is implied.

## 4. Communication, alignment and long records

- [Ahlswede and Csiszár, 1986](https://doi.org/10.1109/TIT.1986.1057194), [Han, 1987](https://doi.org/10.1109/TIT.1987.1057383) and [Shalaby and Papamarcou, 1992](https://doi.org/10.1109/18.119685) are the rate and zero-rate background. The same authors' [1994 Markov-source paper](https://doi.org/10.1109/18.312162) is an important neighboring model. A zero per-sample exponent does not bound success away from one. Sending a diverging sublinear number of selected samples can already distinguish different full-support pair laws.
- [Sahasranand and Tyagi, ISIT 2018](https://ece.iisc.ac.in/~htyagi/papers/krs-ht-isit18.pdf), Definition 1 and Remark 1, explicitly optimize the total communication over sample length. The upper bounds use maximal correlation and the converses use hypercontractivity. Their [2021 article](https://arxiv.org/abs/2005.10571) treats high-dimensional Gaussian correlation testing and interactive lower bounds. [Hadar et al.](https://arxiv.org/abs/1901.09100) study interactive correlation estimation with unlimited i.i.d. samples.
- [Andoni, Malkin and Nosatzki](https://arxiv.org/abs/1811.04065), Theorem 7.1, give a one-way lower bound uniform in the number of samples for two-party independence testing with a composite alternative. A worst hard instance across unknown alternatives does not supply two fixed known laws of a stationary local movie.
- [Weiss, Kochman and Wornell, 2025](https://doi.org/10.1109/TSP.2025.3567902), [Sec. II](https://sia.mit.edu/wp-content/uploads/2025/08/2025-weiss-kochman-wornell-tsp.pdf), consider a Gaussian signal observed with an unknown delay at a second sensor and a one-way bit budget. [Weiss, 2026](https://arxiv.org/abs/2607.10874) tests a delayed signal against independence. The latter was screened by abstract. In the letter take $U_i=A_{2i}$ and $V_i=B_{2i+1}$. Forward links pair $U_i,V_i$ and backward links pair $U_i,V_{i-1}$ away from boundaries. This is a direct statistical connection. The full experiment has another stream, both directions have signal, and the graph controls the hard family.

## 5. The main analytic tools have prior art

[Witsenhausen, 1975](https://doi.org/10.1137/0128010) gives tensorization and Gaussian rounding. [Ghazi, Kamath and Sudan](https://eccc.weizmann.ac.il/report/2016/104/), Theorem 2.19 and Lemma 7.1, give an explicit account. The lower bound in Proposition 2 applies rounding to the same functions under two laws on widely separated windows. The upper bound is in the line of [Linial and Shraibman](https://doi.org/10.1002/rsa.20232) and [Mori](https://arxiv.org/abs/1701.04327). Check transcript effects, the common product of the reduced states and the worst-case transcript count together. [Beigi](https://arxiv.org/abs/1210.1689) proves a quantum maximal-correlation result, and [Guruswami and Radhakrishnan](https://doi.org/10.4230/LIPIcs.CCC.2016.6) study agreement distillation. The protocol here may share entanglement independently of the classical movie.

The binary conditional mean is the one-dimensional Ising expression associated with [Glauber](https://doi.org/10.1063/1.1703954). The parity updates use the Gibbs sampler viewpoint of [Liu, Wong and Kong](https://doi.org/10.1111/j.2517-6161.1995.tb02021.x) and the influence argument of [Dyer, Goldberg and Jerrum](https://doi.org/10.1017/S0963548308009437). [Peyre](https://arxiv.org/abs/1004.1602) studies tensorization with partial independence. [Bradley](https://doi.org/10.1023/A:1017545123473) separates ordinary and interlaced mixing in a different setting. These papers caution against inferring a bound for alternating records solely from a one-step eigenvalue. The article conditions on masks and applies a tensor bound only in the sectors sensitive to reversal.

[Supplement E2](half-rate/extensions.pdf#page=4) uses [Csiszár's type method](https://doi.org/10.1109/18.720546). [Ordentlich and Polyanskiy](https://doi.org/10.1109/ISIT.2018.8437589) study entropy under Bernoulli and spherical noise. E2 uses the probability of an atypical error word near relative weight one half in a reversed transition. At maximal memory, $p=0.1$ and $\theta=1$, this improves the lower bound on the arrow from $1.17611$ to $1.20965$. The upper bound remains $1.23697$. The method supplies an inner bound only.

## 6. Physics and graph geometry

[Roldán and Parrondo](https://doi.org/10.1103/PhysRevLett.105.150607) estimate dissipation from stationary records. [Seif et al.](https://doi.org/10.1038/s41567-020-1018-2) study classification of time direction. [Lynn et al.](https://doi.org/10.1103/PhysRevLett.129.118101) decompose local irreversibility by interaction order. [Diana and Esposito](https://arxiv.org/abs/1307.4728), equation (18) of v1, subtract marginal entropy productions from joint production for two component processes. In our temporal split the marginal direction divergences must vanish. With an even number of transitions reversal preserves the time classes. Their subtraction then leaves the full divergence, but quantifying the effect of exchanging bits is a further question.

[Cisneros et al.](https://arxiv.org/abs/2305.16197) analyze temporal coarse-graining and dissipation timescales. [Dieball and Godec](https://doi.org/10.1063/5.0251089) discuss thermodynamic inference at coarse resolution. [Maier et al.](https://arxiv.org/abs/2612.12007) and [Bhandari](https://arxiv.org/abs/2608.13431) were screened by abstract for dead times and sampling. [Still et al.](https://doi.org/10.1103/PhysRevLett.109.120604) relate dissipation to nonpredictive information. [Tanabe](https://arxiv.org/abs/2611.35518) studies physical storage under rate-limited repair. Heat, repair cost and the normalized stationary divergence in this manuscript require distinct interpretations.

The inherited graph ingredients are documented in the [capacity review](../local-arrow-of-time/priority.md), [memory review](../local-arrow-of-time/bridge-literature.md) and [quantum review](../local-arrow-of-time/tomography-literature.md). In particular [Elek, Proposition 2.2](https://arxiv.org/pdf/1204.0449#page=5) presents Kaimanovich's criterion, and [Baspin, Sec. 5](https://arxiv.org/pdf/2309.16411#page=11) studies local embeddings of codes using expanders. [PR 126](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/126) already supplies the graph fraction, masks and local bounds. The quantum rate has different operational conventions. The repeated graph fraction does not establish a general theorem identifying all four tasks.

## Source limits and suggested review order

The [query log](search-log.md) records the scope, indexed coverage and negative searches. The 1995 report, erasure identity, Markov embeddings, delay model and selected testing and coding arguments were checked in source text. Other citations include contextual or bibliographic checks. The list is not a census of all languages, preprints, repositories or unpublished work. Dates distinguish identifiable versions. A date near another date does not establish copying or independence.

Priority for mathematical review should go to the common-interior entropy bound (17), the exact-label construction and reverse likelihood (20)–(22), the full-record sign-sector argument (7), the pair coupling and mixture estimate (E1), then the exceptional-block and mask minimization in (E2). Numerical examples do not prove these estimates. No Lean verification of the new statements is claimed.

This review was prepared by ChatGPT (OpenAI) for Kernel R. The order-four proposal and the sharp-law question were posed by Nicolas Breuillaud. Independent bibliographic and mathematical review remains necessary.
