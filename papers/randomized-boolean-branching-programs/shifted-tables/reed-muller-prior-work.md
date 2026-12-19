# Low-weight Reed–Muller words over every finite field

**Prior work and priority review · 18 December 2026 · Kernel R**

[Preprint](reed-muller.pdf) · [Source](reed-muller.tex) · [Search log](reed-muller-searches.csv) · [Checks](check_reed_muller.py) · [Output](reed-muller-results.txt)

## Assessment

The search found several earlier results with substantial overlap. None of the sources checked gave the following combination of guarantees. This is a reason to circulate the proof for review. It does not establish historical priority.

For every fixed real $C\ge1$, every prime power $q$ and $h=n-d$, consider **each** $\mathbb F_q$-valued word of order at most $(q-1)d$ and weight at most $Cq^h$. Seek a sum of at most $\lfloor C\rfloor$ words in the same code. Each summand is supported on a flat of dimension $u$ between $h$ and $h+B(C)$ and has degree at most $(q-1)(u-h)$ there. The bound on the excess dimension must work for all $q,n,d$. The sum must agree even at zeros created by cancellation.

The most relevant possible precedents would be a structure theorem at an arbitrary fixed multiple of minimum distance, a theorem on decomposing a code shortened to a union of flats, or an equivalent bound stated in the language of affine geometry. The table separates the structural statement from its two consequences.

| Claim in the preprint | What is already available | Additional conclusion to check |
| --- | --- | --- |
| [Theorem 1](reed-muller.pdf#page=2) | The binary statement, a large-field support cover and an exact description for some indicators already appear in this repository. | Exact local words with bounded excess for arbitrary extension-field values. The proof covers two further ranges of degree remainders. |
| [Theorem 5](reed-muller.pdf#page=14) | The minimum and second weights are classical. The earlier binary note treats integer $C$. | For $t=\lfloor C\rfloor$ and large $h$, the sharp rank bound $t(h+1)$ holds below $t+1/2$ for $q=2$ and below $t+1-2/q$ otherwise. Near maximum rank the sum of at most $t$ minimum words is unique up to order. |
| [Theorem 6](reed-muller.pdf#page=16) | There is extensive work on learning mixtures, finding codewords and decoding from noisy observations. | Deterministic reconstruction of an exact sum from the full list of nonzero values, in polynomial time for fixed parameters. This includes cancellations. |

For a general order $D=(q-1)d+a$ with $0\le a\le q-2$, replace $q^h$ by the minimum weight $\mu=(q-a)q^{h-1}$. Theorem 1 covers $a\le q/(2048\lceil C\rceil^5)$ or $q-a\le K$ with $B=B(C,K)$. Fixed fields and bounded remainders therefore have a bound with the corresponding dependence. The case of every $a$ with one bound depending only on $C$ remains open here.

## Earlier Kernel R work

Both comparisons use [PR 109 at a1b6931](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/a1b6931701e6f76419f802d55085e414fb2c625b/papers/randomized-boolean-branching-programs/shifted-tables), before this manuscript.

- [Binary polynomials of small weight](weight.pdf#page=2), pp. 2–9, already has exact binary splitting, additive structure and the rank bound at integral ratios. In characteristic two over the two-element field, values are determined by support.
- [Rare zeros over every finite field](fibers.pdf#page=2), pp. 2–9, supplies the large-field projection argument including extra degree, the criterion for indicators, the example on three lines and weighted dependencies for small fields. A support cover in this result does not specify the values of an arbitrary word on its flats.
- Pages 5–7 of the new paper deal with the distinction between an additive subgroup and an affine space over the whole field. Pages 11–13 use a mixed polynomial basis to recover the degree of every retained term. The final distance argument is essential because deleting terms gives agreement only away from some intersections.

## Closest mathematical comparisons

### Weight classifications and generators

- Delsarte, Goethals and MacWilliams classified the minimum words. See [Leducq, Theorem 1](https://arxiv.org/pdf/1001.2554). The [second-weight formula stated in Leducq, Theorem 1.2](https://arxiv.org/pdf/1203.5244#page=2) gives $2(1-1/q)q^h$ for $q\ge3$ at zero remainder in its range. Page 14 explains the extra variable used at $d=1$. These inputs supply the gap. A gap alone does not force several nearly disjoint minimum words when $t>1$.
- [Kasami, Tokura and Azumi (1976)](https://doi.org/10.1016/S0019-9958%2876%2990355-7) give much finer classification in the binary range below $2.5$ times the minimum. [Huang, Ofek and Reichstein](https://arxiv.org/abs/2611.39314) relate binary Reed–Muller words to quadratic forms and flat indicators to scaled Pfister forms. Our local terms on enlarged spaces need not be single minimum words.
- [Kaufman and Ron (2005)](https://doi.org/10.1109/TIT.2005.856964) study low-weight words that span a generalized Reed–Muller code. A family generating a code may require many terms to represent an individual word. Theorem 1 controls the number and geometry of the summands for every input in the weight range.
- [Ballet and Rolland](https://arxiv.org/abs/1203.4592) obtain product structure in an affine regime where field size is large compared with degree. The order $(q-1)d$ in this preprint can grow without bound at a fixed field size.
- [Beierle, Biryukov and Udovenko](https://eprint.iacr.org/2018/1194) study the smallest binary degree-$d$ zero-sum sets of full rank. This is a close extremal question. See [the earlier binary note, p. 9](weight.pdf#page=9) for the parameter translation. Here rank is the dimension of the span of the **augmented** points $(1,x)$.

### Incidence codes and prescribed covers

[Adriaensen and Denaux, Theorem 1.6](https://arxiv.org/pdf/2309.00490#page=4), prove a short incidence-vector decomposition for projective geometric codes over the prime field with an explicit range for nonprime field orders. Their points of evaluation can themselves be projective subspaces. On its domain that result gives tighter control over individual pieces. A word with arbitrary $\mathbb F_q$ values and bounded reduced degree on affine space is not assumed to be in this incidence code.

[Adriaensen, Szőnyi and Weiner, Theorem 1.2](https://arxiv.org/pdf/2612.18222#page=3), posted 11 December 2026, is especially close. In the prime projective plane they start with **prescribed** covering lines. Their decomposition includes the line words and odd words on concurrent subfamilies. The introduction credits the earlier three-line phenomenon to Bagchi and independently to De Boeck and Vandendriessche. We make no novelty claim for that example. Their normal form for a given cover differs from uniqueness among short sums of minimum words at high rank. Our proof may enlarge several intersecting flats to their affine span. It starts with a weight hypothesis in arbitrary dimension.

### Recent spectra and recovery problems

- [Lou, Li and Wang](https://arxiv.org/abs/2612.06746), posted 4 December 2026, give explicit planarity thresholds for order $(m-2)(q-1)+3$. For example, their threshold for $q\ge11$ is $2q^2-10q-1$. Below it the support lies in a plane. This is a stronger localization in a particular family, with $h=2$ and $a=3$. The present result allows bounded excess and treats arbitrary $h$.
- [Shi, Xing and Solé](https://arxiv.org/abs/2609.13653) compute spectra for particular field sizes and orders. [San-José](https://arxiv.org/abs/2612.15073) studies the projective weight hierarchy, which minimizes joint support for subcodes of a given dimension. Neither objective by itself gives an exact decomposition of each affine word.
- [Chen, De and Vijayaraghavan](https://arxiv.org/abs/2010.02841) recover two binary subspaces from samples drawn from a mixture of uniform distributions. Our input has every nonzero position and its field value. A component may be nonconstant on its flat. Zeros at intersections can conceal membership. The running time on pp. 16–17 is measured in the size of that explicit input, with fixed $C,K$. This yields no efficient evaluation-oracle algorithm for finding a sparse support.

## Zenodo

The [broad query](https://zenodo.org/search?q=%22Reed-Muller%22&l=list&p=1&s=10&sort=mostrecent) displayed 116 records. The first pass covered the ten most recent entries. A [repeat with 20 entries per page](https://zenodo.org/search?q=%22Reed-Muller%22&l=list&p=1&s=20&sort=mostrecent) displayed 115. All six pages of displayed titles were screened on that pass. Some titles were abbreviated. A [query narrowed by weight and affine-subspace terms](https://zenodo.org/search?q=%22Reed-Muller%22%20AND%20%28%22small%20weight%22%20OR%20%22low%20weight%22%20OR%20%22minimum%20weight%22%20OR%20%22weight%20spectrum%22%20OR%20%22affine%20subspace%22%20OR%20%22affine%20subspaces%22%29&l=list&p=1&s=10&sort=mostrecent) displayed ten records on the first pass and nine on repeat. All nine also appeared in the broader title screen. Record 25037017 appeared in the first targeted search and was absent from the repeat. Its status cannot be inferred from that change. The following comparisons use the public record descriptions. They report the authors' claims, without independent verification of the manuscripts or a judgment on priority between those authors.

| Record | Reported scope | Relevance |
| --- | --- | --- |
| [Zixuan He, 25037017](https://zenodo.org/records/25037017) | First nonplanar weight $2q(q-4)$ and support structure for $q\ge11$, $m\ge3$ in the cubic family above. | A sharp threshold question in that family. The reference to a plane fixes the target dimension. |
| [Nathan Orlando Gowda, 24900012](https://zenodo.org/records/24900012) | Fourth weight and low-weight structure in the same family. The record discusses planarity and three linear factors up to weight $q^2-2q-2$ for $q\ge7$. | This overlaps the preceding arXiv literature. We claim none of these fixed-family classifications. |
| [Nathan Orlando Gowda, 24926409](https://zenodo.org/records/24926409) | Spectrum for the ternary order $2m-5$ and partial results for $2m-6$. | Fixed field and specific orders. The set of attained weights does not determine the geometry of every word. |

## Public AI announcements and research repositories

The review combined official pages, repository indexes and targeted searches. No matching announcement was identified in the material screened.

- **OpenAI.** Checked [Ten advances in mathematics and theoretical computer science](https://openai.com/index/ten-advances-in-mathematics/) and searched the [public mathematics catalogue at d8a83e9](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md). The catalogue snapshot listed 752 manuscripts in 380 families. The screening covered the titles, descriptions and abstracts in that index. Individual manuscripts were outside this catalogue check.
- **Google DeepMind.** Checked the [Gemini Deep Think research announcement](https://deepmind.google/blog/accelerating-mathematical-and-scientific-discovery-with-gemini-deep-think/) and file names in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/cf95275ab9c511809aadb90ee53855a2c9054188) and [superhuman](https://github.com/google-deepmind/superhuman/tree/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9).
- **Other sources.** Checked [Anthropic Research](https://www.anthropic.com/research), [Axiom publications](https://axiommath.ai/research/publications/) and the README and file list of [Lance Fortnow's AI-Papers](https://github.com/fortnow/AI-Papers/tree/d7a0e31ea7847a36bd255226119a2f0e0015c2b3). The [Agentic Information Theory entry](https://www.gokhanmergen.com/agentic-information-theory/problems/reed-muller-weight-distribution.html) concerns the weight distribution of higher-order codes. Counting words at a given rate is distinct from constructing a representation of each word.
- **Domain searches.** The log includes Microsoft Research, Meta AI, DeepSeek, Qwen, ByteDance Seed, xAI, Harmonic and Math Inc. Search coverage varies across domains. A search returning zero entries offers little evidence about unindexed pages or work in progress.

## Proof inputs and audit trail

The main additive inputs are [Zhao, Theorem 7.13.6](https://yufeizhao.com/gtacbook/7.pdf) and [Gowers, Green, Manners and Tao, Theorem 1.1](https://arxiv.org/pdf/2404.02244). In characteristic two one may use the torsion parameter $4$, since minimality of that parameter is unnecessary. The dependence on the characteristic enters only in the bounded-field argument.

The [CSV](reed-muller-searches.csv) records 79 web queries, three arXiv full-text queries and two direct Zenodo queries, each of the latter run twice. The web and arXiv counts give the number of entries returned in the search sample. The URL columns retain up to three discovery links, which can include mirrors and unrelated results. Zenodo rows give the number displayed on the pages screened in each pass and the starting URL. Dates shown on the initial targeted results were 10 December 2026 for He, 6 December for record 24900012 and 7 December for record 24926409. Those dates need not identify the first public version. The direct repository checks are pinned above. The log does not count every subsequent lookup of a paper or reference.

The search included abstracts, theorem statements, bibliographic records and public announcements. Coverage of references and languages is incomplete. In particular, a result phrased solely in terms of finite geometries, shortened codes or group algebras could have been missed. The finite computations test specific lemmas and examples. Independent scrutiny of the general argument is still needed.
