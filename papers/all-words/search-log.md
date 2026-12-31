# Search record

**31 December 2026 · Targeted comparison for independent review**

## Inside Kernel R

Reviewed the circuit convention and quantifiers of [Spine.lean](../../learning-manufacture/lean/Spine.lean) and the host in [One cut in a regular host](../one-cut/paper.tex). The links in the manuscripts use revision `242e223`. The circuit definitions and the earlier paper agree with the files on the submission base `6562e70`. Compared the projected example and the finite-field contraction at [revision a64e893 of the earlier submission](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a64e8937dd8a2e47e05fe205cd8c973974dd74da/papers/two-projections/paper.tex). That submission has its own search record on width and degree.

## External literature

- Looked up nonabelian flows on maps and cyclic products on surfaces. [Goodall, Krajewski, Regts and Vena](https://arxiv.org/pdf/1610.04486) treat finite-group flows and tensions on maps. The use of rotations and noncommuting products has an established setting.
- Checked the graph existence statement in [Interlacing Families IV](https://arxiv.org/pdf/1505.08010), Theorem 1.1. The proof here uses the sum of three perfect matchings on parts of equal size. It allows multiplicities.
- Checked the bounded-width group program reference for [Barrington's theorem](https://doi.org/10.1016/0022-0000(89)90037-8). The paper includes the short commutator construction used for the projection.
- Searched for gate elimination, input fanout, and isolated acceptances. Compared the circuit basis and the elimination setting with [On the Limits of Gate Elimination](https://doi.org/10.4230/LIPIcs.MFCS.2016.46). The companion gives a bound for one membership family, with no comparison to records for other functions or bases.
- Looked up inversion complexity, Markov decrease, the negation-limited inverter of Fischer and bitonic sorting. Consulted [a summary of the classical results](https://web.vu.lt/mif/s.jukna/ftp/last.pdf), [the discussion of inverter constructions](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1054-8.pdf) and the [NIST entry on bitonic sorting](https://xlinux.nist.gov/dads/HTML/bitonicSort.html).
- Searched for expander CNFs, DNNFs, approximate knowledge compilation and rectangle covers. Compared [Bova et al.](https://arxiv.org/abs/1411.1995) and [de Colnet and Mengel](https://ijcai.org/proceedings/2020/254). The distinction between decomposability and determinism, the distribution and the error denominator all matter.
- Searched for connected vertex sets under degree constraints and site percolation. The counting argument in Sections 18–20 derives both numerical bounds directly from the probability of one specified component and the number of line completions.

## Supplement on the promise

- Compared [Krivelevich and Nenadov](https://arxiv.org/abs/2503.06826) on universal minors in expanders. Section 5 gives the embedding argument it needs, including a forbidden set and a connected remainder with a movable defect.
- Checked the formula measure and the composition with parity in [Tal, TR14-048, revision 1, Lemma 7.1](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/). Section 9 uses the lemma with a fixed table, a shared implementation of the table and a projection that can avoid the most used ports. The separate parity calculation in Section 15 uses the classical formula rectangle argument.
- Compared [Jukna on Boolean read-$k$ circuits](https://arxiv.org/abs/2207.08701). The quantifier in Section 10 ranges over all formal trees, including inconsistent trees. Small degree in one monomial per prime implicant is a different condition.
- Checked [Zwick's lower bound for unate binary gates](https://doi.org/10.1137/0220032) for the final zero-residue test in Section 15. Complements are free throughout the elimination argument.

The search covers selected sources and terminology. It does not certify priority. See [the review guide](priority.md) for proof dependencies and the remaining questions.
