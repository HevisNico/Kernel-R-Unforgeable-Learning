# Reset experiments, third moments and coloring

[Paper](reset.pdf) · [Search log](searches.csv) · [Finite checks](check_reset.py)

The comparisons below are scoped to this observation model. The searches on 16 December 2026 do not establish priority.

## Separate draws

Sampling independent uniform symbols with one linear relation is a standard way to obtain independence of all proper subsets. The experiment here imposes the relation on colors at one hidden vertex. It lifts the symbols to full colorings by symmetry, so deleting any one complete draw gives the product law.

The row-index comparison on p. 10 conditions on the equality pattern of three indices and averages over distinct rows. For the general context see [Diaconis and Freedman on finite exchangeability](https://statistics.stanford.edu/technical-reports/finite-exchangeable-probability). Our symmetry is relabeling **row indices**. It does not impose an ordering symmetry on the slots. The three pattern weights here follow from the pairwise uniform marginals.

## Identifying the phase matrix

[Anandkumar et al.](https://jmlr.org/papers/v15/anandkumar14b.html) study moment tensors for latent variable models. [Oeding, Robeva and Sturmfels](https://arxiv.org/abs/1504.08049) study symmetric tensors decomposed into frames. [Bandeira et al.](https://arxiv.org/abs/1712.10163) study recovery from invariants under group actions. These provide context for the use of low-order moments and for the distinction between exact identification and estimation from samples.

In Theorem 4 the columns are those of one real positive semidefinite matrix $G$ with diagonal one. The observed tensor is the sum of their cubes, scaled by the number of vertices. Linear dependence and repetitions are allowed. The flattening recovers the range because squaring a ternary character conjugates it. After compression to that range, the logarithm of the relative positive definite matrix annihilates the whitened tensor under the infinitesimal action. Contraction against the whitened random phases gives the trace comparison. This identifies the specific matrix among the positive semidefinite solutions of minimum trace. It says nothing about the uniqueness of arbitrary decompositions of a symmetric tensor.

## Graphs and observations

[Martín](https://arxiv.org/abs/1104.0510) studies implicit relations under precoloring constraints. [Greenwell and Lovász](https://doi.org/10.1007/BF01886093) study product coloring. The short argument on p. 7 for the direct product of two triangles is included for completeness. The chain of triangles allows all the common colorings to come from one factor and exactly six rare colorings from the other. The estimates on pp. 8–9 use the independent coordinates of the uniform anchor to cancel mixed terms. The final testing argument uses standard divergence and concentration inequalities.

[One missing pair in a 3-coloring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c948549e2680be083b1ab8313d51fb3aa03485c/papers/one-missing-pair/pair.pdf) and [When local counts determine a population](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf) study observations within a population. Here the reader observes one position per draw under a specified joint law across draws. The model assumes an actual population. The sample lower bounds would cease to apply if the reader received the labeled graph.

## Four-position integer tables

[When local counts determine a population, Theorem 1](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf#page=1) guarantees a unique population through mass seven at order four under consistency, integrality, nonnegativity and positivity of the degree-two matrix. It also recovers the support size from rank. [Laurent](https://ir.cwi.nl/pub/11668/11668D.pdf) discusses the flat extension principle. The cube at mass eight has eight distinct rows but the matrix has rank seven.

The appendix extends existence and uniqueness through mass nine. For integer tables the elementary square in Appendix A also gives entrywise nonnegativity for mass below 24. This last number is an exact threshold only for that positivity implication.

After reduction, the columns at mass eight have the local balance of a binary orthogonal array of strength two. See [Sloane's directory of orthogonal arrays](https://neilsloane.com/oadir/index.html) for the standard design objects. Here we start only from separate tables. At mass nine the reduction subtracts one common pattern without assuming there is already any realization. A three-index eigenvalue test proves the remaining moment matrix positive. The resulting signed Gram relations force agreement with one cube even on sets of columns outside the chosen coordinates.

## How many positions in one draw?

[Uniform marginals of proper 3-colorings, pp. 1–2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf) already gives indistinguishability under adaptive reads of one coloring. [The rank of the pairwise closure, Theorem 1](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf) supplies the large rank gap with equal local frequencies. Lemma 9 extends the fixed-transcript observation to independent words followed by conditioning. It is an application of this existing argument.

The new issue in Theorem 10 is the converse with **hidden** addresses and just one visible color per draw. Equation (4) makes each earlier word contribute one factor of the phase matrix. The resulting operator can be inverted on the range even when the matrix is singular. The last word has to supply up to $k-1$ hidden colors. Sharing a single vertex for all terms would lose this property.

For background, [Rubinfeld and Xie](https://people.csail.mit.edu/ningxie/papers/RX09.pdf) use low-weight Fourier coefficients to characterize limited independence. [Song, Fukumizu and Gretton](https://www.gatsby.ucl.ac.uk/~gretton/papers/SonFukGre13.pdf) discuss conditional distributions and kernel operators. Fourier inversion and restriction to the range are standard tools. The sharp sample count in Corollary 11 concerns the specific experiment (4) on two uniform subspace laws.

## Predicting one probability across three resets

[Follow-up paper](stitch.pdf) · [Predictor and finite checks](check_stitch.py)

The original [Theorem 10](reset.pdf#page=18) recovers marginals from a collection of exact readouts. Its three-draw formula is Lemma 2 of the follow-up. Here the available data are the input rows and their pair frequencies. The output is one readout probability for the closure. The device that supplies samples in the first paper is absent.

### Earlier constructions in Kernel R

- [Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf#page=3) supplies the shares, arrays, parsimonious gates, selector, counted switch and private rank calculation. We take three positive terminal terms in place of its even signed list. Pages 6–10 of the follow-up track how each observed pair depends on the full terminal word. This is what makes the third moments in the readout scale by a single factor.
- [The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf#page=9) gives the finite digit and coset construction. Here we retain a basis and match the conditional triple frequencies over polynomially many equally weighted classes. The unconditional pair frequencies are then exact.
- [One missing pair in a 3-coloring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c948549e2680be083b1ab8313d51fb3aa03485c/papers/one-missing-pair/pair.pdf#page=2) and [When local counts determine a population](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf#page=17) concern a target pair omitted from the supplied data. There $1/8$ is a disagreement gap and $1/16$ the corresponding additive error. Here **all** pairs are supplied, the observable uses three draws, and the limiting separation in that probability is $1/4$. The new role of the balanced guards is to give nearly equal colors at many addresses while retaining independent coordinate directions. The vertex cover argument controls the time needed when the midpoint estimate falls short.

### Counting and running time

[Approximating observables is as hard as counting](https://arxiv.org/abs/2206.11606) studies reductions for spin-system observables. The follow-up uses an explicit identity between the counting parameter and one readout on a graph whose uniform pair laws are already given. Its exact counting consequence uses the graph homomorphism classification of [Dyer and Greenhill](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) and their [corrigendum](https://doi.org/10.1002/rsa.20036). Proper 3-colorings are homomorphisms to the loopless triangle.

The decision reduction uses [NP-completeness of 3-colorability](https://homes.cs.washington.edu/~anuprao/pubs/CSE431sp2021/lecture7.pdf#page=3). The converse on page 16 gives the isolation and Cartesian-power argument explicitly in the setting of [Stockmeyer's approximate counting](https://doi.org/10.1137/0214060). The additional time lower bounds use ETH and the [sparsification lemma of Impagliazzo, Paturi and Zane](https://doi.org/10.1006/jcss.2001.1774). The reduction on page 15 includes the time to write the table when its size is subexponential in the source size. None of these comparisons establishes priority.


## Encoding a verifier in the changing columns

[What can one column change?](columns.pdf) · [Predictor and finite checks](check_columns.py) · 17 December 2026

[The cost of stitching three resets](stitch.pdf) already proves the fixed-error equivalence with P = NP. It also supplies the midpoint certificate and the small cover used on page 3 of the new paper. The construction in that proof depends on the source graph. The present reduction gives a fixed template for a verifier before receiving its public input. The public bits select one version of each variable column. The rows that change can be disjoint across bits.

[Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf) supplies the array coupling and counted switch. Here each equation has bounded size and each visible terminal enters through a separate link. [The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf) supplies the coset argument. In the new paper the same classes and retained cosets work for all public inputs. The affine permutations on page 12 give a standard pairwise uniform permutation family. Orthogonality of binary characters and a translation calculation over the ternary field ensure that using few labels keeps the required rank.

The sum-of-squares example in [When local counts determine a population](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf#page=6) concerns local tables that pass consistency tests and fail to represent any global law on the specified graph. Here every input is an explicit table of genuine words. The degree lower bound applies to predictors on the full table as the choices change. It concerns a different polynomial from a derivation of an identity within a single graph.

### Counting and postselection

The PP reduction uses the [majority definition of PP](https://iccl.inf.tu-dresden.de/w/images/2/21/CT2024-Lecture-21-overlay.pdf#page=42). The offset in the comparator is set after computing the common scale. This preserves a strict threshold even for an integral cutoff. The existence reduction and the fixed-total majority reduction have different weights. The second does not give hardness of a constant additive gap with known total.

[Mahadev and de Wolf](https://homepages.cwi.nl/~rdewolf/publ/qc/rational-postsel-qic.pdf) relate rational approximation to quantum queries with postselection. [Cade](https://arxiv.org/abs/1804.10010) treats the classical query model and nonnegative rational functions of literals for Boolean outputs. Our predictor is classical and real-valued. Pages 4 and 20 bound the number of literals forced by a closure word using the row coupling, orthogonality and the common cover. The truncation and direct sampling algorithm use that bound. The response probability may be exponentially small.

### Partitions and adaptive reads

[Forster](https://doi.org/10.1016/S0022-0000(02)00019-3) supplies the sign-rank bound. [Hoory, Linial and Wigderson, Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65) give a constant-degree expander family. [Sauerhoff](https://doi.org/10.1016/S0304-3975(02)00568-6) and [de Colnet and Mengel](https://doi.org/10.24963/ijcai.2020/254) give background on approximation by rectangles with different partitions and knowledge compilation. The crossing rank and rectangle arguments on pages 18–19 are included explicitly. The transfer to the table uses the fact that each varying bit owns one column, and for the most restrictive construction also its own rows.

The repository's [time–space paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/420e01ac5220502cb8fb76c6e6785bf40a5bb990/papers/randomized-boolean-branching-programs/README.md) studies unrestricted rereading with a different hard function. [The adaptive middle-bit work](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9a7acd3adafd843c8663c640bb42ccd5bcc4db52/papers/middle-bit-fbdd/README.md) concerns multiplication. The read-once lower bound here concerns a quadratic predicate encoded in the probability. It permits a different balanced partition at each node, and it stops applying when underlying bits can be read again. None of these comparisons establishes priority.

## A double mark and a known final equation

[One collision across resets](vote.pdf) · [Checks](check_vote.py) · 17 December 2026

### What is being decided

[The cost of stitching three resets](stitch.pdf) concerns correlated draws of colorings. [What can one column change?](columns.pdf) supplies the entire ternary table to a predictor. The new wager lets a uniform algorithm inspect an arbitrary Boolean circuit. A reset is a public cyclic choice of origin. The same label appearing twice in these coordinates authorizes a deletion.

The argument belongs to the family of SAT pruning and self-reduction arguments. Compare [P-selective sets and reducing search to decision](https://www.sciencedirect.com/science/article/pii/S0022000096900616) and [Sivakumar on membership comparability](https://doi.org/10.1006/jcss.1999.1653). A membership comparator excludes a joint vector of answers for several instances. In the present problem only a unique viable label imposes a restriction. The decoder maintains polynomially many residue classes of one common verifier. A label can have many witnesses. The common hard sequence on page 3 need not be computable.

### Where the previous replay enters

[What a table of failed runs can tell us, pp. 4–8](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/621d290730676c863a89f272bf5ef4d24777584b/papers/randomized-boolean-branching-programs/shifted-tables/records.pdf#page=4) provides the controls, the masked gate calculation and the small spaces of masks. [The first failed equation in a replay, p. 2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/621d290730676c863a89f272bf5ef4d24777584b/papers/randomized-boolean-branching-programs/shifted-tables/replay.pdf#page=2) extracts a single global acceptance equation among the discarded equations. That lemma allows its location to be unknown.

Pages 4–7 use one control bit and reserve the product of the two last shares as a separate final AND. This increases the terminal count from $t+1$ to $t+2$. The new direction is exactly its unit vector. On every tape, every affine substitution on earlier gates is correct and the sole possible discrepancy is at the designated gate. For a fair choice between the two nonempty classes, forcing this biased AND to zero proves the lower bound for adaptive readers. The polynomial voter gets the entire table. There is no high acceptance promise and the compiler makes no claim about the original promise derandomization threshold.

### Two attempts at a fast voter

[Learning a change of coordinates from failed runs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9862d603cd92088bd09557fcacaab78a624df107/papers/randomized-boolean-branching-programs/shifted-tables/coordinates.pdf) uses low rank on the rejection set with evaluable proposals. The bad parity matrices on page 8 have rank one there but checking a proposal can already encode SAT. Pages 9–10 instead give an evaluable test with one common subset of failures for all labels. A nonempty label forces a nonsingular principal matrix in characteristic two. Its dimension is exponential. [Lohrey and Schmidt-Schauß](https://www.eti.uni-siegen.de/ti/veroeffentlichungen/14-csr.pdf) study different succinct representations and determinant questions. The first multiplication in the proposed norm computation can require parity counting. This does not exclude other ways to obtain the final bit.

[When audits miss slow mixing in training orders](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e715a2da813c01371b0368cdcc8ef45175d96733/papers/training-order-mixing/training-orders.pdf) uses a final translation in a complementary subspace to mix the slow labels. The present task must retain named labels across changes of origin. [Rank, stored prefixes and oracle separation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9862d603cd92088bd09557fcacaab78a624df107/papers/randomized-boolean-branching-programs/shifted-tables/oracle.pdf) studies a paired oracle. The bounds on pages 12–13 here apply to the stated access models only. None of these comparisons establishes priority.
