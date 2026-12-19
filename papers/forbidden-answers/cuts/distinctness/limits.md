# Can the middle bit give a stronger lower bound?

[One fewer NOT](README.md) · [Finite checks](controls.py) · [Expected output](expected.txt)

There are two tempting routes from the Boolean bound. One changes the model to formal polynomials. The other tries to use Kernel R's magnification theorem, which needs only a superlinear bound on a particular family. The same list test gives a concrete check on each route.

## 1. The unique multilinear extension depends on the field

Fix a field $K$. Write $h=2^w$, $b=2w$, $q=2^b=h^2$ and $N=hb$. Let $P_w$ be the unique multilinear polynomial in the **raw list bits** agreeing with $D_w$ on the Boolean cube. This extension is taken after reading the forced middle bit on lists. We make no assertion about substituting complementary inputs into a polynomial on physical states before multilinearization.

| Field | Arithmetic circuit size for the formal polynomial $P_w$ |
| --- | --- |
| Characteristic two | Polynomial in $N$ |
| Any fixed characteristic other than two | Superpolynomial in $N$, using either of the cited permanent bounds |

In either case $D_w$ on bits can be computed by a polynomial number of comparisons. Requiring the canonical multilinear polynomial changes the problem. A Boolean gate-by-gate arithmetization can produce powers such as $x^2$ that agree with $x$ only on Boolean inputs.

### A permanent in the lowest nonzero degree

For an integer $k\ge 1$ set $s=2k^2-k$ and choose $h\ge 2s$. Form a bipartite graph with two sheets.

* On sheet 0 make $k$ disjoint horizontal paths. In row $i$ the $k$ black ports $A_{ij}$ alternate with $k-1$ white internal vertices.
* On sheet 1 make $k$ disjoint vertical paths. In column $j$ the $k$ white ports $B_{ij}$ alternate with $k-1$ black internal vertices.
* Join $A_{ij}$ to $B_{ij}$ by an edge of weight $X_{ij}$. All path edges have weight one.

Each side has $s$ vertices. In a perfect matching exactly one black port in each row must leave its path, and exactly one white port in each column must do so. Removing the selected port from a path leaves two even paths with unique matchings. The crossing edges are therefore a permutation with no multiplicity factor.

**Encoding.** Index rows and columns from zero. Give the ports coordinates $(2i,2j)$ on their respective sheets, using the intervening odd coordinates for internal vertices. Encode each coordinate by reflected binary Gray code, followed by a sheet bit. Every edge flips one bit. This takes $2\lceil\log_2(2k-1)\rceil+1\le 2w$ bits, so pad with zeros. Extra adjacencies in the ambient cube are harmless. Only the graph edges give live directions.

Use one moving record for each black vertex and a fixed copy of its label as a separate record. Pad the list with $h-2s$ distinct unused labels outside both vertex sets. If a black vertex has code $a$, use a variable $z_e$ for each incident edge $e$ in its direction of change. Substitute $z_e$ if that bit of $a$ is zero and $1-z_e$ if it is one. Fix the remaining bits to $a$. Distinct incident edges change distinct coordinates. Call the resulting multilinear polynomial $Q$.

Every Boolean assignment with fewer than $s$ flips leaves a moving record equal to its fixed copy. With exactly $s$ flips an accepted assignment must move every record once, and its destinations must be distinct white vertices. These assignments are exactly perfect matchings. For a multilinear polynomial, the coefficient on support $T$ is the alternating sum of its values on subsets of $T$. Consequently all lower coefficients vanish and the degree-$s$ component is the matching polynomial. Setting path variables to one and crossing variables to $X_{ij}$ **after** extracting this component gives $\operatorname{per}_k(X)$.

For each gate keep components through degree $s$. Addition is componentwise and multiplication uses truncated convolution. This costs $O((s+1)^2)$ gates per original gate and works over finite fields as a formal identity. For every sufficiently large $w$ take $k=\lfloor\sqrt h/2\rfloor$. Then $2s\le h$ and $N=O(k^2\log k)$. A polynomial bound on $P_w$ would give polynomial-size permanent circuits at these growing dimensions.

The last step uses the exact permanent bound outside characteristic two in either [OpenAI's 24 November release](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/README.md) or [Anthropic's statement](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean). The second [release note](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/README.md) describes the review status. Neither source is needed for the grid identity.

### A polynomial circuit in characteristic two

For record $i$ and possible value $v$, put

$$
A_{iv}=\prod_{j:v_j=1} x_{ij}\prod_{j:v_j=0}(1-x_{ij}).
$$

Then $P_w=\sum_{\pi:[h]\hookrightarrow[q]}\prod_i A_{i,\pi(i)}$ over any field. The sum is multilinear and agrees with distinctness on bits. In characteristic two take the alternating matrix

$$
W=\begin{pmatrix}0&A\\-A^{\mathsf T}&J-I\end{pmatrix},
$$

where $J$ is the all-ones matrix of order $q$. Its Pfaffian equals $P_w$. Indeed the first $h$ vertices must match distinct value vertices. Each injection leaves an even number $q-h$ of value vertices, with an odd number of perfect matchings. All signs are one in this characteristic.

The dimension $q+h$ is polynomial. For a division-free construction let $2d=q+h$ and use a block diagonal alternating matrix $B$ of standard two-by-two blocks with upper entry one. Work on $B+tW$ modulo $t^{d+1}$. Each successive upper pivot has constant term one, so its inverse is a truncated geometric sum. Clear the first pair against the remaining indices by adding multiples of its two rows and the same multiples of the corresponding columns. These simultaneous additions preserve the Pfaffian by alternation. They preserve the constant blocks on the remaining indices. After eliminating all pairs the product of pivots gives the Pfaffian, and its coefficient of $t^d$ gives $\operatorname{Pf}(W)$. Truncated coefficient arithmetic has polynomial cost. See also [Mahajan, Subramanya and Vinay](https://eccc.weizmann.ac.il/eccc-reports/1999/TR99-030/index.html).

The checker calculates all 4,096 coefficients of the small restricted polynomial for $k=2$. It counts matching monomials through $k=6$. It also compares evaluation by injections and by Pfaffians on 768 points over $\mathbb F_4$, including inputs outside the Boolean cube.

## 2. Why a direct list reduction misses the random M2 hosts

[HOST-MAP, Section 1.12](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e6b725cee7743cb7ec6234923917203479f8636b/learning-manufacture/last-gate/HOST-MAP.md#L758-L784) gives a sufficient target. For arbitrarily small fixed $\delta>0$ take $u$ hidden group letters, $v$ output words with $u$ of order $v^\delta$, and fixed arity $\kappa$ for that choice of $\delta$. A superlinear Boolean size bound on the specified image predicates would suffice for the magnification argument. Can the list lower bound provide it?

**Restriction on this route.** Fix a finite group $G$. Suppose an ordered host $H$ on $u\ge\kappa+1$ letters has the following property. Whenever two assignments agree on the products in $H$, they agree on every ordered length-$\kappa$ product with distinct indices. Then exact membership in $\operatorname{Im}F_H$ has a verifier with $O_G(u+\kappa v)$ gates and witness bits in total and exactly one accepting witness on every yes input.

To see this, take two assignments $z,z'$ in the same fiber. For any distinct $i,j$, use the same ordered suffix of $\kappa-1$ other indices after $i$ and after $j$. Divide the two products on the right. The suffix cancels, giving

$$
z_i z_j^{-1}=z'_i(z'_j)^{-1}.
$$

Thus $z'_i=z_i g$ for one common right multiplier $g$. Only some multipliers may work. Fix an order on $G$ and accept a witness $z$ if it gives the requested output and no $zg$ giving that output has a smaller first letter. All $|G|$ checks together have the stated cost. Use unique binary encodings, rejecting invalid symbols. Distinct witnesses have distinct first letters, so the accepted witness is unique.

**Why the property holds in the random regime.** Use the [single-replacement argument in the repository](../../../../learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/increments/Kernel-R-increment-25-one-sample-verification-magnification.md). A pair distinguished by any ordered scope disagrees on one random scope with probability at least $c/u$ for $c=(2|G|^2)^{-\kappa}$ and all sufficiently large $u$. This follows by choosing a most frequent pair of letters and testing either the constant pattern or a single replacement. A union bound on missing any distinguishable pair in $v$ independent draws is at most $|G|^{2u}\exp(-cv/u)$, tending to zero for $v/u^2\to\infty$. Conditioning on distinct unordered supports preserves the conclusion when $\kappa>2/\delta$ in this regime. This property uses the sampling argument, beyond a distance bound on the words already in the image.

**Consequence for reductions.** Consider any acyclic fan-in-two Boolean computation with exact membership gates on hosts satisfying this property. Charge ordinary gates once and each such call $u+\kappa v$, with fixed $G$. It cannot compute $D_w$ at total cost $O(N)$ under the [counting version of Weis's transfer](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/main.tex#L162-L171).

Guess one bit $b$ per call and use it wherever the call's answer is needed. Add a private choice of two branches per call. One accepts exactly when $b=0$ and all private witness bits are zero. The other runs the unique-witness verifier. For the actual membership bit $a$ on the proposed input to this call, the extension count is $(1-b)+a$, odd exactly for a correct guess. For fixed guesses, the private counts multiply. Summing over guesses with accepting final output leaves odd parity exactly for the correct accepting computation, since the gates are acyclic. A linear-cost reduction would therefore compute list distinctness by counting modulo two with linear total gates and witness bits, contrary to the cited bound.

This rules out a linear-cost reduction even with several dependent calls. It also covers a reduction required to work for **every** completion of the gap promise on these hosts, since exact membership is one valid completion. The checks enumerate full ordered scopes for two small symmetric-group examples and one alternating-group example. They do not sample the asymptotic ensemble.

The [weighted counting argument](../ambiguity/) removes the random-host assumption for the fixed-gap problem when $u^2=O(v)$. It gives a similar obstruction for exact membership given a sufficiently small separating sample. The deterministic circuit question remains open.
