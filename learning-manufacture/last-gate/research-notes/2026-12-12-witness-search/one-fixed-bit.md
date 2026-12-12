# Kernel R | One fixed bit when the order is public

**Research note for independent review · 12 December 2026**

## What the bit measures

Suppose a valid observation determines every ratio of two hidden letters in $A_5$. Keep the two positions fixed and ask whether the permutation $z_2z_1^{-1}$ sends 1 to a smaller number than it sends 2. How much work does this one answer require if the entire order of every product is public?

The answer depends on **which descriptions the same algorithm must handle**. The principal result of this note is a construction in the rounded model of [the swap experiment](swap-price.md). It encodes a Boolean verifier in a single fixed bit. For an unambiguous verifier, the construction enforces ratio separation on the whole group domain, including malformed hidden assignments. A pair of rounded sums hides a Boolean symbol at zero penalty and reveals it at the appropriate scale when the penalty is positive. The construction is deterministic and uses repeated scopes.

| Question | Result argued here | Scope |
|---|---|---|
| Can a single bit recover a witness? | Six adaptive binary queries per ratio suffice, followed by at most 60 anchor checks. | Exact prediction across a family closed under relabelling and conjugation |
| What if the description varies with each input? | Polynomial-time prediction is equivalent to deterministic polynomial-time solution of SAT under the zero-or-one-solution promise. | Valid inputs to globally ratio-separating rounded systems |
| What if one good system is generated for each length? | Every such family has a polynomial-time predictor if and only if $\mathrm P=\mathrm{UP}$. | One polynomial-time generator per family, with a unary length parameter |
| How hard is it to verify separation? | Testing global ratio separation is coNP-complete, even with a designated active target known to be valid. | Designed rounded systems |
| What remains when all order information is fixed in advance? | A nearly quadratic branching-program size bound, a formula bound, and a superlinear small-space time bound transfer to a single bit. | Explicit designed systems and specified computational models |
| What carries over to the independent random experiment? | A positive density of ordered pairs need large separate bit circuits, conditional on the estimates in the [swap manuscript](swap-price.md). | A different argument, with a factor $n$ loss relative to indexed search |

**Status.** These are proposed paper proofs. The finite checks in Appendix A are reproducible with Python alone. There is no Lean certification or external review of this note. No unrestricted superpolynomial lower bound is proved. In particular, the results do not settle $\mathrm P$ versus $\mathrm{NP}$ or $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.

## 1. Models and promises

Write $G=A_5$, $e$ for the identity, and $uv$ for the permutation applying $v$ first. For an ordered list $I$ of $k$ distinct indices, $P_I(z)$ is the product of the selected letters in order. A raw observation is a list of such products. In the rounded model a description $D$ specifies $n$ blocks of $L=n^4t^2$ rows, each with a reference list, an optional swap of the first two positions, and a table $\chi:G\to\{0,1\}$ with 30 ones. Use the actual ordered list in each product. Set

$$
W=4t(n+1),\qquad s_j(z)=\sum_{\ell\in j}\chi_\ell(P_{I_\ell}(z)),\qquad
Y_r(z)_j=\left\lfloor\frac{s_j(z)+4tr}{W}\right\rfloor,\quad 0\le r\le n.
$$

A word is **active** at $r$ if every residue is in $[t,W-t)$. The number of reserved rows is $N=nL$. Throughout the construction the rows can be written out explicitly in polynomial time. Equal ordered lists may occur on different rows. The model requires distinct indices *inside* each row.

Call $D$ **separating** at $r$ if

$$
Y_r(z)=Y_r(w)\quad\Longrightarrow\quad
z_i z_1^{-1}=w_iw_1^{-1}\quad\text{for all }i. \tag{S}
$$

This implies equality of every pairwise ratio. We normally require (S) at **every offset**, for all words, including inactive ones. It is the ratio conclusion of equation (2) of the supplied French manuscript. We make no general identification of (S) with determining every ordered product. For raw observations use the same definition with $F_H$ in place of $Y_r$.

Define

$$
b(g)=[g(1)<g(2)],\qquad
B(D,r,y)=b(z_2z_1^{-1})\quad\text{when } Y_r(z)=y. \tag{1}
$$

The main promise is that $D$ is separating and $y$ has an active preimage. Any compatible word gives the same answer. The results on deterministic solvability also hold if activity is dropped. A total algorithm for a promise problem has a polynomial clock on every input and arbitrary answers outside the promise. Descriptions, including all swaps, are inputs unless a particular family is fixed beforehand.

We will distinguish the total existential language asking for a compatible word with bit 1. This language belongs to NP by direct verification. The promise in (1) is stronger than merely guaranteeing that $y$ is valid.

## 2. From one binary test to a complete witness

### 2.1. A group calculation

Consider the 60-bit word

$$
C(u)_h=b(huh^{-1}),\qquad h\in G.
$$

The function $b$ is balanced since right multiplication by $(1\,2)(3\,4)$ interchanges the two images being compared. Exact enumeration of the 1,770 unordered pairs of codewords gives minimum distance 18, attained by ten pairs. Thus all 60 answers tolerate eight arbitrary errors in a single word under nearest-neighbour decoding.

For an exact oracle the full code is unnecessary. A binary tree of depth six distinguishes the 60 codewords. The check in Appendix A searches only splits with both children small enough to fit in the remaining depth. The recursion is an exhaustive proof by finite case analysis of the existence of the tree. Five questions cannot distinguish 60 arbitrary group elements. This optimality concerns the code query model alone.

### 2.2. The uniform reduction

For each $i\ne1$, move hidden index $i$ to position 2 by renaming it throughout the description, keeping 1 fixed. For a queried $h$, conjugate every hidden letter by $h$. This can be simulated without knowing the letters.

- For raw observations, conjugate every supplied output by $h$.
- For rounded observations, replace each table by $\chi^h(x)=\chi(h^{-1}xh)$ and leave $y,r$ and the swaps unchanged.

Conjugation commutes with ordered products. In the rounded case every sum and every activity flag is preserved, and all transformed tables remain balanced. Relabelling and conjugation are invertible, so separation is preserved. The oracle now answers $C(z_i z_1^{-1})_h$. Using the tree for each $i$ recovers $\rho_i=z_i z_1^{-1}$ in at most $6(n-1)$ calls. Put $\rho_1=e$. Try $w_i=\rho_i a$ for the 60 possible $a\in G$, checking the observation and, if required, activity. At least one choice works.

**Restriction on this inference.** The calls can change the description. A circuit specialized to one rounded system need not answer them. Section 6 gives a separate argument for fixed systems. Section 8 gives a different code that preserves the description in the random experiment.

### 2.3. A canonical certificate

On a separating system a fibre is contained in the 60-element right orbit of any member. A verifier guesses $z$, checks validity and any requested activity, and rejects if a lexicographically smaller $za$ passes those same checks for some $a\in G$. Here $(za)_i=z_i a$ and group elements have a fixed order. The right orbit can contain words outside the fibre, which is why the checks must be repeated.

Exactly one candidate survives on a valid promised input. For invalid observations none survives. Testing the bit of that canonical candidate gives an unambiguous verifier for each answer on the promise. This distinction between existence and uniqueness will control the complexity classification.

## 3. Encoding a verifier in balanced product rows

**Construction theorem.** Let $V(p,x,w)$ be a Boolean verification circuit with three types of arguments. The string $p$ is supplied by public row swaps, $x$ is supplied by visible quotient coordinates, and $w$ is a proposed witness. A designated Boolean wire $o$ is to be read from (1). There is a polynomial-time construction of descriptions $D_p$, one offset $r_*$ and vectors $y(x)$ with these properties.

1. For a fixed circuit, the reference lists, tables, block positions and $r_*$ are independent of $p,x,w$. The variable swaps are copies of bits of $p$ with a fixed orientation convention. Each coordinate of $y(x)$ is constant or a function of one bit of $x$.
2. The fibre over $y(x)$ at $r_*$ is in bijection with the accepting witnesses of $V(p,x,\cdot)$. Every member is active, and (1) reads $o$.
3. The following three conditions are equivalent. The verifier has at most one accepting $w$ for every $x$ at this $p$. The description satisfies (S) at $r_*$. The description satisfies (S) at every $r$.
4. For fixed fan-in Boolean circuits the hidden length is linear in the circuit description measured in wires, gates and input slots, up to fixed constants. One may take $a=101$, $k=3(a-1)=300$ and $t=240$ for sufficiently large padded $n$.

The assertion allows the empty witness set. In particular, an unsatisfiable input can give a globally separating system with an invalid target. The construction proves a worst-case theorem. Its repeated rows, deliberately selected tables and tied copies of swap bits are substantial departures from the independent experiment.

### 3.1. An exact balanced-table identity

For any integer vector $f$ on $G$ with $\sum_g f(g)=0$, one can realize a contribution of $f(P)$ above the half-row baseline using exactly $\sum_g|f(g)|$ balanced rows on a single product $P$.

Take a positive coordinate $u$ and a negative coordinate $v$. Choose 29 other group elements $J_0$ and use the indicator tables of $J_0\cup\{u\}$ and $G\setminus(J_0\cup\{v\})$. Their sum is $1+[P=u]-[P=v]$. Pair units of positive and negative mass until the vector is exhausted. Unused rows of a block are filled in complementary pairs on identical ordered lists. Thus any even budget $L$ large enough gives the exact block sum $L/2+\sum f(P)$.

Allow a nonnegative integer penalty of the form

$$
E(z)=\sum_\ell w_\ell[P_{I_\ell}(z)\in S_\ell],\qquad
M=\sum_\ell |w_\ell|,\qquad D_0=\sum_\ell w_\ell|S_\ell|. \tag{2}
$$

Individual weights may be signed. We will prove nonnegativity on the entire domain in each application. The observable centred expression is

$$
Z=60E-D_0.
$$

A single unit term consumes $2|S|(60-|S|)\le1800$ rows. Hence $Z$ costs at most $1800M$ rows. Even when a test uses a swap, its table and its centred vector are fixed beforehand. Every copy uses that same swap bit.

### 3.2. Reference products and calibration

Reserve two disjoint ordered lists $J,K$ of $k-1$ indices each, disjoint from indices 1 and 2, two marker slots $p_A,p_B$, and all Boolean slots. Write $J_s$ for the first $s$ members of $J$. Define $n+1$ raw products

$$
U_i=P_{(i,J)}\quad(i\notin J),\qquad
V_j=P_{(j,K)}\quad(j\in J\cup\{1\}).
$$

Knowing them determines all ratios, by $U_iU_1^{-1}$ outside $J$ and $V_jV_1^{-1}$ inside $J$. No calibration assumption is needed for this fact.

Charge one unit of penalty for each failed requirement below.

- Require $U_i=e$ for $i\in K\cup\{1\}$ and $V_j=e$ for $j\in J\cup\{1\}$.
- Set $A=(1\,2\,3)$ and $B_0=(1\,2)(3\,4)$. Require $U_{p_A}=A$ and $U_{p_B}=B_0$.
- Require $P_{(1,p_A,J_{k-2})}=A$ and $P_{(1,p_B,J_{k-2})}=B_0$.

At zero calibration penalty all letters on $J,K,\{1\}$ equal some $a_0$. As $30\mid k$ and $A_5$ has exponent 30, $U_i=z_i a_0^{-1}$. The final two tests require $a_0$ to commute with both markers. The centralizer of $A$ in $A_5$ is $\langle A\rangle$, and neither nonidentity power commutes with $B_0$. Thus $a_0=e$. All padding is now identity and the markers are their specified constants. The argument is used only on the zero-penalty branch.

### 3.3. Boolean logic and visible order

Take $c=(1\,3\,4\,5\,2)$. True is encoded by $e$, false by $c$, so $b(e)=1$ and $b(c)=0$. Use a fan-in-two AND/OR basis with NOT gates. Encode every gate by clauses of width at most three enforcing its full truth-table equivalence. Require the acceptance wire to be true. Fresh gate variables are uniquely determined by the inputs. Remove duplicate literals and tautologies. An empty clause can be implemented by contradictory unit requirements. Assign the positive literal of $o$ to hidden position 2, using a fresh equality copy if necessary.

Use distinct positive and negative slots for each Boolean variable. Require both raw letters to belong to $\{e,c\}$ and require their joint product, padded at the end by $J_{k-2}$, to be $c$. They now encode opposite truth values. For a clause on $\ell\le3$ distinct literal slots, penalize equality of their padded product to $c^\ell$. Since $c$ has order five, this detects exactly an all-false clause. All failed requirements contribute one unit each to (2).

To supply program bit $p_j$ to a positive slot $i_j$, form one additional test. Its reference product is

$$
P_{(p_A,p_B,i_j,J_{k-3})}.
$$

Keep the first two letters in this order for $p_j=1$ and swap them for $p_j=0$. Require membership in $\{AB_0,B_0Ac\}$. With the calibration and alphabet tests satisfied, the four possibilities are

| Program bit | Letter $e$ | Letter $c$ |
|---|---|---|
| 1 | $AB_0$, accepted | $AB_0c$, rejected |
| 0 | $B_0A$, rejected | $B_0Ac$, accepted |

These tests enforce the requested program. Their accepted sets do not depend on the input string. All other rows can keep their reference order. This use of noncommutation already works with the two markers in $A_4$. The construction establishes no special hardness of non-solvable groups.


## 4. A rounded observation that separates the entire domain

The main issue is a possible collision between two malformed words. A solution-count argument confined to the intended Boolean words would leave this case untreated. The following construction gives a direct decoder whenever the penalty is positive. We give a version with several scales because Section 7 uses a larger penalty.

### 4.1. Parameters and visible coordinates

Let $h\in\{1,6\}$ and choose $n$ odd, $b_0=(n+1)/2$, with $M<b_0^h$. Take

$$
t=240b_0^{h-1},\qquad W=8b_0t,\qquad L=n^4t^2,\qquad
r_*=(b_0-n^4t/8)\bmod(n+1).
$$

The quantity $L/2+4tr_*$ has residue $W/2$ modulo $W$. Write $Q_r=\lfloor(L/2+4tr)/W\rfloor$. For $h=1$ use the parameters of Section 3. For $h=6$ take $a=601$ and $k=1800$. Both choices satisfy $1\le t\le (n^a)^{1/100}$ for sufficiently large $n$. Only the $N=nL$ reserved rows are used.

One block records the penalty by giving it the centred contribution $WZ$. Its quotient is $Q_r+60E-D_0$. Thus $E$ is known at every offset, independently of any hidden letters.

Call the positive slots for visible bits $x$ **visible**. Give each its own raw block. Call all other Boolean slots **hidden**, including the output slot 2. All remaining products among the $n+1$ products from Section 3.2 are also made visible. These remaining products can be packed in pairs. For a fixed bijection $\iota:G\to\{0,\ldots,59\}$ let $l(u)=2\iota(u)-59$. The centred block contribution for two raw products $u,v$ is

$$
W\big(l(u)+60l(v)\big).
$$

A single product uses $Wl(u)$. These integer functions are centred separately and give injective codes after subtracting $Q_r$. The two-place code is injective by radix 60. The extra slots used to enlarge $n$ are ordinary free group letters. Their raw products are made visible too.

### 4.2. Two rounded blocks per scale

For one hidden raw symbol $u=U_i$, enumerate the 58 letters other than $e,c$ as $g_{+j},g_{-j}$ for $1\le j\le29$. Put

$$
\phi(e)=-W/2+2t,\qquad \phi(c)=W/2-2t,\qquad
\phi(g_{\pm j})=\pm4jW.
$$

Let $\alpha(e)=\alpha(c)=1$, $\alpha(g_{+1})=-2$ and $\alpha=0$ elsewhere. Both $\phi$ and $\alpha$ have zero sum. For $j=0,\ldots,h-1$ set

$$
A_j=\frac{3t}{b_0^j},\qquad \lambda_j=A_j/60,\qquad
C_j\equiv \lambda_jD_0\pmod W,\quad -W/2\le C_j<W/2.
$$

The multipliers are integers. For $\sigma\in\{-1,+1\}$ create a block of sum

$$
s_{i,j,\sigma}=
L/2+\underbrace{\phi(u)+\sigma C_j\alpha(u)}_{\text{one centred table vector}}
       +\sigma\lambda_j(60E-D_0). \tag{3}
$$

The residue correction $C_j$ is fixed before the swaps. Using its centred representative keeps the other alphabet symbols apart.

**Step 1.** If the penalty is known, any two candidates other than the pair $\{e,c\}$ are distinguishable in either block. The two Boolean values of $\phi+\sigma C_j\alpha$ have absolute value at most $W$. The exceptional positive value at $g_{+1}$ is in $[3W,5W]$. The remaining non-Boolean values are unchanged and separated by at least $4W$ from one another. Each required gap is at least $W$.

**Step 2.** At $E=0$ and $r=r_*$ the Boolean values coincide after rounding. In fact $C_j-\lambda_jD_0$ is an integer multiple of $W$. The two residues are $2t$ and $W-2t$, both active, and their quotients agree. This common quotient is computable without the Boolean letter.

**Step 3.** Suppose $1\le E\le M$. Choose the unique $j$ such that $b_0^j\le E<b_0^{j+1}$. Then

$$
3t\le A_j E<3b_0t=3W/8.
$$

The raw gap from $e$ to $c$ is $W-4t$. For both Boolean letters to have the same quotient in a given block, the lower value must have residue in $[0,4t)$. Across the two signs its residues differ by $2A_jE$ modulo $W$. This difference is between $6t$ and $3W/4$, so its circular distance from zero exceeds $4t$ for sufficiently large $n$. Two residues in $[0,4t)$ cannot have that distance. At least one of the two signs separates the letters, for **every** offset. This calculation uses equality of the penalties of two colliding words, obtained from the dedicated penalty block.

Thus on $E>0$ the two signs at the selected scale recover every hidden raw symbol by trying the 60 possible values. The proof covers arbitrary group words.

### 4.3. Row counts and block counts

The penalty block uses at most $1800WM$ rows. A packed raw block uses at most $60\cdot59(1+60)W=215940W$ rows. In (3) the table vector uses fewer than $7200W$ rows, and the penalty costs at most $1800\lambda_jM$ rows. All counts are even. For fixed $h$ the largest count is $O(W(M+1))=O(n^{2h})$ while $L=\Theta(n^{2h+2})$. Complementary pairs fill every remaining slot. An entirely unused block receives $L/2$ pairs. These fill rows use constant order choices. The term $D_0$ in (2) depends only on the tests and their weights, so every correction and every multiplicity can be fixed independently of the program swaps.

If there are $s$ hidden products and $v$ individually visible input products, the number of blocks used is at most

$$
1+2hs+v+\left\lceil\frac{n+1-s-v}{2}\right\rceil.
$$

Choose $n$ large enough for this to be at most $n$. Increasing $n$ only adds visible filler products, packed two per block. In Section 3 the number of tests and the number of slots before padding are linear in the Boolean circuit size for fixed $k$. Taking $h=1$ and increasing $n$ by a constant factor suffices. The inequalities above give a direct polynomial-time choice of padding.

### 4.4. Proof of the construction theorem

For a target $y(x)$ set all padding and filler letters to $e$, set the markers to $A,B_0$, set the visible positive letters to their prescribed values and use $E=0$ in the penalty block. Use the common Boolean quotient in each hidden block. This recipe does not require knowing a witness. Every target block is active on a realizing word, by Step 2 and the residue $W/2$ for the remaining blocks.

A witness for $y(x)$ has $E=0$ by the penalty block. Calibration, complement constraints, clauses, and program tests must all hold. The visible blocks fix $x$ and all fillers. Conversely every accepting witness determines the remaining gate variables uniquely and gives a realizing word. Hence this correspondence is bijective. Since $z_1=e$, the bit of $z_2z_1^{-1}$ reads $o$.

Now consider two arbitrary words with equal observations at any common offset. They have the same $E$. For positive $E$ all raw products can be recovered by Steps 1 and 3. Their ratios therefore agree. For $E=0$, both words are correctly calibrated. Their visible inputs and fillers agree. If the accepting witness is unique for each visible input, all Boolean letters agree as well. This proves global (S) at every offset.

Conversely, two distinct accepting witnesses for the same $x$ give the same active target at $r_*$ and differ at a literal slot relative to the identity anchor. This violates (S). The theorem follows. $\square$

**Small worked instance.** Let $p$ pin the truth value of $x$ by a swap. Require $x\lor y$, optionally adding $\neg y$. Hide both variables and use $x$ as the designated output. No primary bit is exposed. With $n=2001$, $k=300$, $h=1$ the implementation in Appendix A evaluates the centred sums with exact multiplicities.

| Extra clause | Program bit | Accepting pairs $(x,y)$ | Number of preimages of the designated target |
|---|---:|---|---:|
| None | 0 | $(0,1)$ | 1 |
| None | 1 | $(1,0),(1,1)$ | 2 |
| $\neg y$ | 0 | None | 0 |
| $\neg y$ | 1 | $(1,0)$ | 1 |

The second row violates (S) even though its two witnesses agree on the designated output. The third row is separating and the designated target is invalid. These two examples distinguish validity, well-definedness of one bit, and full ratio separation.

The construction permits a direct polynomial-time decoder on the positive-penalty part of the image. All difficulty inherited from the verifier lies on the zero-penalty part. A typical word under the uniform group distribution need not visit that part.

## 5. The complexity of a variable description

### 5.1. Deterministic equivalence with the zero-or-one SAT promise

Write **Promise-Unique-SAT** for the task of rejecting a formula with zero satisfying assignments and accepting one with exactly one, with arbitrary behaviour on formulas having more. This differs from deciding whether an unrestricted formula has exactly one solution.

**Theorem.** A deterministic polynomial-time predictor for (1) on the stated promise exists if and only if Promise-Unique-SAT has a deterministic polynomial-time solver.

*From unique SAT to the bit.* Encode the polynomial-time canonical verifier of Section 2.3, including the bit-1 test, as a Boolean circuit. Use the full defining equivalences for every gate when translating to CNF, so that each accepting witness has exactly one satisfying extension. Use a unique encoding of each group element and reject noncanonical encodings. On the promise the resulting formula has either zero or one solution. An oracle answer gives the bit.

*From the bit to unique SAT.* For a formula $\psi(w)$ and each position $i$, use the verifier that accepts exactly satisfying assignments and takes $o=w_i$. A harmless fixed extra variable can handle zero-length assignments. The descriptions are globally separating if $\psi$ has at most one solution. If a solution exists, every query is active and valid and the answers reconstruct it. Check the reconstructed assignment directly against $\psi$. If $\psi$ is unsatisfiable, the targets may be invalid, but no choice of oracle replies can pass the final check. The calls are nonadaptive and their number is polynomial. $\square$

The second direction is correct for **every total extension** of the promised predictor. It can ask questions outside the promise on a negative input. It does not claim a reduction that always asks promised questions. The same proof works with only $h=1$, and with an architecture fixed per input length by supplying the formula and index as program bits to one universal verifier.

A sharper promise-preserving statement is also available. Consider promise problems having one polynomially verifiable certificate for the correct answer and none for the opposite answer on every promised input, with no restriction elsewhere. This is $\mathrm{PromiseUP}\cap\mathrm{PromiseCoUP}$ under the usual pair-of-verifiers definition. Combine the two certificate relations with a label bit and unique padding. For fixed input $p$ there is exactly one accepting labelled certificate on the promise. Use no visible input and designate the label as $o$. The output instance is then separating and valid for either answer. As usual, use fixed-length injective encodings of certificates with their original length and a unique padding string. The converse is Section 2.3. This proves completeness for that class under promise-preserving polynomial-time many-one reductions.

### 5.2. Consequences for randomized and nonuniform computation

The [Valiant–Vazirani isolation theorem](https://doi.org/10.1016/0304-3975(86)90135-0) gives the consequence

$$
\text{a deterministic polynomial-time predictor for varying descriptions}
\quad\Longrightarrow\quad \mathrm{NP}=\mathrm{RP}.
$$

For clarity, let a satisfiable formula on $m$ bits have $s$ solutions. Choose $k$ uniformly from $1,\ldots,m+1$ and a random affine map to $k$ bits over $\mathbb F_2$. Retain the solutions sent to zero. Some $k$ satisfies $2s\le2^k<4s$. For that $k$, each candidate maps to zero with probability $2^{-k}$ independently of any one other candidate. A union bound conditional on this event gives probability at least $s2^{-k}(1-(s-1)2^{-k})\ge1/8$ of exactly one surviving solution. Enforce the hash with deterministic gate equivalences. No unsatisfiable input acquires a solution. Repetition and explicit checking give one-sided error. This gives a randomized route from SAT. A deterministic polynomial-time isolation procedure is not supplied.

For circuits with **the full varying description as input**, one obtains the exact statement

$$
\text{polynomial-size circuits solving the bit promise}
\quad\Longleftrightarrow\quad \mathrm{NP}\subseteq\mathrm{P/poly}. \tag{4}
$$

The right-to-left implication follows from the total NP language. In the forward direction use the isolation and reconstruction algorithm with the promised circuits. Amplify its error below $2^{-m'-1}$ for formulas of encoded length $m'$. A union bound fixes random coins good for all strings of that length. The resulting SAT circuits have polynomial size. The standard polynomial-time reduction to SAT gives (4). All query lengths are polynomially bounded, so the finitely many circuit lengths needed at each input size can be included. This argument does not select a different circuit for every possible description at run time.

### 5.3. Verifying separation and dropping separation

**Testing (S) is coNP-complete.** A violating offset and two words are a polynomial-size certificate of failure. For hardness, given a formula $\psi(w)$, use a verifier accepting either a fixed dummy solution $(o,w)=(0,0^m)$ or $(1,w)$ with $\psi(w)=1$. There is no visible input. The system separates at all offsets exactly when $\psi$ is unsatisfiable. The same equivalence holds for separation at the single supplied offset $r_*$. The designated target is active and valid even with the dummy witness supplied.

**The total existential bit is NP-complete even on guaranteed-valid targets.** Use this same verifier. A bit-1 witness exists exactly when $\psi$ is satisfiable. The verifier's dummy solution makes the target valid in both cases. This result continues to hold if one compatible word is given. That word need not establish the absence of another word with bit 1. When $\psi$ is satisfiable the target deliberately violates (S). Using this reduction to claim NP-hardness under the separating promise would be a logical error.

For a fixed formula length, a deterministic circuit can evaluate an encoded formula and validate the assignment format. Its uniform construction takes polynomial time. Sending the formula through the public program swaps gives these hardness results with one background per length, fixed tables, and one fixed target vector per length. Only the specified order choices vary.


## 6. One separating system per length

Let a generator on $1^m$ produce a separating rounded description $D_m$ and an offset $r_m$ in time polynomial in $m$. Supply the unary parameter and the observation to the predictor. Each family can have its own algorithm. Define UP by deterministic polynomial-time verifiers with at most one accepting certificate on **every** input, using canonical witness lengths.

**Theorem.** Every such generated family has a polynomial-time exact predictor on valid active observations if and only if $\mathrm P=\mathrm{UP}$.

*Upper implication from equality of classes.* For a fixed generator, generate the description, reject malformed observations and use the canonical bit-1 verifier. It is unambiguous for every input because the generator always produces separating systems. The resulting total language belongs to UP. Under $\mathrm P=\mathrm{UP}$ it has a polynomial-time decider.

*Converse.* Let $V(x,w)$ be any unambiguous verifier, with a fixed polynomial witness length at each $|x|=m$. Build one circuit per length with visible inputs $x$ and an address $i$. It requires $V(x,w)=1$, checks the address range and computes $o=w_i$. A forced padding bit handles empty witnesses. This circuit has at most one accepting $w$ for every visible pair. Apply Section 3 with no program inputs. The result is a single uniformly generated globally separating description per length. On a YES input the targets $y(x,i)$ are valid for every address. Query the predictor at each address and verify the assembled witness. On a NO input verification fails for every answer vector. Hence the language of $V$ belongs to P. $\square$

The address in this proof is encoded in public observation values. The output always tests hidden positions 2 and 1, and all queries use **the same description**. In the converse proof for a varying description in Section 5 the argument instead permits different descriptions.

A parallel statement holds without a uniform generator. The following two assertions are equivalent.

- For every polynomial-length sequence of separating descriptions, exact predictors specialized to those descriptions have polynomial-size circuits.
- For every polynomial-size verifier circuit sequence $V_m(x,w)$ having at most one accepting $w$ for each $x$, the language $\{x:\exists w,\ V_{|x|}(x,w)=1\}$ has polynomial-size circuits.

The same two constructions prove the equivalence by hardwiring the description in the first direction and using the visible address in the other. The polynomial bound may depend on the sequence. This formulation avoids any assumption about how unambiguity behaves on unused advice strings.

**Consequence for the research strategy.** A hard polynomial-time generated family satisfying (S) at every length would witness $\mathrm P\ne\mathrm{UP}$ and therefore $\mathrm P\ne\mathrm{NP}$. Conversely, the construction transfers such a separation to some designed family. Thus asking for hardness on one explicitly generated separating family imposes an unambiguity requirement. A general separation of P from NP would not by itself provide the missing proof here.

## 7. Lower bounds after the order is fixed

In both examples below the entire description, including all swaps, may be compiled into the algorithm in advance. Even preprocessing of unbounded duration is allowed when choosing a branching program of the stated size. The input is the observation. In the tests that transfer the lower bounds, each varying quotient depends on just one external bit. Queries of one whole quotient can therefore be simulated by at most one query of an external bit. The same holds for a single bit of an ordinary per-coordinate encoding.

These transfers of classical lower bounds concern designed systems. Both underlying Boolean functions have polynomial-size circuits. Section 8 treats independently sampled rows separately.

### 7.1. A fixed bit with nearly quadratic branching-program size

Let $m=2^\ell$, $q_0=2^{\lfloor\log_2(m/\ell)\rfloor}$. An indirect storage access input consists of an address $i\in[q_0]$, $q_0$ secondary addresses $a_j$ of $\ell$ bits each, and a data table of $m$ bits. Return the bit at $a_i$. The input has $\Theta(m)$ bits. A circuit of size $O(m)$ selects the address and then the bit with binary multiplexers.

Use that circuit as a deterministic computation in the construction. Require its gate equalities, allow both output values, and designate its result as $o$. There are no guessed witness bits. Every external input $x$ has exactly one consistent gate assignment. Section 4 gives a fixed separating system with $n=\Theta(m)$ hidden letters and an active target $y(x)$ for every $x$.

Here is the subfunction argument, following [Nečiporuk's method as presented by Beame, Grosshans, McKenzie and Segoufin](https://arxiv.org/abs/1608.01932).

**Deterministic branching programs.** Specialize to the test inputs $y(x)$ and bypass constant queries. Let $s_j$ count nodes testing bits of $a_j$ in the resulting acyclic binary program. On fixing all other inputs, bypass every node outside this block. Only the starting node and the two destinations of each remaining node need be specified. The surviving node labels are fixed by the original program. There are at most $(s_j+2)^{2s_j+1}$ descriptions. Setting $i=j$ and varying the data table gives all $2^m$ Boolean functions of the address bits. Therefore $s_j=\Omega(m/\log m)$, and summing disjoint node counts gives

$$
\text{number of nodes}=\Omega(n^2/\log^2 n). \tag{5}
$$

The result permits adaptive queries, merging paths and arbitrary rereads. Size counts nodes across the whole program. A path through indirect storage access can be short.

**Binary formulas over a fixed finite alphabet.** In a formula let $l_j$ count leaf occurrences from the block $a_j$. The tree spanning those leaves and the root is fixed. When the other inputs are fixed, paths with a single live child contract to unary maps on a constant alphabet. There are $O(l_j)$ such paths and branch vertices and only constantly many labels per path. Thus at most $2^{O(l_j)}$ restricted functions occur. The same data tables force $l_j=\Omega(m)$ and a total of $\Omega(n^2/\log n)$ leaves. A binary tree needs one fewer internal gates than leaves after removal of unary gates. This proof specifically counts repeated occurrences.

**Shared-circuit control.** The same family admits linear-size Boolean circuits on the promised inputs. At $E=0$ read each visible bit from a distinguishing bit of its two known quotient encodings and evaluate the multiplexer circuit. At $E>0$ decode only $U_2,U_1$ from the penalty block and their own blocks. For $h=1$ the relevant integer arithmetic has $O(\log n)$ bits and costs $\operatorname{polylog}(n)$ gates by direct arithmetic and constant-size enumeration. Combine the two branches. Thus the formula lower bound cannot survive arbitrary circuit sharing for this example.

### 7.2. A small-space time bound for the fixed bit

This application uses the explicit Boolean function in [Beame, Saks, Sun and Vee, *Time-Space Trade-Off Lower Bounds for Randomized Computation*, Theorem 6.6 and Corollary 6.7](https://homes.cs.washington.edu/~beame/papers/randomts.pdf). With zero-based indices take $X\in\{0,1\}^m$, $Y\in\{0,1\}^{2m-1}$ and

$$
U(X,Y)=\sum_{0\le j<i<m}X_iX_jY_{i+j},
\qquad G_m(X,Y)=U(X,Y)\bmod 2.
$$

This is the strictly lower triangular Hankel quadratic form over $\mathbb F_2$. A direct gate-by-gate encoding of the displayed sum might use quadratically many hidden slots. The following encoding keeps $n=\Theta(m)$ by exploiting the large number of rows allowed in a block.

**One integer condition.** Give the $3m-1$ input bits visible positive slots. Introduce a hidden bit $o$ and the bits of a nonnegative integer $K'$ of length $\lceil\log_2(m^2+1)\rceil$. Require

$$
P=(U-o-2K')^2=0. \tag{6}
$$

For every input there is exactly one solution, $o=G_m(X,Y)$ and $K'=\lfloor U/2\rfloor$. Expand this integer polynomial and reduce powers of Boolean variables by idempotence. Its monomials have at most six distinct variables. Its coefficient absolute sum $B_1$ is $O(m^4)$ since the absolute sum before squaring is $O(m^2)$. Aggregation of repeated monomials can only decrease this bound.

**Encoding the monomials.** Use two slots per Boolean variable, carrying $(e,e)$ for true and $(c,d)$ for false, where $d=(1\,2\,3\,4\,5)$. The cyclic subgroups of $c,d$ have order five and trivial intersection. Require the two individual alphabet tests and membership of their padded product in $\{e,cd\}$. This enforces equality of the represented bits. Place the first slot of $o$ at index 2.

For a monomial of degree at most six, use first slots for up to three variables, then second slots for the remaining variables, then identity padding. Its value as a group product on well-formed words is $c^u d^v$ with $0\le u,v\le3$. It equals $e$ exactly when all the selected variables are true. This realizes the Boolean monomial as one indicator. Use the whole group as the accepted set for a constant 1.

**Protection against malformed words.** Let $P_{\mathrm{rows}}$ be the signed sum of these indicators with their integer coefficients. Let $H_0$ count calibration and alphabet or consistency failures. Use

$$
E=(B_1+1)H_0+P_{\mathrm{rows}}. \tag{7}
$$

On a malformed word $P_{\mathrm{rows}}\ge-B_1$, so $E\ge1$. On a well-formed word $E=P\ge0$. This proof of nonnegativity is essential because the individual coefficients need not be positive. The absolute weight $M$ in (2) is $O(m^5)$ as there are $O(m)$ format checks. With $h=6$ we may take $n=\Theta(m)$ and still have $M<b_0^6$. The block budget in Section 4 applies. Padded lists in this application have $k=1800$. The fixed architecture is independent of the bits $X,Y$. For each visible bit only its first slot is exposed. All remaining symbol slots are coded by (3).

**Transfer of the time bound.** Consider branching programs with time $T$ measured by path length and size at most $2^S$. A program for this bit on all promised observations gives a Boolean branching program for $G_m$ by the coordinate substitutions above. Each node that queries a quotient has at most two reachable responses on these inputs. This transformation increases neither time nor size. For any fixed $\epsilon>0$ in the regime $S\le n^{1-\epsilon}$, the exact case of the cited Theorem 6.6 therefore gives

$$
T=\Omega_\epsilon\left(n\sqrt{\frac{\log n}{\log\log n}}\right). \tag{8}
$$

For randomized programs with worst-case error bounded by any fixed constant less than $1/2$, the cited Corollary 6.7 gives, in the same regime,

$$
T=\Omega_\epsilon\left(\frac{n\sqrt{\log n}}{(\log\log n)^{3/2}}\right). \tag{9}
$$

Use a slightly smaller exponent gap in the cited theorem to absorb the fixed factor between $m$ and $n$. The external time-space theorems are used as published results. The new argument here is the transfer with linear hidden length. These are superlinear bounds in the number of hidden letters and in the number of independently varying input bits. The entire explicit host has $\Theta(n^{15})$ rows in this application, and the complete fixed-width binary encoding of $n$ quotients has $\Theta(n\log n)$ bits. Equations (8) and (9) do not assert superlinear time in those larger measures. They also leave polynomial time with unrestricted workspace open.

Both Section 7 constructions have a simple comparison with a free witness. One binary table on the two indicated hidden letters computes (1), even for an arbitrary compatible witness. All lower bounds concern producing that answer without the witness.


## 8. Back to the independent swap experiment

This section is **conditional on the analytic estimates** of [the swap experiment](swap-price.md), Sections 2–7. It is independent of the designed systems in Sections 3–7. The earlier order argument uses a single circuit accepting two indices. Here a separate specialized circuit is allowed for each ordered pair. There is a loss in the lower bound per circuit.

### 8.1. Statement

Use the original random parameters $100\le a\le C_0\log n$, $k=3(a-1)$, $m=n^a$, $1\le t\le m^{1/100}$, $L=n^4t^2$ and $N=nL$. For $i\ne j$ let $s_{ij}(D,r)$ be the minimum number of native binary gates computing

$$
y\longmapsto b(z_i z_j^{-1})
$$

on every valid active input. The ordered pair is fixed in the circuit description. Its indices are never given as inputs. Use fixed-alphabet gates with arbitrary binary tables, free wires and arbitrary fan-out.

**Conditional proposition.** Under the estimates below there is a constant $\kappa>0$ such that, with probability tending to one over the independent experiment, for every offset $r$ the fraction of ordered pairs satisfying

$$
s_{ij}(D,r)\ \ge\ \kappa\,\frac{N}{n\log n\log N} \tag{10}
$$

is at least $1/500-o(1)$. For any prescribed pair, in particular $(2,1)$, and any predetermined offset, the probability of (10) is at least $1/500-o(1)$. This last assertion is a constant-probability statement. It does not imply high probability for the specified pair.

### 8.2. The exact hypotheses used

For any prescribed ordered tuple of 60 distinct reference indices $a_g$, one for each $g\in G$, use the manuscript's probe array of $T=\lfloor c_0 L/\ln n\rfloor$ words, with $u=\lfloor T/2\rfloor$. Each probe has $z_{a_g}=g$. On a set $F$ of at least $0.72n$ other indices the letters are mutually independent uniform, across probes as well as indices. Other probe roles are assigned as in the manuscript. The array is independent of the host and signs. The conclusions used are the following, with a common good event of probability $1-o(1)$.

- The system has ratio separation. At each offset there are at least $u$ active probes.
- For each subset $J$ of $u$ probes, the number of quotient matrices needing consideration on the energy event, for a given offset, is bounded by
  $$
  \left(\frac{1.07\sqrt{2\pi \mathrm e L}}{2W}\right)^{nu}.
  $$
  The covering list is independent of the hidden free letters.
- Conditional on the reference background and probe array, whenever their concentration event holds, for every such $J$ the probability over the signs of one specified matrix is at most
  $$
  \left(\mathrm e^{0.01}\frac{2.04W}{\sqrt{2\pi v L}}\right)^{nu},
  \qquad v=1/80.
  $$

Here $\mathrm e$ denotes Euler's number. The last two displays are the swap estimates (8) and (7). No uniform event over all reference tuples is assumed. The proof below conditions in the same order as the source, with one new erasure allowance. There is no separate verification here of the high-dimensional Fourier estimate.

### 8.3. A different code, on one unchanged system

For $x\in G$ put $R(x)_g=b(xg^{-1})$. Each unordered pair of positions is compared six times, since $A_5$ acts transitively on ordered pairs of distinct positions with stabilizer of size three. The relative orderings defined by two distinct even permutations differ by a nonzero even inversion number. At least two comparisons of unordered pairs change, and two are achievable by a three-cycle. Hence $R$ has minimum distance 12. Eleven erased coordinates are harmless if the other answers are exact.

This is a right-translation code. No conjugated table, renamed host or new input vector is needed. On the chosen probes, the answers for $(i,a_g)$ give exactly $R(z_i)_g$.

### 8.4. Counting a bank of separately chosen circuits

Let $s=\lfloor\kappa N/(n\log n\log N)\rfloor$. A gate description for one output of size at most $s$ takes at most $C_G(s+1)\log_2 N$ bits for sufficiently large $n$. The allowed inputs have $O(n\log L)$ symbols and the alphabet is fixed. Include a flag for an unavailable circuit. A bank of at most $60n$ such descriptions can be specified in at most $0.1nu$ bits by taking $\kappa$ small enough, since $u=\Theta(L/\log n)$. The entire bank can be chosen after all signs are known.

Suppose fewer than $0.12n$ pairs from $F$ to these references require more than $s$ gates. Keep a correct circuit for each cheap pair and mark the others unavailable. Fewer than $0.01n$ rows have at least twelve erasures. For **one fixed bank and one fixed quotient matrix**, the code recovers at least $0.71n$ prescribed free letters on each active probe in $J$. The set of recoverable rows is fixed by the flags. If any surviving answers are inconsistent, this cannot be a successful bank. The probability of the prescriptions on the random probe letters is at most $60^{-0.71nu}$.

Condition first on probe letters satisfying those prescriptions, then use the sign bound for the specified matrix on the concentration event. This multiplication does not assume independence of the true observation and the probe letters. Union over descriptions, matrices, subsets and offsets gives at most

$$
(n+1)2^{T+0.1nu}\,60^{-0.71nu}
\left(1.02\cdot1.07\cdot\mathrm e^{0.01}\sqrt{80\mathrm e}\right)^{nu}. \tag{11}
$$

The natural-log margin per $nu$ is

$$
0.71\ln60-\ln(1.02\cdot1.07\sqrt{80\mathrm e})-0.01-0.1\ln2
=0.04919533\ldots>0 .
$$

Since $T+\log(n+1)=o(nu)$, (11) tends to zero. Add the common exceptional probability once. For the prescribed tuple, with high probability every offset has at least $0.12n$ hard directed pairs ending in that tuple, even if the first index is allowed to be any nonreference vertex.

Now average over an independently uniform ordered reference tuple. Exchangeability makes the preceding failure probability $o(1)$ for the random tuple. By Markov's inequality, with high probability over $D$, the fraction of failing tuples is $o(1)$, counting a tuple as failing if it fails at *some* offset. If $H_r$ is the total number of hard ordered pairs at offset $r$, the expected number ending in a tuple and starting outside it is

$$
H_r\frac{60(n-60)}{n(n-1)}\ \ge\ (1-o(1))\,0.12n .
$$

This proves the density in (10). A final use of exchangeability gives the asserted probability for $(2,1)$. The bank has a separate circuit description for each retained answer, and this is why the scale loses a factor $n$. The argument charges description length. It supplies no time lower bound for a machine with free access to the signs.

## 9. What this changes for a P versus NP attack

The most useful distinction is between a varying promise, a guaranteed family, and a total existential question.

| If one proves the following | The conclusion is |
|---|---|
| No uniform polynomial-time bit algorithm for all separating rounded descriptions | $\mathrm P\ne\mathrm{NP}$, because the total existential language is in NP |
| A hard polynomial-time generated family of separating descriptions | $\mathrm P\ne\mathrm{UP}$ and hence $\mathrm P\ne\mathrm{NP}$ |
| No polynomial circuit bound when the entire varying description is an input | $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ by (4) |
| Merely the NP-completeness or coNP-completeness in Section 5 | No separation of complexity classes |
| The bounds in Sections 7 or 8 | Lower bounds only in their respective models |

In particular, making isolation deterministic would give a deterministic implication from a fast varying-description predictor to a SAT algorithm. It would still leave the task of ruling out that predictor. A lower bound against all algorithms cannot be inferred by reversing a reduction.

**Concrete next test for the independent ensemble.** For a fixed ordered pair, let $X_D$ be the indicator that it needs more than $s$ gates at a chosen offset. Section 8 supplies a lower bound on its mean over the random host. To obtain high probability one needs a reason why easy pairs cannot be concentrated on a subset of the hidden indices. Exchangeability alone cannot supply it. For example, a permutation-invariant random graph can be a clique on a uniformly chosen fixed fraction of the vertices and have no other edges. It has positive density and a specified pair still misses the clique with constant probability. A useful next lemma would exploit the actual product and rounding equations to transfer a cheap circuit at one pair to enough other pairs on the *same* description. Changing all the tables, as in Section 2, does not accomplish that.

A second question is whether an average-case, limited-space lower bound can be derived directly for the independent host without inserting a Boolean verifier. The explicit systems of Section 7 show that computational work can survive after the order is known. They do not establish that a typical Kernel R host forces that work.

## Sources and proof dependencies

- *Kernel R — English research dossier*, [notes 01, 05, 08 and 09](README.md). The distinctions between verification, search, promise inputs and circuit specialization follow the problems set out there.
- [What row order costs a binary inverter](swap-price.md), 12 December 2026. Sections 1–2 give the rounded model. Its equations (7) and (8) and the probe events are assumptions only in Section 8 of this note.
- [Kernel-R-Unforgeable-Learning, research draft, §5](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/63f51208eb159e5841681ace4d7bd3bc97cd8050/PAPER.md). The draft's local code uses a different word involving an erased output and a local change. The two codes in this note are defined and tested separately.
- L. G. Valiant and V. V. Vazirani, [NP is as easy as detecting unique solutions](https://doi.org/10.1016/0304-3975(86)90135-0), *Theoretical Computer Science* 47 (1986), 85–93. Section 5 includes the isolation argument needed here.
- P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, [Nondeterminism and an abstract formulation of Nečiporuk's lower bound method](https://arxiv.org/abs/1608.01932). Section 7.1 gives the particular restriction counts directly.
- P. Beame, M. Saks, X. Sun and E. Vee, [Time-Space Trade-Off Lower Bounds for Randomized Computation](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), *Journal of the ACM* 50 (2003), 154–195, Theorem 6.6 and Corollary 6.7. Section 7.2 relies on these theorems.

## Appendix A. Reproducible finite checks

Run [`check_one_fixed_bit.py`](checks/check_one_fixed_bit.py) with assertions enabled. It uses only the standard library. The small rounding tests exercise the arithmetic lemma for every offset at a reduced modulus. They do not instantiate full hosts with $n^5t^2$ rows. The large parameters are tested with exact integer multiplicities. The script checks local identities, all Boolean assignments of the worked example using compressed block sums, and sampled malformed words. It never needs to write out the repeated physical rows. The asymptotic statements and the reductions require the paper arguments above.

The observed output on Python 3.12 was

```text
Conjugation: 60 18 10 depth 6
Calibration, switch, clauses and monomials: OK
Balanced tables and paired offsets: 22140 offset cases
Toy solution counts (0, 1, 2 possible): OK
Hankel inputs: 2336
Right translations: 12 counting margin: 0.04919533
Full compressed example: [1, 2, 0, 1] and 20 off-format words
```
