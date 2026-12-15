# Three arithmetic phases

**Nicolas Breuillaud** · [Arithmetic time–space bounds](README.md)

We verify [estimate (5)](translations.md#4-a-sufficient-condition-and-its-cost) for three sign functions. Fix an even $d\ge 2$ as $n$ tends to infinity. Write $M=\binom nb$ with $1\le b=o(n)$. The directions are independent random variables with point masses at most $1/M$. The third example also uses their sparsity in binary notation.

## 1. A power map with an elementary proof

Identify $V$ with $K=\mathbb F_{2^n}$ in any binary basis. Write $\mathrm{Tr}$ for the absolute trace and fix $\lambda\in K^\times$. Put

$$
 F(x)=(-1)^{\mathrm{Tr}(\lambda x^{2^{d+1}-1})}.
$$

This phase uses no coefficient words in the input. For two families, $d=4$ and the exponent is $31$. We prove

$$
 \mathbb E_h |C_F(h)|\le (2^{d-1}-1+2^{2d})/M .
\tag{7}
$$

The polynomial inside the trace is $\lambda\prod_{i=0}^d x^{2^i}$, a product of binary linear maps times a scalar. Its $(d+1)$-fold additive difference on directions $v_1,\ldots,v_{d+1}$ equals

$$
 \lambda\det\left(v_j^{2^i}\right)_{0\le i\le d,\ 1\le j\le d+1}.
$$

Indeed each surviving term uses all directions once, and in characteristic two the permanent equals the determinant. The $d$-fold difference after taking trace is affine linear in $x$. Its average sign is zero whenever its linear part is nonzero.

Expose $h_1,\ldots,h_{d-1}$. They are linearly dependent with probability at most $(2^{d-1}-1)/M$. Otherwise insert $v,z$ as the last two columns. The traced determinant becomes

$$
 B(v,z)=\mathrm{Tr}\left(\sum_{i\ne j} c_{ij}v^{2^i}z^{2^j}\right).
$$

The coefficient $c_{d,0}$ is $\lambda$ times the square of the Moore determinant on the first $d-1$ directions. It is nonzero. A singular minor with rows of powers $1,2,\ldots,2^{d-2}$ would give a nonzero binary linearized polynomial of ordinary degree at most $2^{d-2}$ vanishing on a span of size $2^{d-1}$.

Trace invariance under Frobenius and nondegeneracy of the trace pairing show that $B(v,\cdot)=0$ exactly when

$$
 \sum_{i\ne j}(c_{ij}v^{2^i})^{2^{n-j}}=0.
$$

Raising to the power $2^d$ and using $a^{2^n}=a$ gives the ordinary polynomial equation

$$
 \sum_{i\ne j} c_{ij}^{2^{d-j}} v^{2^{i+d-j}}=0.
$$

Only $(i,j)=(d,0)$ reaches degree $2^{2d}$. Hence the radical has at most $2^{2d}$ elements. The last direction $v=h_d$ hits it with probability at most $2^{2d}/M$. Outside it, the linear part $z\mapsto B(h_d,z)$ gives exact cancellation. This proves (7). For $n>2d$ the same argument gives algebraic degree exactly $d+1$.

## 2. Every nonzero linear output bit of field inversion

Define $0^{-1}=0$ and take

$$
 F(x)=(-1)^{\mathrm{Tr}(\lambda x^{-1})},\qquad \lambda\ne0.
$$

Every nonzero binary linear functional on the output has this form, by trace duality. The same inverse permutation works for every fixed $d$.

With probability at least $1-(2^d-1)/M$ the $d$ directions are linearly independent. On that event their span $H$ has $D=2^d$ distinct points. For $x\notin H$ the product in $C_F(h)$ is the canonical additive character evaluated on

$$
 R(x)=\sum_{a\in H}\frac{\lambda}{x+a}.
$$

Its $D$ poles are simple, with no pole at infinity. A function $g^2-g+c$ can have only even pole orders. In the notation of [Cochrane and Pinner, equations (1.7) and (1.9)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2) we have $M_{\rm CP}=0$ and $L_{\rm CP}=2D$. Their bound off the poles is $(2D-1)2^{n/2}$. The convention at zero costs at most $D$ additional summands. Thus

$$
 \mathbb E_h |C_F(h)|\le (D-1)/M+(2D-1)2^{-n/2}+D2^{-n}.
\tag{8}
$$

Sections 1 and 2 allow different binary bases for the different families of cylinders. They use only the atom bound on each direction. For a uniform polynomial-time family, construct an irreducible polynomial of degree $n$ over $\mathbb F_2$ by [Shoup's algorithm](https://www.shoup.net/papers/detirred.pdf), use its polynomial basis and take $\lambda=1$. Field arithmetic and trace then take deterministic polynomial time.

## 3. Quadratic residuosity in ordinary binary notation

Let $p$ be any public prime with $2^n<p<2^{n+1}$ and $0\le a\le p-2^n$. Identify each bit vector $x$ with its ordinary integer $[x]\in[0,2^n)$. Let $F(x)$ be the Legendre symbol of $a+[x]$ modulo $p$, assigning sign $+1$ at zero. This convention tests whether the argument is a square, including zero. The choice $a=1$ avoids zero entirely.

Here each $h_j$ is an XOR of two weight-$b$ masks in the binary digits, up to permutations of the digit indices. We prove

$$
 \mathbb E_h |C_F(h)|\le (2^d-1)/M+2^{-n/2+o(n)}.
\tag{9}
$$

Again take independent directions in the linear algebra sense, so their $D=2^d$ subset sums are distinct. Their supports have union $U$ of size $t\le 2db=o(n)$. Partition the integers in $[0,2^n)$ according to the bits on $U$. On each cell $E$ and for every subset sum $v$,

$$
 [x+v]=[x]+c_v,\qquad
 c_v=\sum_{i\in\mathrm{supp}(v)}(1-2x_i)2^i
$$

with the low bit indexed by zero. The integer $c_v$ is fixed on $E$. All $c_v$ are distinct modulo $p$, since for any one $x$ in this cell the shifted integers are distinct and in $[0,2^n)$. The signs on the cell multiply to the quadratic character of the squarefree polynomial $G_E(X)=\prod_v(X+a+c_v)$, with at most $D$ exceptional terms for the zero convention.

For every additive frequency $r$ the complete sum of the quadratic character of $G_E(X)$ times $\exp(2\pi i r X/p)$ has modulus at most $D\sqrt p$ by [the mixed Weil bound, equation (1.3)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=1). At zero frequency the ordinary multiplicative bound is $(D-1)\sqrt p$. Fourier expansion of the cell indicator in $\mathbb Z/p$ therefore bounds the absolute contribution of each cell by

$$
 D\sqrt p\,\|\widehat{{\bf1}_E}\|_1+D .
$$

Here Fourier coefficients use normalized counting measure and their absolute values are summed without normalization.

### The cost of fixing sparse digits

We give the dependence on the number of fixed digits explicitly. Write $Q=2^n$. First work modulo $Q$. For $r$ uniform modulo $Q$ the product formula for the transform gives

$$
 \|\widehat{{\bf1}_E}\|_1
 =\mathbb E_r\prod_{\substack{1\le j\le n\\ n-j\notin U}}
       |1+\exp(2\pi i r/2^j)|.
$$

Fixed positions contribute phases of modulus one. Group the other indices $j$ into consecutive runs of lengths $\ell_1,\ldots,\ell_v$, with $v\le t+1$. For the highest run $j=c+1,\ldots,c+\ell$, condition on the low $c$ bits of $r$. Its product is the absolute geometric sum of length $L=2^\ell$ at angle $2\pi(z+\theta)/L$, with $z$ uniform in $[0,L)$ and $0\le\theta<1$ fixed by the low bits. Writing $\|u\|$ for distance to the nearest integer, the geometric sum at $2\pi u$ is bounded by $\min(L,1/(2\|u\|))$, with the value $L$ at integral $u$. Summing in order of distance from an integer gives conditional mean at most $C(1+\ell)$ for an absolute constant $C$. All lower runs are measurable in the conditioned bits. Iterate from high to low to obtain

$$
 \|\widehat{{\bf1}_E}\|_1\le\prod_{j=1}^v C(1+\ell_j)
 \le [C(1+n/(t+1))]^{t+1}=2^{o(n)}.
$$

The second inequality pads by empty runs and uses the arithmetic–geometric mean inequality. To transfer to modulus $p$, expand on $[0,Q)$ in the $Q$ Fourier modes. Each mode extended by zero to $[0,p)$ has Fourier norm $O(1+\log p)$ by the same geometric-sum estimate on the shifted frequency grid of spacing $1/p$, using $Q<p$. The triangle inequality proves the required $2^{o(n)}$ bound modulo $p$. Summing over $2^t$ cells and dividing by $Q$ proves (9).

### Uniform residues

The [ordinary branching-program conclusion](programs.md) also holds when the input is the usual $(n+1)$-bit encoding of a uniform residue in $[0,p)$. Partition this interval by the first bit at which the input is smaller than $p$, starting at the most significant end. There is at most one block of each length $2^j$. The blocks with $j<n-\lceil\sqrt n\rceil$ have combined probability $o(1)$. In each remaining block give the fixed prefix to the program for free and apply the proof above to the $j$ low bits. The offset is the integer contributed by the prefix. The only use of $p<2^{n+1}$ in the cancellation estimate is the final bound after dividing by $2^n$. In the restricted block it becomes $\sqrt p\,2^{-j+o(j)}=2^{-j/2+o(j)}$, uniformly for these $j$. Also $j\log(j/S)=(1-o(1))n\log(n/S)$ for $S=o(n)$. An advantage bounded away from zero would thus contradict Theorem 2 on some retained block. Excluding the residue zero changes success by at most $1/p$.

The prime is a public parameter. The theorem is uniform in its value and does not require an algorithm to select a prime of each length. It concerns a prime modulus and one decision bit.

## AI disclosure and verification

[Kernel R project statement](../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to this supplement.** ChatGPT (OpenAI) developed the mathematical arguments, drafted the text, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and do not certify the asymptotic bounds.
