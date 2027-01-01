# How hard is it to switch a Kernel R opening?

**Nicolas Breuillaud** · Research note for review · 14 December 2026

This companion to [Appendix B.2](../binary.tex) investigates whether changing the pin can require hard inversion even given every bit of the source opening. The [cycle note](cycle-inversion.md) uses the reduction below to exclude one family of candidates. See the [program](quadratic_switch.py) and [expected results](quadratic-results.txt).

## Findings

**For square branches, the conversion problem is equivalent to inverting arbitrary binary quadratic permutations.** The reduction from inversion uses one call, preserves the success probability on uniform instances exactly and works in either direction. It uses only the Kernel R row $a+b+c+uv$ on five distinct positions. It also works with a specified extension to $2N$ rows.

Three additional results clarify the scope.

- Some explicit hosts make one bit of the opposite opening P-complete in the worst case, by adapting Håstad's construction. These hosts still admit a polynomial-time switch.
- There is a polynomial-time algorithm on a precisely defined class of decomposable hosts. Yet an explicit bounded-incidence family needs a linear-size block under **every affine block triangularisation of a fixed branch** and still switches in linear time.
- A seven-position example rules out universal linear compression of rectangular instances to square ones. This obstruction also holds for infinitely many simple hosts with $2N$ rows.

The general polynomial-time question remains open in this derivation. In particular it establishes no one-way permutation, worst-case separation or cryptographic parameter recommendation.

## 1. Two computational problems

All arithmetic is over $\mathbb F_2$. A simple host has $N$ positions and distinct unordered supports of size five, ordered within each row. Each row emits $P_5(a,b,c,u,v)=a+b+c+uv$. A bit $z$ is pinned. Each of the remaining $N-1$ bits is independent and uniform. Denote the two restricted maps by $F_0,F_1$.

Assume that both maps are injective and have the same image. Their uniform output laws then coincide. Given the host, a source pin $b$ and **every source bit** $s$, switching means returning $s'$ such that

```math
F_{1-b}(s')=F_b(s).
```

A square instance has $N-1$ output bits, so both maps are permutations. The other problem takes a quadratic permutation $Q$ of $d$ bits in square-free algebraic normal form and a target $y$, and asks for $Q^{-1}(y)$. Quadratic here means degree at most two. The promises are part of the problems. No recognition algorithm for arbitrary proposed permutations is assumed.

**Easy direction.** For a square host evaluate $F_b(s)$ and invert $F_{1-b}$. Its coefficients are read directly from the rows. A uniform source gives a uniform target. The same direction applies when a specified subset of rows already forms two square permutations and the full maps have the same image.

**Other direction.** Sections 2–3 give a uniform compiler for *any* $Q$. Remove its constant vector by replacing $Q(x)$ with $Q(x)+Q(0)$ and $y$ with $y+Q(0)$. Write $m_i$ for the number of terms in coordinate $i$ after this change, $M=\sum_i m_i$ and $M_1$ for the total number of linear terms. Each $m_i$ is positive. Put

```math
L=\max(5d+M+M_1,\ 7+d+M),\qquad N=6+2L+d+M.
```

The construction uses $O(d+M)$ indexed rows and variables. Every supplied permutation may first be translated to fix zero. If a data position occurs in at most $D$ terms counted across outputs, the maximum incidence is at most $\max(15,D)$. The unrestricted equivalence permits growing $D$. Output locality is always five.

## 2. A source of independent bits which all change with the pin

Use a pin $z$, initial bits $q_1,\ldots,q_5$ and bits $t_i,w_i$ for $1\le i\le L$. These form the control part of the host. Put $w_{-1}=z$, $w_0=q_5$ and $t_0=q_2$. Begin with

```math
\begin{aligned}
 f&=z+q_1+q_2+q_3q_4,& g&=z+q_1+q_3+q_4q_5,\\
 h&=z+q_2+q_4+q_3q_5,& j&=q_1+q_2+q_3+q_4q_5,\\
 k&=q_1+q_4+q_5+zq_2 .
\end{aligned}
```

For a fixed pin the five outputs recover all five free bits. Set $b=z+g+j$, $A=f+z+b$, $B=g+z$, $C=h+z+b$, $D=k+zb$, $r=B+D+C$. Direct substitution gives

```math
q_2=b,\quad q_5=A+D+C+Cr,\quad q_3=r+(1+C)q_5,\quad
q_4=C+q_3q_5,\quad q_1=D+q_4+q_5.
```

Write $E_i(r)=w_i+w_{i-2}+t_r+t_iw_{i-1}$. In increasing order append $U_i,V_i$ with

```math
U_1=t_1+q_1+q_2+q_3q_4,\qquad
U_i=E_{i-1}(i)\ (i\ge2),\qquad V_i=E_i(i-1).
```

Each new row introduces one fresh bit linearly. This control map at fixed pin is bijective. Moreover

```math
z+t_0=g+j,\qquad z+t_1=f+U_1,\qquad t_{i-2}+t_i=V_{i-1}+U_i\ (i\ge2).
```

Consequently **every $t_i$ flips on switching**. In the actual source the positive-index $t_i$ are independent fair bits. That independence is crucial to the average-case statement.

## 3. Encoding an inversion problem

Add data bits $x_1,\ldots,x_d$. For each coordinate $i$ use a separate path with $m_i$ fresh internal bits $r_1,\ldots,r_{m_i}$. Subscripts identifying the coordinate are suppressed locally. Allocate distinct positive-index $t$ positions for the roles $A,B,C,D,E$ in this path. All such allocations in this section are disjoint, including across paths. These letters now denote bits. Set $r_0=A$ and $r_{m_i+1}=B$.

The $m_i+1$ rows on the path are

```math
Z_j=r_j+r_{j+1}+\xi_j,\qquad 0\le j\le m_i,
```

with $\xi_0=E+CD$. For each term $j\ge1$ choose additional unused $t$ positions as follows.

| Term of $Q_i$ | $\xi_j$ | Extra positions |
|---|---|---:|
| $x_a$ | $x_a+P_jR_j$ | 2 |
| $x_ax_b$, $a\ne b$ | $H_j+x_ax_b$ | 1 |

Every displayed row is exactly $P_5$. All paths together require $5d+M+M_1$ allocated positions. Their endpoint bits and internal bits telescope, leaving

```math
\sum_j Z_j=Q_i(x)+g_i(t),\qquad
g_i(t)=A+B+E+CD+\sum_{\text{linear }j}P_jR_j+\sum_{\text{quadratic }j}H_j.
```

**Permutation at each pin.** First recover the control bits. Summing each path gives the corresponding coordinate of $Q(x)$. By bijectivity there is exactly one $x$. The first $m_i$ path rows recover the internal bits successively, and the final row holds by the sum. There are $5+2L+d+M=N-1$ base rows. Every base word therefore has exactly one opening per pin.

**Exact switch equation.** Write $x'$ for the data in the other opening. As $t'=t+\mathbf 1$,

```math
\boxed{Q(x')=Q(x)+\Delta(t)},\qquad
\Delta_i(t)=C+D+(m_i\bmod 2)+\sum_{\text{linear }j}(P_j+R_j).
```

Indeed $A+B+E$ changes by one, $CD$ changes by $1+C+D$, each linear-term mask changes by $1+P_j+R_j$, and each $H_j$ changes by one. In particular each component of $\Delta$ has a **private control $C_i$** with coefficient one, absent from every other component.

**Reduction from inversion.** Given any target $y$, draw all free source bits except the $d$ private controls. Solve the $d$ separate linear equations $Q(x)+\Delta(t)=y$ for those controls. Give this complete source to a switcher and return the data from its answer. Verify the answer if needed. For a fixed $y$ this samples the source conditioned on that target. For a uniform $y$ the source is exactly uniform, because the change of coordinates

```math
(\text{other source bits},C_1,\ldots,C_d)
\longleftrightarrow(\text{other source bits},y)
```

is a bijection. Thus there is no success-probability loss, even when the switcher sees the whole source. For worst-case exact inversion the other source bits can instead all be fixed to zero. Conversely, from any source compute $y=Q(x)+\Delta(t)$, invert $Q$ once and finish by the recurrences. This direction also maps a uniform source to a uniform target. With indexed rows and unit-cost access to individual bits, sampling, evaluation and reconstruction take $O(N)$ operations apart from the oracle call.

**Simplicity and the doubled version.** Write $[i+a]_L=1+((i-1+a)\bmod L)$. Add $E_i([i+2]_L)$ and $E_i([i+3]_L)$ for all $i$, and $E_i([i+4]_L)$ for the first $7+d+M$ indices. These $N+1$ rows give $2N$ outputs. Each is $V_i$ plus a sum of two $t$ bits, a linear function of the base word. They preserve the switch exactly. The doubled law is uniform on a common $(N-1)$-dimensional linear subspace. This extension supplies no pseudorandomness claim.

The control row supports are distinguished by their three successive $w$ positions and their two $t$ positions, with offsets $-1,1,2,3,4$ where applicable. The initial core and $U_1$ are distinct and have no positive-index $w$. Each path row contains an internal path bit and at least one uniquely allocated control position. This also separates the two incident rows of an internal bit. No support repeats. A positive-index $w$ occurs in at most three groups of five rows. A positive-index $t$ occurs at most four times in the base control rows, six further times in the extension and at most once in the paths. Direct counting at the initial positions gives at most 14 occurrences. Path bits occur twice. The data incidence is exactly its term count.

**A useful boundary.** If the promised quadratic permutation family resists inversion on uniform images in polynomial time, the compiled family resists switching from either pin even with the actual opening supplied. Conversely hard switching on square instances implies hard inversion of the corresponding opposite fixed-pin permutations. This is a conditional equivalence with polynomial size overhead. Hardness of unrestricted systems of quadratic equations would need a further reduction respecting the permutation promise.

## 4. A worst-case P-complete bit

For a fixed logspace-uniform family of circuits evaluating a P-complete problem, write each input or gate value as a wire. Use fan-in at most two and fan-out at most two, replacing large fan-out by binary trees of copies. These transformations and the indexing can be done in logspace. Håstad's [One-way permutations in NC⁰](https://people.kth.se/~johanh/onewaync0.pdf) uses the triangular map

```math
Q_i(x)=x_i\quad\text{at inputs},\qquad
Q_i(x)=x_i+f_i(x_{a_i},x_{b_i})\quad\text{at later gates}.
```

Every two-input Boolean function has degree at most two. The inverse on a target containing the input word and zeros at gate positions evaluates the circuit. As above, removing constants changes the target by the same known constants. The transformation of Section 3 with all nonprogrammed bits fixed to zero is a logspace reduction. In particular there is no need to evaluate the circuit inside the reduction. Each target bit only programs one control. The host can be generated by counting local terms and offsets using logspace. The count of terms containing a wire is bounded by a constant and the incidence bound 15 applies.

The language asking whether the designated output-wire bit in the opposite opening equals one is P-hard under logspace reductions for this family. Include the size index in unary and check the promised family format if needed. Forward evaluation of the triangular inverse and Section 3 give membership in P. This establishes P-completeness **in the worst case**. The chosen challenge targets can be very atypical. No average-case P-hardness follows from this argument.

## 5. A polynomial-time test for a useful decomposition

Fix one target branch $F$ with $p$ free input bits and $m$ output bits. It can be rectangular. For a linear input subspace $S$ write

```math
W_F(S)=\operatorname{span}\{F(a+s)+F(a):a\in\mathbb F_2^p,\ s\in S\}.
```

Injection gives $\dim W_F(S)\ge\dim S$ by counting on any coset. Call $S$ tight when equality holds. Then for **every** $a$,

```math
F(a+S)=F(a)+W_F(S).
```

This equality follows from the inclusion and equal finite cardinalities. It lets us split an inverse problem along tight subspaces.

**Finding all coordinate dependencies.** Write $F(x)=c+\sum_i l_ix_i+\sum_{i<j} b_{ij}x_ix_j$ with vector coefficients. Let $V_i$ be spanned by $l_i$ and all $b_{ij}$ incident with $i$. It equals $W_F(\langle e_i\rangle)$ by taking differences at zero and the unit vectors. For a coordinate set $J$, changing the bits one at a time gives $W_F(\mathbb F_2^J)=\sum_{i\in J}V_i$. The rank is at least $|J|$.

Select linearly independent representatives $v_i$ from the indicated generators of $V_i$. This is an instance of [Rado's independent transversal theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F01356CBECD75DDB09C199FBCF127380/S0008414X00042735a.pdf/div-class-title-transversal-theory-and-matroids-div.pdf). Here is a polynomial procedure. Add one index at a time. From the new index search breadth first. A generator in the existing span gives edges to all representatives in its expansion. A generator outside the span ends the search. If none is reachable, all generators of the reached indices lie in the span of their old representatives, of which there is one too few. This contradicts the rank inequality. On a shortest successful path replace each representative by the generator used at its index. The intermediate vectors have triangular coefficients on the displaced representatives with unit diagonal, because a jump to a later representative would shorten the path. The last vector is outside the old span. This proves independence after augmentation.

Complete the representatives to an output basis. Draw an arrow $i\to j$ if a generator of $V_i$ uses $v_j$. Draw an arrow to a separate marker if it uses any extra coordinate. A coordinate set is tight exactly when it is closed under outgoing arrows and avoids the marker. In fact its representatives already span $|J|$ dimensions, so any additional coordinate increases rank. For purposes of testing closure, a generator outside the full representative span can simply send an arrow to the marker.

**Solving in blocks.** Let $R$ be the vertices reaching the marker. Its complement $J$ is the largest tight coordinate set. Projecting the public word modulo $W_F(\mathbb F_2^J)$ gives an injective function of the $R$ bits alone. Otherwise two distinct input cosets would fill the same output coset. Enumerate the $R$ bits first. The remaining strongly connected components are solved in topological order, with a cause preceding its dependents. After each component the unsolved suffix is closed under outgoing arrows, hence tight. Equality modulo its output span is therefore a necessary and sufficient test for the enumerated prefix to extend to the target. For a valid target precisely one assignment to the next component passes.

If $w$ is the largest of $|R|$ and the remaining component sizes, the running time is $\operatorname{poly}(m,p)2^w$. For square permutations $R$ is empty. This gives a polynomial-time switch whenever $w=O(\log N)$ on the target branch. The method is a sufficient criterion. A large value of $w$ certifies no lower bound for unrestricted algorithms.

## 6. A linear-size block can coexist with linear-time conversion

Use the cyclic quadratic map $\chi$ in odd dimension $d\ge3$, with indices modulo $d$,

```math
Q_i(x)=x_i+(1+x_{i+1})x_{i+2}.
```

Its bijectivity is classical. See [Graner et al., On the bijectivity of the map χ](https://doi.org/10.1007/s12095-025-00786-7). For completeness let two preimages differ by $a$. Two consecutive zero differences force all differences to vanish by backward substitution. Otherwise, if $a_j=0$ then $a_{j-1}=a_{j+1}=1$. Comparing row $j-1$ forces $x_j=0$, and row $j-2$ now forces $a_{j-2}=0$. Propagation by steps of two on an odd cycle is impossible for a nonzero difference. If all differences are one, equality requires $x_{i+1}+x_{i+2}=1$ everywhere, also impossible. For inversion try the four values of two adjacent boundary bits, solve backwards and check the wraparound rows. This takes $O(d)$ time.

**Polar expansion.** Let $B_Q(v,h)=Q(v+h)+Q(v)+Q(h)+Q(0)$. For every nonzero proper linear subspace $U\subset\mathbb F_2^d$,

```math
\dim\operatorname{span} B_Q(U,\mathbb F_2^d)>\dim U.
```

To see this let $a_j$ now denote the restriction of coordinate $j$ as a linear functional on $U$ and $I=\{j:a_j\ne0\}$. For $v\in U$ we have

```math
B_Q(v,e_{j+1})=a_j(v)e_{j-1}+a_{j+2}(v)e_j.
```

For every $j\in I$ the span therefore contains $e_{j-1}$ if $a_j\ne a_{j+2}$, and $e_{j-1}+e_j$ otherwise. In the first case the two functionals are either independent or the second is zero. These $|I|$ vectors are independent unless the entire cycle consists of two-term vectors. Indeed a nonempty vanishing sum forces successive cancellation around the entire cycle. In the exceptional case all functionals agree by oddness, $\dim U=1$ and the vectors have rank $d-1>1$. In the independent case this proves the claim if $|I|>\dim U$. Otherwise $U$ is the full coordinate space on $I$. The polar vectors then include both $e_{j-1}$ and $e_{j-2}$ for every $j\in I$, giving more than $|I|$ directions since $I$ is nonempty and proper. For $U=\mathbb F_2^d$ the polar span is the whole space.

**Transferring this obstruction to the actual host.** At a fixed pin denote the compiled map by $G$. A projection $P$ summing the paths gives $PG=Q(x)+g(t)$. The control rows bijectively determine the control input at fixed pin. Let $S$ be any tight input subspace of $G$, including subspaces mixing data, path and control variables. Let $U$ be the projection of $S$ to the data, and let $D$ be the data projection of those vectors in $S$ whose control part is zero.

For $s\in S$ and an increment $h$ supported on data, the second difference $B_G(s,h)$ belongs to $W_G(S)$, vanishes on the control rows, and projects under $P$ to $B_Q(s_x,h_x)$. The same first two properties hold for every linear combination of these differences. By tightness each combination is realised as $G(a+s')+G(a)$ for some $s'\in S$ at a fixed base point $a$. Since the control outputs do not change, $s'$ has zero control part. Summing paths therefore gives the inclusion

```math
\operatorname{span} B_Q(U,\mathbb F_2^d)\subseteq Q(x+D)+Q(x).
```

The right side has cardinality $2^{\dim D}\le2^{\dim U}$. Polar expansion rules out every nonzero proper $U$. Thus the data projection of a tight subspace is either zero or all of $\mathbb F_2^d$.

An affine change of input and output basis followed by a square block-triangular representation with equally sized corresponding input and output blocks would give a nested chain of tight tail subspaces. Indeed varying a tail changes at most the matching number of output coordinates. At the first jump from zero data projection to full data projection, the dimension must increase by at least $d$. One block must contain at least $d$ variables. The same conclusion holds after the redundant linear doubling and any lossless linear compression of that doubled image back to dimension $N-1$.

Here $M=3d$, $M_1=2d$, $L=10d$, $N=24d+6$ and maximum incidence is at most 15. Every affine triangularisation therefore needs a block of size at least $(N-6)/24$. Nevertheless the four-boundary-choice algorithm followed by Section 3 switches in $O(N)$ time. This disproves the proposed shortcut from absence of small affine blocks to computational hardness.

## 7. A seven-position counterexample to linear compression

Pin position zero. Use these ordered rows, interpreted as triples of linear positions followed by the two product positions.

| Row | Linear | Product |
|---|---|---|
| 1 | 0, 1, 2 | 3, 4 |
| 2 | 3, 4, 5 | 0, 1 |
| 3 | 0, 4, 6 | 1, 5 |
| 4 | 0, 5, 6 | 3, 4 |
| 5 | 2, 5, 6 | 1, 4 |
| 6 | 2, 3, 6 | 0, 1 |
| 7 | 4, 5, 6 | 1, 3 |

Direct enumeration of the 128 assignments gives a common image $C\subset\mathbb F_2^7$ of size 64 with one opening per pin. The following table reports the difference count. To reproduce it, start two empty sets, insert the output of each assignment into the set indexed by its pin, compare them, then tabulate $u+v$ for all ordered pairs in the common set. The function `check_rectangular` implements this finite argument.

| Number of ordered pairs giving a particular difference | Number of such differences |
|---:|---:|
| 16 | 32 |
| 32 | 72 |
| 48 | 16 |
| 64 | 8 including zero |

Thus $C+C=\mathbb F_2^7$. Every linear map to six bits has a nonzero kernel vector. That vector is the difference of distinct words of $C$, so the projection collides. The same holds for affine compression. This says nothing against nonlinear compression or even easy switching. The small example itself can be handled by a table.

**Scaling.** Take the Section 2 control part of length $L=7+5k$. Use $k$ disjoint copies of the example, with $t_i$ as the pin of copy $i$ and six new positions per copy. At either main pin the image before padding is exactly

```math
\mathbb F_2^{5+2L}\times C^k.
```

Indeed the control rows determine all local pins, and each local image is independent of its pin. The map is injective at the main pin. There are $N=6+2L+6k$ positions and $N-1+k$ rows. The difference set is the entire $(N-1+k)$-bit space. Add all three offsets $2,3,4$ of Section 3 on the control part, giving exactly $2N$ rows. The padding is a linear function of the control outputs. Consequently no affine map on the doubled outputs with fewer than $N-1+k$ bits remains injective on the image. Maximum incidence is at most 15, with five occurrences of each reused local pin in its copy.

This rules out a blanket step from the rectangular question to the square one **by linear projection alone**. It leaves other reductions open.

## 8. Implications and checks

The structural question now has a precise benchmark. A polynomial-time solution for all square hosts would give polynomial-time inversion for every explicitly supplied binary quadratic permutation. To prove hardness of switching against general polynomial time via Section 3 one still needs hardness of the underlying permutation. Worst-case difficulty for a uniformly constructed family already has major consequences. The decision language asking whether a specified bit of the unique opposite opening is one lies in $\mathrm{UP}\cap\mathrm{coUP}$, because each answer has at most one verifying opening and one answer always does. If that class equalled P, all bits could be recovered in polynomial time. This argument uses a total uniform family and well-formed inputs, not an arbitrary unverified promise about a supplied host. See [Homan and Thakur](https://doi.org/10.1016/S0022-0000(03)00068-0) for the corresponding worst-case permutation context.

For cryptographic resistance one needs hardness on the actual distribution. Local encodings of functions have a substantial literature, including [Applebaum, Ishai and Kushilevitz](https://doi.org/10.1137/S0097539705446950). The construction here uses exact bijectivity and the prescribed predicate. A generic one-way function or a statistical encoding with small error does not by itself supply these hypotheses. There is no claim of priority for the reduction or the examples.

The [hidden-cycle result](cycle-inversion.md) extends the cyclic example in Section 6 to arbitrary linear parts compatible with bijectivity. The next concrete problem is whether every quadratic permutation admits a polynomial-time inversion method combining small subspace decompositions, conditioning a few bits and other algebraic operations. Section 6 shows why searching only for a large block misses the issue. No practical security is inferred from the absence of a particular algorithm.

### Reproduce

Run with Python 3.10 or later, without external packages and with assertions enabled.

~~~sh
python3 -I -B quadratic_switch.py
~~~

| Check | Coverage |
|---|---|
| Three-bit permutations fixing zero | All $7! = 5{,}040$ permutations, all eight data inputs, all eight targets and both pins, giving 645,120 cases with sampled auxiliary bits |
| Identity permutation on one bit | All 33,554,432 base words and 67,108,864 pinned openings of the 26-position, 52-row host |
| Nonlinear maps and circuits | 800 sampled cyclic switches and 100 sampled circuits on 48 wires |
| Polar expansion | All 29,596 nonzero proper subspaces across dimensions 3, 5 and 7 |
| Coordinate decomposition | Both pins and both output lengths at five odd dimensions |
| Rectangular obstruction | Exact difference histogram on seven positions and checks of the doubled supports for $1\le k\le128$ |

Every three-bit permutation is quadratic because each coordinate is balanced and therefore has zero cubic coefficient. The uniform challenge calculation in Section 3 is a proof for all dimensions. The finite checks exercise the implementation, with bit-slicing for the large enumerations. Small inverse tables in the tests supply expected answers. They are not a general inversion algorithm.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The proofs here have not been formalised in Lean.
