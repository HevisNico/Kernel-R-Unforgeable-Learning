# Kernel R · Wildcards under the promise and transfers at degree three

*Research note for review · 12 December 2026*

**Question.** In [What transfer width buys, §8](list-width.md), the examples attaining the worst coefficient have no feasible branch. Can a builder that owes correctness only on satisfiable inputs improve that coefficient?

**Results.** For the original indicator encoding write $\rho$ for the root in $(0,1)$ of

$$
 (1-\rho)^3=40\rho,\qquad \rho=0.02329337454\ldots .
$$

- Section 2 proposes a gap argument for the whole interval $1/52\le c<\rho$. A uniform polynomial builder of width $cN+o(N)$ for any fixed $0\le c<\rho$ on promised inputs would put SAT in P.
- Section 3 gives an unconditional polynomial construction of width at most $\rho N-\Omega(N^{2/3})$ for sufficiently large promised instances. It applies the [weighted response](simultaneous-gain.md) to both clause failures and wildcard costs.
- Section 4 changes the representation. A guarantee $O(N/\log N)$ on **all** systems of degree three would put SAT in P, even with the correct bit supplied. The constant in the big O can be arbitrarily large.

**Status.** The gap argument is for independent review. It allows arbitrary correlations between wildcards. The construction in §3 and the degree bounds in §4 are independent of that argument. Neither requires the [proposed reduction for local parity votes](gap-reduction.md). The results concern construction given the orientation. They leave P versus NP and prediction on random hosts open.

## 1. Which test must the list pass?

Use the [fixed supports of Branch transfers, §4](../branch-transfers.md). On every word with mark zero the output must have mark one. A failure of each target row requires an input failure in a fixed set of at most $w$ rows. The builder is total, deterministic and polynomial-time. It produces a polynomial-size circuit and owes correctness only when exactly the target branch is feasible. A single promised instance has width zero by printing a solution. Finding that circuit uniformly is the question.

Let $F$ be a nonempty E3-CNF on $n$ variables present, with $M$ clauses on three distinct variables each. Clauses may repeat. Use the original module without the bypass and odd cycle length $K\ge3$ given explicitly. There are $s=n+5M$ module rows and $L=2K$ guard rows, so $N=s+L$. The decomposition is public. The promise holds exactly when $F$ is satisfiable.

By [the list formula, equation (4)](list-width.md), the exact conditions on a list of $L$ entries are

$$
 D_x\le w \quad\text{for every variable }x,\qquad
 B_C\le5w \quad\text{for every clause }C. \tag{1}
$$

Here $D_x$ counts stars at $x$ and $B_C$ counts entries missing $C$. A star satisfies both signs. The point of counting $D_x$ separately is that a single failed indicator row can save many clauses.

For clarity, evaluate the circuit on one probe per guard row, each failing only that row. Every output row can fail on at most $w$ probes. Decode $11$ as a star and complete $00$ arbitrarily. This preserves every true literal. A star costs its indicator row and a remaining miss costs at least one of the five private rows. Conversely, rotate the error in each missed clause among its five rows. On an arbitrary input of mark zero, return the entry for the first failed guard row. The indices on which an output row fails form its fixed support. This proves both directions without requiring the builder to print its supports.

## 2. Why correlated wildcards cannot lower the coefficient by a constant

**List gap.** For every fixed $\delta>0$ there is a polynomial reduction from SAT to proper E3-CNF with the following properties.

- On YES inputs the formula is satisfiable.
- On NO inputs let $\mathcal D$ be any distribution on wildcard assignments. If $\Pr[x=*]\le p$ for every variable, some clause is missed with probability at least

$$
 \frac{(1-p)^3}{8}-\delta . \tag{2}
$$

Here $0\le p\le1$. The clause can depend on the distribution. It must work after averaging over the entire list. Independent wildcards of rate $p$ and independent fair bits elsewhere give exactly $(1-p)^3/8$ on every proper clause.

**How to use the gap.** Suppose a builder guarantees $c'N+o(N)$ for fixed $0\le c'<\rho$. Choose a rational $p$ strictly between $c'$ and $\rho$, then take $\delta$ so that (2) exceeds $5p$. Use $K=2s^2+1$. For large $s$ the promised width divided by $L$ is at most $p$. Repeat clauses to handle any finite size cutoff. Reject malformed circuits or wrong target marks. Read the list on the probes and check $D_x\le pL$ and $B_C\le5pL$ directly. On YES inputs (1) suffices. On NO inputs the uniform list index would contradict (2). The algorithm never checks a claimed support or assumes anything about the circuit off promise.

### 2.1 Questions shared by several tests

We use the perfect-completeness gap and Raz's parallel repetition theorem as stated in [Håstad, Theorems 2.24 and 2.26](https://people.kth.se/~johanh/optimalinap.pdf). The inner test follows his tests 3S and F3S in §6. The outer questions follow the multilayer construction of [Dinur, Guruswami, Khot and Regev, §4](https://www.cs.cmu.edu/~venkatg/pubs/papers/hypvc-sicomp.pdf). We give the details needed for partial tables and per-variable budgets.

Start with a formula satisfiable on YES inputs and missing a fraction at least $\beta>0$ under every assignment on NO inputs. We may assume three distinct variables per clause. Delete tautologies, simplify repetitions and extend short clauses by all choices of signs on fresh variables to reach length three. A missed clause costs at least one miss among at most eight copies. Adjust $\beta$ accordingly. An empty conjunction can be mapped directly to a single satisfiable clause.

Draw a uniform clause and a uniform position in it. One player sees the clause and returns one of its seven satisfying assignments. The other sees the variable and returns a bit. The answers must agree there. On NO inputs the value is at most $1-\beta/3$, since the variable player fixes an assignment. The value for winning $r$ independent coordinates together is at most $\lambda^r$ for some $\lambda<1$ independent of the formula size.

Draw $t-1$ independent blocks of $r$ such pairs. The question $V_i$ in layer $i$ contains the clauses of the first $i-1$ blocks and the variables of the remaining blocks. A vertex includes its layer index. Its label set $D_v$ is the product of the answer alphabets, with separate positions even for repeated questions.

For $i<j$ put $v=V_i,w=V_j$. Project a label of $w$ to one of $v$ by keeping all common positions and reading the requested bit in each changed position. Call the map $\pi$. Every bit extends to a satisfying local assignment, so $\pi$ is onto.

1. On YES inputs a solution gives consistent labels everywhere.
2. On NO inputs the projection game for **every** pair has value at most $\lambda^r$. Fix all draws outside one changed block. Winning the pair requires winning that block, and the remaining strategies are legal strategies in the repeated game.
3. Given $w$, the requested positions in changed coordinates are independent and uniform. Two different local answers remain distinct there with probability at least $1/3$. In common coordinates they remain distinct with probability one.

### 2.2 Three queries and one clause

At $v$ introduce one bit for each pair of opposite functions $\{f,-f\}$ from $D_v$ to $\{-1,+1\}$. The addresses $f,-f$ read opposite literals of this bit. Fix a wildcard word and let $A_v(f)$ be the indicator that the queried literal is false. At a wildcard both indicators vanish. If $a_v$ is the fraction of ordinary bits in the table then $\mathbb E_f A_v(f)=a_v/2$ for uniform $f$.

Draw an edge of the chosen pair as above and independent uniform addresses $f,g$ at $v,w$. Given $f,\pi$, draw independent signs $h_y$ for $y\in D_w$. When $f(\pi y)=+1$, set $h_y=-1$. Otherwise take $h_y=+1$ with probability $1-\eta$ and $-1$ with probability $\eta$, for $0<\eta\le1/4$. The clause is missed exactly when

$$
 A_v(f)A_w(g)A_w(gh)=1, \tag{3}
$$

with pointwise multiplication of signs. On YES inputs use consistent labels $x_v$ and set $A_v(f)=\mathbf 1[f(x_v)=+1]$. A false first literal forces opposite signs at $x_w$ in the other two queries.

Include all clauses of positive probability for all layer pairs, dropping $gh=\pm g$. To bound this collision probability choose one preimage per element of $D_v$. On these preimages the signs $h_y$ are independent and either sign has probability at most $3/4$. Since $|D_v|\ge2^r$ for $t\ge2$, the loss is at most $2(3/4)^{2^r}$. Distinct layers separate the first query from the other two. Fill any unused table bits by ordinary values. For fixed $t,r$ the tables have constant size in the input length and the test support is polynomially enumerable. The constants are large.

### 2.3 The contribution of a spectral set

Fix a word and an edge. Write $A=A_v,B=A_w$ and $\widehat B(S)=\mathbb E_g[B(g)\prod_{y\in S}g(y)]$ for $S\subseteq D_w$. Expand the last two factors in (3). Averaging over $g$ keeps only equal sets, giving

$$
 \mathbb E_{f,g,h}[A(f)B(g)B(gh)]
 =\sum_{S\subseteq D_w}\widehat B(S)^2\,\mathbb E_f[A(f)L_S(f)],
$$

$$
 L_S(f)=\prod_{y\in S}\kappa(f(\pi y)),\qquad
 \kappa(+1)=-1,\quad \kappa(-1)=1-2\eta.
$$

The empty set contributes $a_v a_w^2/8$. The total spectral mass is $\mathbb E B^2\le1$. We bound the negative contribution of the other sets without assuming an odd function on either table.

**Large sets.** A fiber of size $k\ge1$ contributes $(1+(1-2\eta)^k)/2\le1-\eta$ to $\mathbb E_f|L_S|$. Different occupied fibers use independent signs. This gives $(1-\eta)^{|\pi S|}$.

Condition on $w$, fixing $B$ and its spectral weights. For nonempty $S$, repeatedly choose a coordinate varying among the remaining labels, keep the largest class there and record a witness from a different class. Stop at a singleton. Each step retains at least a seventh, so there are at least $\log_7|S|$ steps on distinct coordinates. At each step the recorded witness differs after projection from the final survivor in that coordinate with probability at least $1/3$. These successes are conditionally independent. On success it also differs from every later witness, since they all belonged to the retained class. Thus the image size is at least one plus the number of successes. In particular

$$
 \mathbb E_{\pi\mid w}\mathbb E_f|L_S|
 \le (1-\eta/3)^{\log_7|S|}. \tag{4}
$$

The left question can depend on the projection. Bounding $A$ by one before taking this expectation is essential.

**Small sets.** For $k_x=|S\cap\pi^{-1}(x)|$,

$$
 \mathbb E_f L_S
 =\prod_{x\in\pi S}\frac{(-1)^{k_x}+(1-2\eta)^{k_x}}2
 \ge-\eta|S|.
$$

Even fibers give nonnegative factors. An odd fiber gives a factor of magnitude at most $\eta k_x$. For the centered part, $L_S$ depends only on the signs in $\pi S$ and has norm at most one. Orthogonality and Cauchy–Schwarz give

$$
 |\mathbb E_f[(A-\mathbb E A)L_S]|\le R_{v,\pi,S},\qquad
 R_{v,\pi,S}^2=\sum_{\varnothing\ne T\subseteq\pi S}\widehat A(T)^2 .
$$

On NO inputs, for any integer $H\ge1$,

$$
 \mathbb E_{v,w,\pi}\sum_{1\le |S|\le H}\widehat B(S)^2 R_{v,\pi,S}^2
 \le H\lambda^r. \tag{5}
$$

Indeed each player independently draws a nonempty spectral set of its own table with probabilities equal to squared coefficients, using any legal answer for the unused mass. In a drawn set answer with a uniform member. For each pair $T,S$ counted on the left, every member of $T$ has a preimage in $S$. Conditional success is at least $1/|S|\ge1/H$. The two strategies use only their own questions and private coins. The game value bounds their success, proving (5). With $R$ in place of $R^2$, Cauchy–Schwarz bounds the sum in expectation by $\sqrt{H\lambda^r}$.

### 2.4 Choosing the noise before seeing the list

Choose rational $\theta>0$ and $t\ge2$ with $5\theta+1/(4(t-1))<\delta$. Set $J=\lceil1/\theta\rceil$ and $H_0=1$. For $\ell=1,\ldots,J$ choose successively

$$
 0<\eta_\ell\le\min(1/4,\theta/H_{\ell-1}),\qquad
 H_\ell>H_{\ell-1},\qquad
 (1-\eta_\ell/3)^{\log_7 H_\ell}\le\theta.
$$

Rational noise rates and integer powers of seven suffice. Only now choose $r$ large enough that $\sqrt{H_J\lambda^r}$ and $2(3/4)^{2^r}$ are each at most $\theta$. Mix the scales uniformly in the analysis.

- For $1\le|S|\le H_{\ell-1}$ the mean costs at most $\theta$ in total and the centered part at most $\theta$ by (5).
- For $H_{\ell-1}<|S|<H_\ell$ discard the whole mass at cost at most $1/J$ after mixing. These bands are disjoint and the table is the same at every scale.
- For $|S|\ge H_\ell$ equation (4) costs at most $\theta$ after averaging over edges.
- Give repeated queries zero contribution, at cost at most $\theta$ without renormalizing.

For every pair the probability of a miss without collision is therefore at least $\mathbb E[a_v a_w^2]/8-5\theta$. This estimate holds for each word, hence also for a random word independent of the test.

### 2.5 A single pair for the entire distribution

Draw **one word** from $\mathcal D$ and **one path** of coupled questions for all layers. Put $a_i=a_{V_i}$ for that word and $\mu_i=\mathbb E a_i$. The individual wildcard budgets give $\mu_i\ge1-p$ at every layer. Since $\operatorname{Var}(\sum_i a_i)\ge0$ and $\sum_i\operatorname{Var}(a_i)\le t$, some $i<j$ have covariance at least $-1/(t-1)$. Write $b=1/(t-1)$. Cauchy–Schwarz applied to $\sqrt{a_i}$ and $\sqrt{a_i}a_j$ gives

$$
 \mathbb E[a_i a_j^2]
 \ge \frac{(\mathbb E[a_i a_j])^2}{\mu_i}
 \ge \frac{(\mu_i\mu_j-b)_+^2}{\mu_i}
 \ge \mu_i\mu_j^2-2b
 \ge (1-p)^3-2b .
$$

Here $z_+=\max(z,0)$. If $\mu_i=0$ the last bound is immediate. The total loss is at most $5\theta+b/4<\delta$. Some retained clause attains (2), since the retained mass is at most one. If the bound is nonpositive any retained clause works.

The pair can depend on the distribution as a whole. All pairs were included before seeing the list. Choosing a different pair for each list entry would have given no such conclusion. This is where the per-clause guarantee in (1) enters. Conversely, if SAT is in P, a builder can find a solution by self-reduction and repeat it for width zero. $\square$

## 3. Paying for the stars in the weighted response

Let $D$ be the maximum occurrence count in the input formula. Use the rational gain

$$
 G=\max\left\{\frac1{9\lceil\sqrt{7M}\rceil},
                 \frac1{\max(64,18D)}\right\}.
$$

By [Simultaneous gains, equation (4)](simultaneous-gain.md), for any positive integer clause weights the response misses at most a fraction $(1-G)/8$ of their sum on satisfiable inputs. This guarantee holds even when the weights depend on the earlier choices.

### 3.1 One entry

Give each clause an event of loss $1/5$ on a miss and each variable an event of loss one on a star. Call the current weights $W_C$ and $W_x$. First find the ordinary response using just the $W_C$. By bisection choose a rational $p$ between $\rho-G/100$ and $\rho-G/200$. Replace each variable by a star independently with probability $p$. Each missed clause remains missed with probability $(1-p)^3$ and no new miss is possible. The expected weighted loss is at most

$$
 p\sum_x W_x+\frac{(1-p)^3(1-G)}{40}\sum_C W_C .
$$

Since $\rho<1/40$ and the derivative of $(1-p)^3-40p$ has magnitude at most 43 on the unit interval,

$$
 (1-p)^3(1-G)-40p
 \le 43(\rho-p)-G(1-\rho)^3<0.
$$

Fix the stars by conditional expectation. For each variable compare $5W_x$ with the sum of $W_C(1-p)^{r_C-1}$ over still missed clauses through it, where $r_C$ counts undecided positions. A star pays the former cost, keeping the bit pays the latter, in units of one fifth. The final weighted loss is at most $p$ times the sum of all weights.

### 3.2 All entries together

Start with unit weights. Put $b=\lfloor\log_2(n+M)\rfloor+1$ and $h=\lceil\sqrt{L/b}\rceil$. After each entry multiply every weight by $1+\ell/h$ for its event loss $\ell$. The final sum is at most $(n+M)(1+p/h)^L$. A common factor $5h$ per round keeps every weight integral with $O(L\log(2L))$ bits without changing any relative weight. For each event, concavity gives $\ln(1+\ell/h)\ge\ell\ln(1+1/h)\ge\ell/(h+1)$. Thus its cumulative loss is at most

$$
 Lp+Lp/h+(h+1)\ln(n+M).
$$

Round the largest cumulative loss up as in (1). For $s=n+5M$ and $N=L+s$ this gives

$$
 w\le \rho N-\rho s-LG/200
       +O\left(\sqrt{L\log(2M)}+\log(2M)\right).
$$

Since $5M\le s\le8M$, either $M\ge N^{2/3}$ and the module term suffices, or $L\ge N/2$ for large $N$ and the term $LG/200$ suffices. The error is $o(N^{2/3})$. This proves the claimed gain. If $D$ is bounded independently of $M$, the same argument gives a fixed relative gain depending on that bound. The occurrence count here is measured before compilation. $\square$

## 4. How far is a clause from the mark?

**Claim.** On either of the following classes, a polynomial constructor with width $O(N/\log N)$ on every promised instance is equivalent to $\mathrm P=\mathrm{NP}$.

- Signed logical triples with each variable occurring at most three times.
- Physical systems of binary and ternary rows with each column of degree three.

The constant hidden in the width bound may be arbitrarily large. We use the two controls of [Branch transfers, §5](../branch-transfers.md) **before** limiting the degrees. The point is to lengthen the guard without lengthening any path needed to read a clause.

### 4.1 Keeping the guard out of the decoding paths

Use the [anchor construction, §1](simultaneous-gain.md) with $3M\le s\le4M$ module rows and $K$ guard rows $m+v_i+v_{i+1}=1$. Its private gate variables are distinct from the new cycle control below. At zero the anchor extends to the module, so alternating the cycle except at one edge gives $K$ isolated probes. At one a valid clause block forces its clause and every true clause extends. Replace $m$ by a new $g$ only in the $K$ cycle rows. Add two rows with fresh auxiliaries

$$
 m+\bar g+a=1,\qquad g+\bar m+b=1 .
$$

Together they force $m=g$ and $a=b=0$. The mark stays at $m$. Every probe extends with $g=0$ and keeps its single defect. A target solution exists exactly when $F$ is satisfiable.

For each variable with $d$ occurrences use a representative and $P=2^{\lceil\log_2d\rceil}$ common leaves of two complete binary trees with disjoint internal vertices. Attach each root by one stem to the representative. Direct one tree outward and the other inward. Each arc $x\to y$ uses a private slack and a row $x+\bar y+z=1$. Assign the occurrences to distinct leaves. Both paths together force a leaf to equal the representative. A coherent extension sets all slacks to zero. Each variable now occurs at most three times. There are $2(2P-1)\le8d$ links, so the logical count is $N_1\le25(K+s+2)$. Mark the representative of $m$.

Read the target assignment at the representatives. For each clause protect its at most four block rows and both paths of each of its at most twelve occurrences, including private auxiliaries. All these variables had degree at most $3s+2$ before splitting. Thus at most

$$
 P_1=4+24D,\qquad D=1+\lceil\log_2(3s+2)\rceil
$$

target rows suffice. When they hold the clause is true because the output mark is one. No path to $g$ is used. Even the two equality rows are needed only to establish the promise.

### 4.2 Physical columns

Use the [cubic construction](../transfer_families.py) on the split system. Add a complement pair for each of the $V$ logical variables, triple the base rows and supply ports by trees of binary complement rows. A sign of multiplicity $d$ before tripling, including the pair, costs $3(d-1)$ links. Here $d\le4$. Summing gives $N_2=12N_1+3V\le21N_1$. Mark the positive root of the representative. Each lifted probe has three defects and the defect sets remain disjoint.

To read a logical row at the positive roots, protect one physical copy and, for each variable, both sign trees and one sign-pair row. This costs at most $1+3(9+9+1)=58$ rows. Thus $P_2=58P_1$ suffices. The reduction knows the roots even if the constructor sees permuted rows and columns.

### 4.3 Choosing the cycle length

Each protected row fails on at most $w$ probes by disjointness. For each clause at most $P_iw$ of the $K$ readings miss it. The average missed fraction is at most

$$
 P_iw/K\le C\log_2(2M)\,w/N_i
 \qquad(K\ge s+2), \tag{6}
$$

with an absolute $C$ independent of $K$. Use just the standard fixed gap $\beta$ at the start of section 2.1. Accept if some decoded assignment misses strictly fewer than $\beta M$ clauses. No output can pass on a gap NO instance.

If $w\le A N_i/\log_2 N_i$, choose $K=2M^b+1$ for an integer $b$ large enough that $2CA/b<\beta$. For $M\ge2$ the right side of (6) is at most $2CA/b$. Increase $b$ if needed to ensure $K\ge s+2$ and handle finite size cutoffs directly. The reduction is polynomial for this fixed $b$. The converse prints a solution. $\square$

### 4.4 Intermediate widths and SAT running times

For each fixed rational $q\ge1$, the following are equivalent for either class in section 4. Use base-two logarithms and handle small sizes separately.

1. A polynomial constructor guarantees $w=O(N/(\log\log N)^q)$ under the promise.
2. On 3-CNF inputs with $n$ variables, SAT is decidable in time

$$
 \operatorname{poly}(|F|)\,2^{\,2^{O((\log n)^{1/q})}} .
$$

**From 1 to 2.** Remove duplicate clauses before the fixed-gap reduction, so $M\le n^{O(1)}$. Take $u$ of order $b(\log n)^{1/q}$ rounded up and $K=2^{2^u}+1$. A sufficiently large constant $b$ makes $K\ge s+2$ and puts (6) strictly below $\beta$. Construction, evaluation and testing take polynomial time in $K+M$, giving the stated bound.

**From 2 to 1.** Join variables sharing a row. The graph has degree at most six. The ball about the mark of radius $R=\lfloor a(\log\log N)^q\rfloor$ contains at most $7^{R+1}$ variables. Encode every row wholly inside it and the target mark by clauses of length at most three. With $C_0$ the constant in the inner exponent of the solver, choose $a>0$ so that $C_0(2a\log_2 7)^{1/q}<1$. This gives polynomial time in $N$ on the ball, also for the successive restrictions used to find a local solution. Such a solution exists on the promise. Integer bit lengths and a smaller constant suffice to choose the radius.

For the first violated source row of zero-based index $i$, overwrite the ball of radius $i\bmod R$ from this solution. Take $R\ge1$ at small sizes. Interior rows hold and exterior rows are unchanged. Distances within a row differ by at most one, so at most one radius cuts it. Its support consists of itself and all indices picking that radius. This costs at most $1+\lceil N/R\rceil$. Use a default output if there is no local solution or no defect off promise. $\square$

At $q=1$ exhaustive search suffices. At $q=2$ the corresponding time is $2^{2^{O(\sqrt{\log n})}}$ up to polynomial factors. More generally, an $o(N/\log\log N)$ guarantee would give a $2^{O(n^\alpha)}\operatorname{poly}(|F|)$ algorithm for every fixed rational $\alpha>0$ by taking $K=2^{\lceil n^\alpha\rceil}+1$ in (6).

## 5. Finite checks

Run `python3 -B check_wildcard.py` in this directory with Python 3.10 or later. The [construction](wildcard.py) uses the [weighted responses](simultaneous.py), [indicator compiler](width_lists.py) and [anchored encoding](anchored.py). See the [checks](check_wildcard.py) and [recorded output](results.txt).

- Compare the inner test with its Fourier expansion over all folded wildcard tables for two and three labels, two projections and two noise rates. Check the image count in (4) for nine set sizes on three coordinates.
- Test the weighted inequalities at each round on twelve promised formulas. Reconstruct the fixed supports on 264 probes and check 240 other inputs. Compare deterministic masking with the exact average for 32 choices of word and weights. Check two lists on the unsatisfiable cube.
- Hold the formula fixed and increase the cycle length from 3 to 257. The maximum module depth stays at five while the guard depth rises from four to ten. Check every logical probe and every physical defect triple, and lift a satisfying target at each size.

For example, the following constructs a transfer in the indicator encoding.

```python
import wildcard
import width_lists as wl

F = [(1, -2, 3), (-1, 2, 4)]
K = 11
rows, pos, s, parts = wl.build(F, K)
words = wildcard.construct(F, K, check=True)
transfer, supports = wl.compile_transfer(rows, s, wl.original_targets(F, K, words))
x = next(wl.original_probes(parts))
y = transfer(x)
assert y[1] == 1
assert all(s in supports[j] for j in wl.defects(rows, y))
```

Use the default `check=False` for total behavior off promise. The checks do not implement the full PCP reduction or certify the asymptotic claims. No claim of priority or formal verification is made.
