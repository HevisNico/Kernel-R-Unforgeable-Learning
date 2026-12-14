# A time–space lower bound for general randomized branching programs on bits

**Author** — Nicolas Breuillaud

*Research note for review. One output, binary or ternary queries.*

For an explicit Boolean function on $N$ bits, fixed positive
advantage on uniform inputs requires

$$
 T=\Omega\left(N\frac{\log(N/S)}{\log\log(N/S)}\right),
 \qquad 1\le S=o(N).
\tag{1}
$$

Here $T$ is the worst-case number of bit probes and $S$ is the
space in bits. The program can be randomized, adaptive and
nonuniform. This holds for general branching programs with a
clock, arbitrary query order and unrestricted repetitions. Each
step can perform any transition on its state and the queried bit.
There is no bound on read-set sensitivity, query-count entropy
or the number of passes. The only required output is one final
bit. In particular (1) holds for a worst-case error bound of
$1/2-\epsilon$ for any fixed $0<\epsilon<1/2$.

There is also a fixed family of linear-size ternary arithmetic
circuits giving this order of lower bound for [M2 safe deletion](#5-safe-deletion).
The uniform Boolean function and the linear-size circuit family
are different constructions. The lower bound concerns time with
sublinear space. It gives no superpolynomial time bound or
separation between P and NP.

For a different explicit function, the [quartic construction](../quartic/README.md)
gives $\Omega(N\log(N/S))$ in this model by taking two differences
on variable sets of positions.

## 1. Statement in data coordinates

Use $n$ independent uniform symbols over $\mathbb F_p$, $p=2$ or
$3$. The independent tape $R$ specifies a deterministic layered
program. It may also contain any independent parameters supplied
without charge. Write $Z_t$ for the complete persistent state after
step $t$ and $J$ for a final label in a fixed finite set. The budget
$S$ can be either a bit cap or

$$
 S=1+\frac1T\sum_{t=1}^T I(X;Z_t\mid R).
$$

The mutual information equals $H(Z_t\mid R)$ because the tape
fixes the algorithm. We count the output as part of the final
state, or charge a constant for it. If an ordinary acyclic program
has at most $2^S$ nodes, unrolling it by time has width at most
$2^S$ up to a constant output convention. Programs that stop
early can retain their label and use idle steps. Logarithms are
binary.

Put $u=\log(n/S)$ and assume $u\to\infty$. Let $f$ be a
[successful cubic](forms.md#2-simultaneous-rank-from-small-bias),
meaning one satisfying the simultaneous rank condition there.
It may depend on the independent tape, with failure probability
$o(1)$. For every fixed $0<\alpha<1/2$, if

$$
 T\le\alpha n u/\log u ,
\tag{2}
$$

then for every nontrivial additive character $\chi$ and every
complex function $v$ of modulus at most one,

$$
 \left|\mathbb E\, v(J,R)\chi(f(X))\right|=o(1).
\tag{3}
$$

In particular fixed average advantage in predicting the bit, or
in avoiding a ternary value, requires

$$
 T\ge(1/2-o(1))n\,u/\log u.
\tag{4}
$$

For a bit use $v=(-1)^J$. For avoidance, expand the equality
test in the three characters. Its probability is $1/3+o(1)$
under (2). The bound $1/2$ in (4) is a lower-bound coefficient
in data coordinates. No matching upper bound is asserted.

**Expected time.** Under a bit cap, the order in (1) also holds
for the expected number of probes $\mathbb E T_{\rm run}$ under the
joint input and coin law. With advantage $\epsilon$, truncate after
$\lceil 2\mathbb E T_{\rm run}/\epsilon\rceil$ steps, giving any fixed
answer on timeout. Markov's inequality costs at most $\epsilon/2$
success. A clock and a constant number of additional states suffice.
This argument preserves the order for fixed advantage, with a
constant depending on $\epsilon$.

**Explicit Boolean problem.** Use the [powering rule](forms.md#3-an-explicit-boolean-input-family)
with $c=4$, or any larger fixed integer. Two input words choose
the coefficients of the cubic and the rest are the data. There
are $n\ge(1-2/c)N$ data bits. Give the two words to the program
on its tape and simulate their reads by fixed answers. With
original tape $R_0$ and seed words $A,B$, conditioning gives
$H(Z_t\mid R_0,A,B)\le H(Z_t\mid R_0)$ after averaging.
The original budget is still an upper bound. The exceptional
coefficient choices have probability $o(1)$. The correlation bound
holds after averaging over the enlarged tape. Thus (4) implies (1) on the full uniform
Boolean input. With this fixed $c$ the coefficient in front of
$N\log(N/S)/\log\log(N/S)$ is at least $(1-2/c)/2-o(1)$.

## 2. Isolating a short group of blocks

The argument uses the [two-tree estimate](overlap.md). One tree
will read $o(n)$ positions. The other can read nearly everything.
The two trees are obtained by fixing a short record of the
execution. We first explain how to choose the blocks while keeping
the original input distribution.

Suppose (2) holds. Set

$$
 k=\lceil\alpha u/\log u\rceil,\quad
 r=k^2\lceil\log k\rceil,\quad
 H=k^2,\quad M=\binom r k,\quad
 m=\left\lfloor n/(k^4 M)\right\rfloor .
\tag{5}
$$

We work at sufficiently large $u$. Pad the program to $kn$ steps
by retaining just the final label. Split the time axis into $r$
consecutive windows of nearly equal lengths. In each of the first
$r-1$ windows choose a time of minimum $H(Z_t\mid R)$ as an
internal cut. Use the end of the last window as the final cut.
These choices depend on the distribution, independently of the
run. The blocks between cuts have length at most $4kn/r$. Let
$Q$ record the boundary states, including the final label. Then

$$
 H(Q\mid R)=O(r(S+1)).
\tag{6}
$$

Indeed each minimum is at most the window average, each window
has length at least $kn/(2r)$, and the sum of conditional entropies
after padding is $O(kn(S+1))$. Under a bit cap one can directly
use equal block lengths.

On a fixed run, write $D_i\subseteq[r]$ for the blocks reading
coordinate $i$. There is no appended scan. Some $D_i$ may be
empty. Since $\sum_i |D_i|\le kn$, at least $n/(k+1)$ coordinates
have $|D_i|\le k$. Call these eligible. Sample a list of $H$
independent uniform coordinate indices with replacement, and take
its first eligible entry. Failure has probability at most
$\exp(-H/(k+1))$. Extend this entry's set $D_i$ deterministically
to a $k$-set of blocks by adding the first unused indices.
Colour these blocks red and the rest blue.

For every fixed run, assign each eligible coordinate to the
$k$-set it would produce by this rule. There are at most $M$
classes. Classes of size less than $m$ together contain at most
$Mm$ positions. The probability that any list entry belongs to
one of them is at most $HMm/n\le1/k^2$. Outside these two failure
events, the blue blocks collectively miss at least $m$ coordinates
because they miss the whole class of the chosen entry. The red
blocks collectively read at most

$$
 s=\lceil4 k^2 n/r\rceil=o(n)
$$

positions. These estimates hold separately at **every input and
tape** before averaging over the list. We will discard all runs
with no eligible list entry or fewer than $m$ positions missed by
blue. No test of the actual class size is necessary.

## 3. Factoring each record and bounding the total loss

Take a fixed $\lambda>0$ with $(2+\lambda)\alpha<1$. Set

$$
 L=\lceil\log(4k^4 M)\rceil,\qquad
 b=\lfloor n2^{-(2+\lambda)L}\rfloor .
\tag{7}
$$

The bounds $(r/k)^k\le M\le(er/k)^k$ give
$L=(1+o(1))k\log k=(\alpha+o(1))u$. There is a fixed $\tau>0$
such that $b\ge n2^{-(1-\tau)u}/2\ge n^\tau/2$ for large $n$.
In particular $b=o(n)$, $b/L\to\infty$ and
$b/S\ge 2^{\tau u}/2$. Also $b=o(m)$ and
$(m-b)/(n-b)\ge2^{-L}$ for large $n$. Thus the scales in
[the two-tree estimate](overlap.md#4-a-parameter-range-with-exponential-cancellation)
are available. The [rank condition](forms.md) holds at $h=8b$
on every successful choice of the cubic.

Include the independent list in the tape. Add the exact $r$-bit
incidence vector $D_i$ for each of its $H$ entries to $Q$, giving
a record $G$. Then

$$
 H(G\mid R)\le O(r(S+1))+Hr=o(b).
$$

For each tape keep only records of conditional probability at
least $2^{-D}$, where $D=\sqrt{b(1+H(G\mid R))}=o(b)$ uses the
overall conditional entropy. At most $2^D$ records remain for
that tape. The total discarded probability is $o(1)$ by Markov's
inequality for conditional surprisal. This step uses no per-tape
entropy assumption.

Fix a tape with a successful cubic and a retained record with an
eligible list entry. Its colours are now fixed. Simulate all red
blocks as a single decision tree, starting each at its prescribed
entry state. Its leaf value is one if the following checks pass
and zero otherwise.

* Each simulated block has its prescribed exit state.
* In each such block every list entry has the prescribed visit bit.

The blue tree checks exactly the blue part of the same record.
It also returns zero if it misses fewer than $m$ distinct positions
on its simulated paths. Both simulations use the time budgets of
their blocks on every path. Transition rules on unreachable states
can be completed arbitrarily within the budget.

The product of the two leaf values is exactly the indicator of
realizing this record and passing the blue test. To see the reverse
inclusion, concatenate the blocks in chronological order. By
induction on block number, each starts in its actual entry state,
reproduces its simulated probes and ends at the prescribed state.
The list incidences and hence the colour choice are exact. This
argument does not give either tree information about the particular
input beyond its own answers and the fixed record being tested.

The label and $v(J,R)$ are constant on the indicated event.
The [two-tree lemma](overlap.md) bounds its **unnormalized**
contribution to (3) by $2^{-\Omega_\lambda(b)}$ under the uniform
input measure. No conditioning on the record or on correct
computation occurs in that lemma. For each tape the sum of absolute
contributions is at most $2^D 2^{-\Omega_\lambda(b)}=o(1)$.
Averaging and restoring all discarded runs, including exceptional
coefficient choices, costs $o(1)$. This proves (3).

## 4. Where the two logarithms enter

The list selects $k$ out of $r$ blocks, enough to contain all
visits of one eligible coordinate. With probability $1-o(1)$ the selected
class has at least $m$ positions. The logarithm of the
reciprocal density is asymptotic to $k\log k$. The square in
the two-tree lemma introduces a second copy of this logarithm.
This gives the scale $2k\log k$ in (7).

The earlier [quadratic method](../partition.md) identifies both
private sets using a separation between visit multiplicities.
Here we fix only the visits of a short list. For the other
coordinates, a random list of marks weights pairs of executions
according to how many positions **both** miss. Large intersections
leave enough variables free in the difference of two evaluations.
This is the reason for using a cubic. Changing fixed coordinates
of a quadratic gives a difference that is affine in the remaining
variables. It can be constant on a large coordinate subcube even
when the original quadratic has high cross ranks.

## 5. Safe deletion

Apply the [linear-size ternary construction](forms.md#4-a-fixed-cubic-with-linear-size-wiring)
and the [three-switch compiler](../README.md#three-switches).
For a template with $L_0=\Theta(n)$ lessons, each queried support
is fixed or depends on one input trit. Each valid safe deletion,
including an auxiliary answer, yields a trit different from
$f_C(X)$. Map invalid outputs to an arbitrary label, which can
only increase the success upper bound. The repair is unique.
It follows from (4) that success $2/3+\epsilon$ for fixed
$\epsilon>0$ requires

$$
 T=\Omega\left(L_0\frac{\log(L_0/S)}{\log\log(L_0/S)}\right)
 \quad\text{for } 1\le S=o(L_0).
$$

This extends to $1/2+\epsilon$ on a family depending on $\epsilon$.
Use the [odd cycle](../../advantage/extensions.md#3-adaptive-reads-just-above-one-half)
with a fixed number $e$ of independent copies of the cubic in
place of the quadratics, choosing $1/(2\cdot3^e)<\epsilon/2$.
The input rotations and unique branch argument use only that
the arithmetic circuits have linear size. The length remains
$\Theta_\epsilon(n)$. Let $Y$ be the vector of their values.
For every nonzero frequency on $\mathbb F_3^e$, pick a nonzero
component, place all other inputs on the independent tape and
absorb their phases into $v(J,R)$. On average over the enlarged
tape the conditional state entropies can only decrease. Equation
(3) therefore bounds each such term by $o(1)$ below the stated
time scale. Fourier expansion of the odd-cycle success upper
bound for each output label has constant coefficient
$1/2+1/(2\cdot3^e)$ and bounded remaining coefficients. As $e$
is fixed, the resulting success is at most
$1/2+1/(2\cdot3^e)+o(1)$, a contradiction.

## 6. Comparisons and checks

* [Ajtai](https://theoryofcomputing.org/articles/v001a008/)
  and [Beame, Saks, Sun and Vee (BSSV)](https://homes.cs.washington.edu/~beame/papers/randomts.pdf)
  give the background on adaptive blocks and quadratic forms.
  BSSV Theorem 6.6 and Corollary 6.7 treat small-domain inputs.
  In particular Corollary 6.7 gives order
  $N\sqrt{u}/(\log u)^{3/2}$ at constant worst-case error,
  with $u=\log(N/S)$. The present bound has a different hard
  function, one bit per probe and a uniform-input guarantee.
* BSSV Theorem 6.9 and [Beame and Vee](https://homes.cs.washington.edu/~beame/papers/multibp.pdf)
  also give strong time bounds for large input alphabets.
  An entire symbol in those bounds can contain many bits.
* [Beame and Kornerup](https://eccc.weizmann.ac.il/report/2023/005/)
  study cumulative memory. Our cuts use the
  [conditional entropy argument](../information.md).
  The [coefficient construction](forms.md) uses standard
  small-bias sampling and the random kernel test from the
  [quadratic construction](../quadratic.md).

This targeted comparison makes no claim of bibliographic priority.
The proof is intended for independent review. The full logarithmic
factor for this particular cubic remains unresolved.

Run the [finite checks](check_cubic.py) in this directory with
Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check_cubic.py
~~~

The [recorded output](results.txt) covers the weighting identities,
the two simulations of a record, small cubic differences, the
[Boolean evaluator](boolean.py) and a small M2 circuit computing
one cubic monomial. The large parameter check manipulates integer
exponents and verifies inequalities without constructing the
corresponding program.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
