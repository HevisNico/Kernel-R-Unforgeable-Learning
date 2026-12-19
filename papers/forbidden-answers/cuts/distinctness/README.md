# Can saving one NOT gate cost more than linear size?

[Clock circuit](clock.py) · [Finite checks](check.py) · [Algebra and host checks](controls.py) · [Expected output](expected.txt) · [Two limits of the transfer](limits.md)

**Yes, using the recent list-distinctness lower bound.** There is an explicit single-output family $F_w$ on $n=2^m-1$ bits with the following costs. Size counts gates in a DAG with binary AND, binary OR, unary NOT, constants and unrestricted sharing. Complemented inputs cost a NOT.

| NOT budget | Size |
| --- | --- |
| $m$ | $O(n)$ by the circuit below |
| $m-1$ | $\Omega(n(\log n)^\sigma)$ for some fixed $\sigma>0$, with a polynomial upper bound |
| $m-2$ | Impossible at any size |

The result is on an infinite sequence of lengths. The lower bound in the middle row uses [Daniel Weis's circuit transfer](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/CircuitLowerBound.lean#L849-L856) from [OpenAI's list-distinctness bound, Theorem 2.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L45-L60). Those results come with Lean developments. We read the statements and used them as external inputs. We have not rebuilt the upstream proofs. The transfer here is a paper argument with finite checks.

[Kernel R's last-gate theorem](../../../../learning-manufacture/last-gate/README.md#2-what-the-last-gate-pays-for) already relates saving a negation to a closed set of states, and [Section 3](../../../../learning-manufacture/last-gate/README.md#3-every-disjoint-np-pair-is-a-last-gate-question) encodes disjoint pairs. A polynomial overhead could consume the entire gain here. We keep the state length linear and read the answer from **one wire**. The unrestricted target in [FischPoly](../../../../learning-manufacture/last-gate/research-notes/2026-12-15-fischpoly/) remains open. This example has a different output function and the gain is superlinear.

## One list, two histories

Write $h=2^w$, $w\ge 1$. A list $x$ has $h$ records of $2w$ bits, hence $N=2wh$ raw input bits. Write $D_w(x)=1$ when all records are distinct. Choose

$$
M=2^{\lceil\log_2(N+2h)\rceil},\qquad n=2M-1,\qquad m=1+\log_2 M .
$$

In particular $n=\Theta(N)$. A step sets one physical bit. To choose a bit $b$, set position $b$ in a fresh pair. Filling its remaining position later erases the choice. Here is the schedule, with stages numbered by the number of steps already taken.

| Steps in order | Test on reaching a stage |
| --- | --- |
| Set $M-N-2h$ single bits, then choose the $N$ list bits | At $a=M-2h$, test record 0 |
| Set $2h$ single bits | At $a+2i$, $1\le i<h$, test record $i$ |
| At stage $M$ the list is the only exposed choice | No test |
| Choose a $w$-bit index $j$, then set $w\bmod 2$ single bits | At $b=M+w+(w\bmod 2)$, test the index |
| Fill the index pairs, then the list pairs, then set the final $M-1-N-2w-(w\bmod 2)$ single bits | No test |

A record test requires that the record differ from every other record. The index test requires that record $j$ equal some other record. Every test occurs at an even stage. The last padding length is nonnegative since $2h\ge 1+2w+(w\bmod 2)$.

**Define the output on the entire cube.** Each step has a flag. The two flags of a pair are OR for the choice and AND for the fill. A single position is its own flag. Let $t$ count consecutive true flags from the beginning. A state is ordered if the flags are $1^t0^{n-t}$. The sum of the flags equals Hamming weight on every input, so order is equivalent to weight $t$. Output one for even $t$ and zero for odd $t$, except that an ordered failed test outputs zero.

A state is marked when the output equals even parity of its weight. An ordered state is marked exactly when it passes any scheduled test. A step out of order from an ordered marked state leaves the first missing flag unchanged. The output stays fixed and the weight changes parity, so this successor is unmarked.

At weight $M$ let $c(x)$ be the ordered state carrying $x$. A marked path from the bottom reaches $c(x)$ exactly if $D_w(x)=1$. A marked path from $c(x)$ reaches the top exactly if $D_w(x)=0$. Thus no marked path crosses the whole cube. Every list forces one of the two answers at this same state.

## Why the first NOT input decides distinctness

Use the [cut criterion](../proof.md#1-the-cut-criterion). A chain writing a distinct list and any index fails exactly one test. It has $M-1$ drops of the output from one to zero. A circuit with $r$ NOTs has at most $2^r-1$ drops since the NOT outputs in topological order decrease lexicographically at each drop. Thus at least $m-1$ NOT gates are needed.

That budget is feasible with polynomial size. A small cut selects ordered states before $b$ at which all earlier and current left tests passed. Before stage $a$ there is no condition. The list remains visible from $a$ to $b$. At $b$ no selected history passes the right test. This gives closure and a polynomial circuit by direct comparisons. Section 1 of the linked proof converts it to a circuit within budget.

Now take **any** realization with $m-1$ NOTs, in any topological order. Let $z$ be their output word with the first bit most significant. A marked path to $c(x)$ has $M/2$ drops, so $z(c(x))\le M/2-1$. A marked path from $c(x)$ to the top also has $M/2$ drops, so in that case $z(c(x))\ge M/2$. Consequently the input to the first NOT at $c(x)$ is exactly $D_w(x)$.

If its input cone uses $s$ gates, wiring $c(x)$ on raw bits costs at most $N$ further NOTs and constants. The external bound gives $s+N+O(1)=\Omega(Nw^\sigma)$. Since $w=\Theta(\log n)$, the cone alone costs $\Omega(n(\log n)^\sigma)$. The same lower bound applies to an ordinary circuit recognizing any cut on the physical states, by restriction to $c(x)$.

## How the extra gate gives linear size

The circuit never computes all $h$ comparisons against the entire list simultaneously. It selects a single pivot from the stage and reuses the same comparisons.

1. Form the flags and their prefix ANDs $P_1,\dots,P_n$. On **every** input these prefix ANDs are sorted, with exactly $t$ ones.
2. Invert this sorted sequence using the recursion below. The indicators $S_i=P_i\land\neg P_{i+1}$ now select $t=i$, taking $P_0=1$, $P_{n+1}=0$.
3. Accept immediately on an even stage with no test. At a test stage $i$, also accept if the suffix OR of flags strictly after position $i+1$ is true. This detects precisely the unordered case at that stage. One suffix scan serves all tests.
4. At an ordered test form a one-hot pivot vector $p_i=S_{a+2i}\lor(S_b\land[j=i])$. The index test $[j=i]$ is an AND of the appropriate index positions. Select both bit values of the pivot by ORs of masked records. For each record $i$, equality $E_i$ and inequality $I_i$ with the pivot use AND and OR on the two positions of each bit.
5. On the left require $\bigwedge_i(p_i\lor I_i)$. On the right require $\bigvee_i(E_i\land\bigvee_{j\ne i}p_j)$. Prefix and suffix ORs of the pivot vector share the work for the exclusions. All these operations together cost $O(N+n)$.

**Sorted inversion.** For $2M-1$ sorted bits use one NOT to get $u=\neg P_M$. The $M-1$ bits

$$
Q_i=P_{M+i}\lor(P_i\land u),\qquad 1\le i<M
$$

are the lower half of the count in unary, with $t\bmod M$ ones. Recursively invert them. Recover $\neg P_i=u\land\neg Q_i$ and $\neg P_{M+i}=u\lor\neg Q_i$. The empty list costs nothing. The lengths halve, so the binary gates sum to less than $4n$ and the NOT count is exactly $m$. This uses sorted inputs throughout.

## What the two releases change

[The transfer tests](limits.md) use the same middle bit in two ways. Its unique multilinear extension contains the permanent in a homogeneous component after a restriction, yet has polynomial-size arithmetic circuits in characteristic two. For the random high-stretch hosts in Kernel R's M2 argument, an unambiguous verifier rules out a linear-cost reduction of this list test to exact image gates. These are separate limits on attempts to amplify the gate bound.

The subexponential counting results in the [OpenAI release](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/378.md) and [Anthropic release](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/README.md) concern running time. No exponential-time hypothesis is used here. The estimates do not supply a polynomial circuit for the cut or a lower bound against all such circuits.

## Reproduction

Run here with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checker covers the entire 15-bit cube for $w=1$. At $w=2$ it checks all 65,536 lists at every stage for all four choices of index. It tests the inverter independently through 1,023 inputs. The finite counts check the constructions. They cannot establish the asymptotic lower bound or the value of $\sigma$.
