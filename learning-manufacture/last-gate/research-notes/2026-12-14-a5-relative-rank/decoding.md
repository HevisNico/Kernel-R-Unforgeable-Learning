# Local decoding with shared advice

[Statement C and notation](README.md) · [Structured advice](mixing.md) · [Control example](control.md)

This argument uses the expansion event [(5)](rank.md#two-uniform-events). The group
operation need only be bijective in each input when the other two inputs are fixed.
For $A_5$ the baseline success probability is $p=1/60$. For a general finite group
replace it by $1/|G|$.

We first fix a set $B$ of seed positions and condition on their values. All other
seed variables remain independent and uniform. We will preserve enough expansion
to find large sets of seed variables that are jointly independent of any small
output transcript.

## Expansion after revealing variables

Suppose a set $U_0$ of variables has already been set aside and every nonempty
family $T$ of at most $N$ available rows satisfies

$$
|V(T)\setminus U_0|\ge a|T|.
$$

Given additional variables $B$ and a number $a'<a$, start with $R=\varnothing$
and $U=U_0\cup B$. If a nonempty family $T$ of at most $N/2$ available rows
outside $R$ has $|V(T)\setminus U|<a'|T|$, add those rows to $R$ and their
variables to $U$. Repeat until no such family remains.

At every step we have $|V(R)\setminus U_0|\le |B|+a'|R|$. While $|R|\le N$,
this forces $(a-a')|R|\le |B|$. If $|B|\le(a-a')N/4$, a first crossing of
$N/2$ is impossible, since each step adds at most $N/2$ rows. Thus

$$
|R|\le |B|/(a-a'),\qquad |U\setminus U_0|\le |B|+3|R|. \tag{14}
$$

The remaining rows have expansion coefficient $a'$ outside $U$ up to size $N/2$.
The construction is existential. The decoder need not compute the closure.

Apply this argument with $U_0=\varnothing$, $N=\lfloor\gamma n\rfloor$,
$a=1.9$ and $a'=1.75$. Choose the allowed fraction of revealed seed variables
small enough for the condition on $|B|$. We obtain $B\subseteq U$, $|U|\le21|B|$.
We may give the decoder all of $Z_U$. The outputs in $R$ are then constant.
Call the other rows available. They satisfy

$$
|V(T)\setminus U|\ge1.75|T|\qquad (|T|\le N/2). \tag{15}
$$

## Extracting jointly hidden variables

Put $M=\lfloor N/4\rfloor$. Call $D\subseteq V\setminus U$ admissible if every
nonempty family of at most $M$ available rows has a private variable outside $U\cup D$.

**Extraction lemma.** There is an absolute $\xi>0$ such that every $W\subseteq V\setminus U$
contains an admissible set of size at least $\min(\lfloor\xi n\rfloor,|W|/61)$.

By (15) the empty set is admissible. Grow an admissible $D$ inside $W$ until it
is maximal or reaches $\lfloor\xi n\rfloor$. In the maximal case below this cutoff,
apply (14) again to the available rows, with $U_0=U$, new variables $D$, initial
size bound $\lfloor N/2\rfloor$, and coefficients $1.75$ and $1.70$.
We can take $\xi=\gamma/1000$. This gives $|R'|\le20|D|$ and
$|U'\setminus U|\le61|D|$.

Every nonempty family of $t\le M$ available rows outside $R'$ has at least two
private variables outside $U'$. For $t\ge3$ the count is at least
$(2\cdot1.70-3)t>1$, since the total number of incidences is at most $3t$.
For $t=1,2$ there are at least two and four distinct variables outside $U'$,
respectively, by integrality. This also gives two private variables in each case.

Suppose $v\in W\setminus U'$. We claim that $D\cup\{v\}$ is still admissible.
For a family $T\subseteq R'$, the new variable $v$ does not occur in $T$.
Otherwise take the two private variables of $T\setminus R'$ outside $U'$.
Neither occurs in a row of $R'$, and at least one differs from $v$.
This contradicts maximality. Hence $W\subseteq U'$ and the lemma follows.

**Exact independence.** For admissible $D$ and any $|T|\le M$,

$$
Z_D\ \perp\!\!\!\perp\ Y_T\ \mid Z_U . \tag{16}
$$

Indeed, also fix $Z_D$ and discard the rows in $R$, whose values are constant.
Peel the remaining rows of $T$ using private variables outside $U\cup D$.
In reverse order each row has a fresh variable and yields a uniform output.
Thus the available outputs in $T$ are jointly uniform for every fixing of $Z_D$.
The same independence holds for the transcript of any deterministic procedure
reading at most $M$ outputs. A reachable leaf fixes precisely the distinct output
values read on its path.

## Proof of the success bound

First hardwire a candidate string of $b$ arbitrary advice bits. **Do not condition
the seed on this string.** Fix any random coins as well. If the addresses of $B$
are chosen from the hardwired string and previous seed answers, conditioning on
a leaf of this stage fixes only the values read. We can now work conditionally
on $Z_U$ for the closure constructed above.

Choose $c_0$ small enough for (14) and for $|U|\le\tau n/4$. Apply the extraction
lemma repeatedly to the remaining variables outside $U$ until fewer than $\tau n/4$
are left. The resulting disjoint admissible sets $D_i$ each have size at least
$\beta n$ for a constant $\beta>0$ depending on $\tau$. There are at most $1/\beta$
sets. The proof does not require independence between sets.

Fix a set $D_i$ of size $l$ and write $X_v=\mathbf1_{\{\widehat Z_v=Z_v\}}$.
Whenever $jq\le M$, the indicators for any $j$ distinct indices in $D_i$ are
independent Bernoulli variables of parameter $p$. Simulate their procedures
together. The joint transcript is independent of $Z_{D_i}$ by (16) and fixes all
their predictions. The procedures may have adaptive addresses and overlapping reads.

For $h\ge1$ with $2hq\le M$, the moment of order $2h$ of
$\sum_{v\in D_i}(X_v-p)$ agrees with that for $l$ independent centred Bernoulli
variables. For the latter, the moment generating function at a real $u$ is at
most $\exp(lu^2/8)$. Indeed the second derivative of the log moment generating
function of one summand is a Bernoulli variance under the tilted law, at most
$1/4$. Optimizing in $u$ gives a two-sided tail $2e^{-2x^2/l}$.
Integration against $2h x^{2h-1}$ gives a moment of at most $2h!(l/2)^h$.
Markov's inequality yields

$$
\Pr\left[\sum_{v\in D_i}(X_v-p)\ge\tau l/2\ \middle|\ Z_U\right]
\le 2\left(\frac{2h}{\tau^2 l}\right)^h. \tag{17}
$$

If the global success fraction reaches $p+\tau$, some $D_i$ must reach $p+\tau/2$,
since at most $\tau n/2$ positions were set aside. Choose
$h=\lfloor c_3 n/(q+1)\rfloor$ with $c_3>0$ small enough that $2hq\le M$
and $2h/(\tau^2 l)\le1/(4(q+1))$. For sufficiently small $c_1$ and $q\le c_1 n$
we have $h\ge c_3 n/(2(q+1))$. Taking a union bound over the $D_i$ and reducing
$c_2>0$ gives

$$
\exp\left(-c_2\frac{n\log(q+2)}{q+1}\right).
$$

This bound is uniform over the leaves of the seed query procedure and over $Z_U$.
Every success with the true advice occurs for one of the $2^b$ hardwired strings.
A union bound proves (4). A third party choosing seed addresses with full knowledge
of the seed could encode information in the addresses themselves. The theorem
only gives free addresses under the fixed or adaptive rule stated in the model.

## Consequences for Lemma C

- With $o(n)$ raw seed values, $b=0$ and $q=\lfloor n^\alpha\rfloor$ for fixed
  $0<\alpha<1$, the probability of reaching $1/60+\tau$ is at most
  $\exp(-\Omega(n^{1-\alpha}\log n))$. Taking $\tau=1-\varepsilon_0-1/60$
  gives the [raw seed case of Lemma C](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L4121-L4124) whenever
  $0<\varepsilon_0<1-1/60$.
- For $b\le n/(C\log\log n)$ with $C$ large enough, the same argument covers
  $q=O(\log\log n\,\log\log\log n)$. The larger query range in the full
  lemma remains open for arbitrary advice.

The target throughout is the planted seed. Finding some preimage may be a different
task when several seeds give the same output.
