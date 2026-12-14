# What local independence alone can prove

[Local decoding bound](decoding.md) · [Overview](README.md)

The factor $\log q$ in (4) invites a question. Can stronger concentration from
local marginal laws alone raise the arbitrary advice budget to the one in Lemma C?
Here is a control with the same alphabet size and input and output lengths.
It uses a different, global encoding.

For $q\to\infty$ and $q=o(n)$, there is an injection from $n$ letters to
$m=4n/3$ letters with the following three properties.

1. For a uniform seed, every set of at most $\kappa n$ coordinates of the combined
   vector $(Z,Y)$ is uniform, for an absolute $\kappa>0$.
2. All seed positions can be recovered exactly with $q$ output reads per position
   and $O(n\log q/q)$ common bits computed from the output.
3. Polynomial-size circuits decide membership in the image.

Property 1 gives the joint independence used in (16) for sets of sufficiently small
total size, including after conditioning on a sufficiently small set of raw seed
coordinates. In the actual host, one row and its three variables already satisfy
an equation. The control demonstrates the limit of the independence argument.
It leaves open what can be deduced from the specific triple equations.

## A sparse matrix with a low-rank correction

Work first over $\mathbb F_p$ for $p\in\{2,3,5\}$, and put $h=n/3$.
We seek an $n\times h$ matrix $M=B+UV$, where each row of $B$ has at most $q-1$
nonzero entries and the dimensions of $U,V$ are $n\times r$ and $r\times h$
with $r=O(n\log q/q)$. Require that for every row vector $a$,

$$
0<|\operatorname{supp}a|\le\kappa n
\quad\Longrightarrow\quad
|\operatorname{supp}(aM)|>\kappa n . \tag{23}
$$

Let $s_0=\lceil 10n/(q-1)\rceil$. Choose $U$ such that $aU\ne0$ for every
nonzero $a$ of weight at most $s_0$. For a uniform $U$ any such vector is killed
with probability $p^{-r}$. Take $r$ two units above the ceiling of the base-$p$
logarithm of the number of these vectors. A union bound gives existence and the
binomial estimate gives the stated order, since $q\to\infty$.

Independently choose $V$ uniformly. For each row of $B$, add $q-1$ vectors supported
at a single position drawn uniformly among the $h$ positions, with coefficient
uniform in $\mathbb F_p$, including zero. All choices are independent.
For a fixed $a$ with $aU\ne0$, the vector $aM$ is uniform over $\mathbb F_p^h$
conditional on $B$. If $aU=0$ and $a\ne0$, then
$(q-1)|\operatorname{supp}a|>10n$. The probability that the position draws for
these rows hit fewer than $h/2$ columns is at most $2^h\,2^{-10n}$ by a union
bound over sets of at most $h/2$ columns. Conditional on the positions, the
coordinates hit in $aB$ are independent uniform elements. Each includes a fresh
uniform coefficient multiplied by a nonzero scalar.

Thus in either case, apart from the coverage failure, the probability of weight
at most $\kappa n$ is bounded by

$$
p^{-h/2}\sum_{i\le\kappa n}\binom hi(p-1)^i .
$$

There are at most $\sum_{i\le\kappa n}\binom ni(p-1)^i$ possible vectors to check.
Both sums are $\exp(O(\kappa\log(1/\kappa)n))$ for small $\kappa$.
A union bound gives (23) with probability tending to one.

## Encoding and decoding

Fix such an $M$. Choose an $h\times n$ matrix $R$ uniformly and define,
in column notation,

$$
Y_2=RZ,\qquad Y_1=Z-MY_2,\qquad Y=(Y_1,Y_2).
$$

A linear relation $\lambda Z+aY_1+cY_2=0$ valid for all $Z$ would require

$$
\lambda+a+(c-aM)R=0 .
$$

For a nonzero triple of total weight at most $\kappa n$, if $a\ne0$ then
$c-aM\ne0$ by (23). If $a=c=0$, a nontrivial relation is impossible.
In all other cases in which a relation is possible, its probability over $R$
is $p^{-n}$. A union bound over the vectors of weight at most $\kappa n$ and
length $n+m$, decreasing $\kappa$ if needed, gives the absence of all these
relations. Every desired projection thus has full row rank and is uniform.

Supply $VY_2$ as advice. The formula

$$
Z=Y_1+BY_2+U(VY_2)
$$

requires only $q$ reads per coordinate, including one in $Y_1$.
It also gives injectivity. Membership in the image is exactly the test
$Y_2=R(Y_1+MY_2)$, of polynomial circuit size.

Finally identify the 60 letters by any bijection with
$\mathbb F_2^2\times\mathbb F_3\times\mathbb F_5$.
Use the **same position draws** for the rows of $B$ over all three fields,
with independent coefficients. The preceding marginal estimates and a union
bound over the three fields give simultaneous existence. The binary matrices
can be reused on the two independent binary components. Each advice symbol
costs a bounded number of bits, and each read supplies all four components.
This construction uses only the alphabet size of $A_5$.
