# How many clauses does one remembered choice save?

*An exact tradeoff at a specified interface. Proposed proof for review.*

## 1. Which relation has to be represented?

A group has $d\ge3$ requests. A request is met if some bit in its own nonempty row is one. Different rows, including rows in different groups, have disjoint input bits. There are $k\ge1$ groups. We ask whether **some group meets all its requests**.

$$
F(X)=\bigvee_{g=1}^k\ \bigwedge_{i=1}^d\ \bigvee_{x\in X_{gi}} x .
$$

This is exactly the part of [the construction](SEARCH.md) that contains the global request with $s=0$, the triggers, the tickets and their conflicts, and the implications from triggers to rows. Eliminate all triggers and tickets. If one group meets its requests, choose just one trigger in it and its ticket. All negative ticket pairs are respected. Conversely any successful choice supplies such a group.

**Keep the row inputs free.** The binary exclusions *between row options* are on the other side of this interface. They will be used later. Including those exclusions now on an uncolorable example would make the joint test identically false, with a one-clause refutation. The distinction matters.

We allow an arbitrary CNF $C(X,y)$, with positive or negative literals of any width, that satisfies

$$
F(X)=1\quad\Longleftrightarrow\quad
\exists y\in\{0,1\}^b\ C(X,y)=1
$$

for every input $X$. The $b$ auxiliary bits can depend on the input. They need no unique encoding. Counting clauses at this boundary does not count the time to find the auxiliary word. In particular these are neither samples of a past run nor the memory measure in the one-pass experiment.

## 2. Exact minimum

Put $t=\min(2^b,k)$ and write $k=at+r$ with $0\le r<t$. Then the minimum number of clauses is

$$
\boxed{(t-r)d^a+r d^{a+1}.}
$$

**Upper bound.** Split the groups as evenly as possible among $t$ blocks. A binary tree with $t$ leaves and depth at most $b$ lets a prefix of $y$ name a block. Construct one by repeatedly splitting a shallowest leaf. Every word selects a block.

For a block of $j$ groups, choose one row in each group in every possible way. For each of the $d^j$ choices, require at least one of the selected rows to contain a one. Put all their input bits into a single disjunction and guard it by the mismatch with the block prefix. All these conditions hold in the selected block exactly when one group has no empty row. Otherwise the empty rows give a falsified clause. This constructs the stated number of clauses, including for a non-power-of-two block count.

**Lower bound.** Draw a negative input by independently choosing one uniformly random row in each group, setting that entire row to zero and all other bits to one. Changing *any one zero* to a one makes the input positive.

For each auxiliary word select one falsified clause on this negative input. Keep distinct selected clauses only. There are at most $2^b$. Their positive input literals must collectively cover every zero. Otherwise flipping a missed zero would leave the selected clause false for every auxiliary word. A negative literal at that zero could never have belonged to a falsified clause.

Let $j(C)$ count groups touched by positive input literals of clause $C$. Its probability of selection is at most $d^{-j(C)}$. In every touched group the row of a positive literal has to be the unique empty one. Touching different rows in the same group makes the probability zero. The bound also covers clauses with no positive input literals.

Assign weight $d^{j(C)}$ to $C$. Each clause contributes at most one in expectation, so the total clause count bounds the expected selected weight from above. On every negative input the selected clauses cover all $k$ groups. Assign each group to one of the covering clauses and discard clauses assigned nothing. The weight still needed is at least $\sum_i d^{n_i}$, where $n_i\ge1$ sum to $k$ and there are at most $t$ of them. Splitting a part of size $u\ge2$ into $1,u-1$ reduces this cost for $d\ge3$. Transferring one group from a larger part to a smaller one reduces it whenever their sizes differ by at least two. The minimum uses $t$ balanced parts. This proves the matching lower bound.

## 3. What survives

For $k=32$ and $d=3$ the exact numbers are as follows.

| Auxiliary bits | Minimum clauses |
| ---: | ---: |
| 0 | 1,853,020,188,851,841 |
| 1 | 86,093,442 |
| 2 | 26,244 |
| 3 | 648 |
| 4 | 144 |
| 5 | 96 |

With fixed $d$ the count is polynomial in $k$ precisely when $k/\min(k,2^b)=O(\log k)$. A fixed number of bits leaves an exponential cost. One bit roughly halves the exponent. The factorization can also be evaluated directly by a small Boolean circuit with intermediate wires. This is a lower bound for the specified CNF representation alone.

[The encoder](interface.py) builds the upper bound. Its checks compare existential truth tables with the formula directly. The numerical lower bound comes from the proof, independently of those tests.
