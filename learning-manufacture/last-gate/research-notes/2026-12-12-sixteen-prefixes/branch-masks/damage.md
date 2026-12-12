# Comparing clause damage on two branches

*Kernel R · 12 December 2026*

A clause readout tells us when the assignment violates a clause. We can compare two marked branches by asking whether every violation indicator on one branch is a linear combination of those on the other. The test can determine a forced bit even when neither branch has a linear refutation. It can also abstain on two instances with identical ranks and opposite answers.

## 1. From a read to a violation indicator

[OrderKey.lean, lines 285–301](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderKey.lean#L285-L301) gives the transition from $X$. A read `key a` presents `go` and the true literals of assignment $a$. The port `cRel j` then equals one exactly when clause $j$ is false. The contradiction port `wD i` stays zero because an assignment never presents both signs of one variable. Repeating a literal pads a short clause to length three. The [rank program](damage.py) accepts short clauses directly.

[OrderDamage.lean, lines 110–133](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderDamage.lean#L110-L133) proves that for a **fixed read** and two bounded states, equal sets of writing cells imply equal traces. Here the reads can differ. The paper argument below uses the more specific transition formula from `OrderKey`.

## 2. Two spaces of functions

Fix the mark $m=b$ and let $x$ range over the same $n$ free coordinates on both sides. Write $d_{b,j}(x)$ for the violation indicator of clause $j$. A clause satisfied by the mark contributes zero. Otherwise drop the false marked literal, if any. The remaining literals give

$$
d_{b,j}(x)=\prod_{i\text{ positive}}(1+x_i)
             \prod_{i\text{ negative}}x_i
\quad\text{over }\mathbb F_2,\qquad x_i^2=x_i.
$$

The empty product is one. Multilinear monomials form a basis for Boolean functions on the cube. Evaluating on indicators of subsets in increasing order of size gives a triangular matrix with unit diagonal. For degree at most three we need only $\sum_{j=0}^3\binom nj$ columns, so elimination takes polynomial time.

Let $V_b$ be the span of the functions $d_{b,j}$ and $S_b$ their common zero set. We use two rules.

- If $1\in V_b$, no point can make all the indicators vanish. Branch $b$ is empty.
- If $V_{1-b}\subseteq V_b$, every common zero on the source also zeros the target. Thus $S_b\subseteq S_{1-b}$. Under the promise that exactly one branch is feasible, the feasible bit must be $1-b$.

For the second rule stack both coefficient matrices and compare the joint rank with the source rank. The rows represent **functions on shared inputs**. Taking the span of observed output vectors would answer a different question.

## 3. Three checks

Join lists of binary clauses $A,B$ using $m\vee A_i$ and $\neg m\vee B_j$. Define

$$
\begin{aligned}
G(x,a,b,c,d)={}&(\neg x\vee a)\land(\neg a\vee b)\land(\neg b\vee\neg x)\\
 &{}\land(x\vee c)\land(\neg c\vee d)\land(\neg d\vee x).
\end{aligned}
$$

With $x=1$ the first three clauses contradict each other. With $x=0$ the last three do. Replace the last $x$ by $\neg x$ to obtain $G'$. Its solutions have $x=0,c=d=1$ and any of the three pairs $a\le b$.

**Inclusion succeeds.** Take $A=G\land(\neg x\vee\neg a)$ and $B=(\neg x\vee b)$. Numbering the source clauses from one gives the identity

$$
x(1+b)=x(1+a)+xb+xa=d_{0,1}+d_{0,3}+d_{0,7}.
$$

This proves inclusion. Appending the constant one increases each branch rank by one, so neither branch has a linear refutation.

**Two abstentions.** Use $G(x,a,b,c,d)$ and $G'(y,a,c,b,d)$, then switch which block is relaxed while retaining the variable lists. There are six free variables. Each of the twelve rows has a distinct quadratic monomial, so the rows remain independent even modulo the constant. Neither direction passes the inclusion test.

| Example | Solution counts | Branch ranks | Joint rank | Answer under the promise |
|---|---|---|---|---|
| [First](examples/triangles-1.json) | 0 and 24 | 7 and 1 | 7 | 1 |
| [Second](examples/triangles-2.json) | 0 and 6 | 6 and 6 | 12 | Abstain |
| [Third](examples/triangles-3.json) | 6 and 0 | 6 and 6 | 12 | Abstain |

These last two cases limit this rank summary. They leave open other uses of the polynomials. In all three cases the residual formulas are 2-CNFs and [bounded-width resolution](union.md) refutes the empty side directly.

## 4. Reproduction

Run `python3 -B damage.py` to compare the polynomials with actual violations on every assignment of these three examples. See the [rank output](damage-results.txt). Use `python3 -B damage.py --json < examples/triangles-1.json` for elimination without enumeration. Supply one to three nonzero signed variable indices per clause and a positive mark.

The optional [cell check](check_cells.py) reads [the pinned Kernel R simulator](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/history-rewrite/slack.py), checks its digest, then runs its `build` and `step` definitions. Pass the file path to `python3 -B check_cells.py`. The [cell results](cell-results.txt) cover 64, 128 and 128 assignment reads. These checks do not formalize the rank argument in Lean.
