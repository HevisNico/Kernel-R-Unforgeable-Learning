# Kernel R · Production paths at a substitution that changes the answer

*Proposed proof for independent review · 12 December 2026*

[Joint tests, §6.1](joint-tests.md) shows that in an exact circuit some wire must resist a short description on the negatives. Here we stop **only** at wires that admit short descriptions of the form (1). We use the substitution argument of [Shared products, §A.6](shared-products.md) to locate a change of answer. Inside the unmarked computation leading to that change we count distinct ANDs supplying later multiplications in the sense of [State production, §1](state-production.md). The control in §4 shows why the counts alone are insufficient.

## 1. Main consequence for an arbitrary circuit

Fix constants $H\ge 1$ and $0\le\beta<\alpha<5/7$. Consider any exact binary AND, XOR, NOT circuit of size $1\le s\le n^H$ for the identity bit of the prescribed pivot on a typical nine-letter host. Exactness is required on the two pin families of §2. This includes a circuit correct on the full eligible promise or, when using balanced cells, on the full balanced promise. We will mark wires by what can be represented **on the negative pin family alone**. Mark a wire if its actual value there can be written as
$$
          \sum_{j=1}^{N} A_j(y)\prod_{E\in J_j}[y_E\in T_{j,E}],
          \qquad N\le n^H,\quad \deg_{\mathrm{row}} A_j\le b=\lfloor n^\beta\rfloor .
          \tag{1}
$$
Each coefficient can use all raw rows. Supports may intersect arbitrarily, and a conjunction may be empty. Choose a description separately at every marked wire. Whenever the value has a polynomial of degree at most $b$ on the negatives, use such a polynomial and call the wire **low degree**. The public inputs stay unchanged and count as low degree. Prescribe zero at the output.

Replace the marked gate values by these descriptions, one gate at a time in topological order, always recomputing the rest of the original circuit. At some step the answer changes on a set of positive inputs of probability at least $1/s$ under the law in §2. Look backwards from the rule of that gate and stop at earlier marked wires. Call an AND in this part of the circuit a **join** if neither operand is low degree on the negatives. This definition tests the two actual signals, allowing alternative polynomials even for complicated implementations.

**Theorem 1.** With high probability over the host, for every such circuit and every choice of descriptions there is a step causing the stated change whose preceding computation has at least one of the following properties.

- One expansion contributing to a nonzero monomial of its gate rule after stopping at earlier marked wires uses $\Omega_{\alpha,H}(\log n)$ distinct joins.
- There is a directed path containing $\Omega_{\alpha,H}(n^{\alpha-\beta}/\log n)$ distinct AND gates, each with a low-degree input. All intervening gate outputs are unmarked.

In both assertions we can count only unmarked ANDs having a later AND descendant. The joins in the first assertion need not lie on one path. The values of all counted gates on the negative family admit **no** representation (1). The expansion selects one input per XOR and both per AND. Reused signals are reduced by Boolean idempotence before further expansion. The witnesses come from a gate whose substitution changes the output, including the effect of recomputing the suffix. This does not imply that every gate in the witness is individually pivotal.

For example, use $\beta=0$ and any $0<\alpha<5/7$. A circuit with at most a sufficiently small multiple of $\log n$ joins in each such computation requires a path of order at least $n^\alpha/\log n$. Even if the circuit has polynomially many other gates, this path persists after stopping at all signals having a polynomial-size description by conjunctions weighted by affine forms. Section 3 gives the finite counting inequality.

There is no superpolynomial size conclusion. A circuit can have many joins. Section 4 gives a short computation that exceeds both numerical thresholds simultaneously and detects no positives. The output change in (4) is essential.

## 2. Specializing the transfer theorem for joint tests

Use $G=A_5$, $q=60$, $m=100n^2$. The rows are iid ordered nine-tuples of distinct positions. At row $E$ the answer $Y_E(z)$ is the ordered product of those letters of $z\in G^n$. The formal cube $X=G^m$ admits all row arrays. Use the tensor basis over $\mathbb F_2$ with 1 and all but one of the letter indicators at each row. Degree counts distinct rows. Different choices of the omitted letters preserve the filtration.

Fix the same pivot position in both experiments. Its letter is the identity in the positive case and a prescribed nonidentity in the negative case. Use the same cell partition for both. Either draw independent uniform letters elsewhere, conditioning on eligibility if required, or partition positions into cells of 60 plus a remainder, fix a full pivot cell permutation with the given pivot and fix nonidentity letters in the remainder. Draw independent uniform permutations of $G$ on other cells. The cell family is eligible for large $n$ and balanced when $60\mid n$. Eligibility means identity frequency in $[1/120,1/30]$ and generation of $G$ by the letters occurring with frequency at least $1/54000$. For Theorem 1 the negative family on which wire descriptions agree must support the chosen negative law. Choose either the matching positive cell law or the matching independent-letter law with eligibility imposed. Denote the public laws by $\nu_-,\nu_+$.

**Transfer corollary.** Fix $0<\alpha<5/7$ and $d=\lceil n^\alpha\rceil$. There are constants $\kappa,c>0$ depending only on $\alpha$. Set
$$
 \epsilon=\tfrac18\min\{\alpha,5/7-\alpha\},\qquad
 L=\lceil n^{\alpha+2\epsilon}\rceil,\qquad
 S_*=\exp(\kappa(\ln n)^2).
$$
On one host event of probability $1-o(1)$ the following holds simultaneously for
$$
 P=\sum_{j=1}^S H_j M_j,\qquad
 M_j=\prod_{E\in J_j}[y_E\in T_{j,E}],\qquad
 \deg_{\mathrm{row}} H_j\le d,\qquad S\le S_* .                         \tag{2}
$$
Each $T_{j,E}$ is a nonempty proper subset of $G$. Within one term merge repetitions, delete tautologies and drop zero terms. If $\nu_-(P=1)\le e^{-L}$, then
$$
                         \nu_+(P=1)\le e^{-cd}.                    \tag{3}
$$
The same upper bound holds under the uniform product law $U_X$ on the formal cube.

**Deduction from [Joint tests, Theorem 1](joint-tests.md).** Use singleton witnesses with $k=\tau=1$ and $\gamma=0$. For the term $H_j M_j$ take $W_j=J_j$ and one forbidden letter at each tested row. Setting a row to its forbidden letter kills the whole term, even if $H_j$ depends on that row. The outside degree is at most $d$ since multiplying by the core cannot introduce outside rows. Empty cores are allowed. The partner graph has no edges.

To accommodate the constant in the outside degree allowance of that theorem, apply it at exponent $\alpha'=\alpha+\epsilon/4<5/7$. Write
$$
 \epsilon'=\tfrac1{16}\min\{\alpha',5/7-\alpha'\},
 \qquad d'=\lceil n^{\alpha'}\rceil.
$$
Then $\epsilon'\le(8\epsilon+\epsilon/4)/16$ and $\alpha'+2\epsilon'<\alpha+2\epsilon$. Thus the premise here implies the required probability bound, and $\lfloor\eta d'/100\rfloor\ge d$ for all large $n$. Choose $\kappa$ no larger than the term constant there divided by $\ln 3$. The theorem gives (3) and its formal version since $d'\ge d$. $\square$

The product and sum in (2) also explain the weighted checks in the companion program. In the tensor basis anchored at an array $y^*$, a test rejecting its anchor has no constant coordinate on that row. Multiplication by a coefficient monomial can keep its nonanchor indicator or kill it, since different indicators on one row have zero product. Thus every surviving monomial of a term must include each rejecting row, and it can use at most $d$ rows outside the core.

## 3. From a change of answer to a path of actual ANDs

Use the marked gates of §1 as stopping points, including the output. The output is a gate, since a raw input cannot separate the two families by the transfer corollary. The model at a marked gate is a chosen expression for its actual value on the negatives. Its value is always evaluated directly on the original raw input. A gate that is unmarked keeps its original rule. This is possible even if finding the marks or the expressions is computationally difficult.

Number the marked gates in topological order. At stage zero run the circuit. At stage $j$ force the first $j$ marked gates to their models and recompute all other gates. The answer starts at one on positives and ends at zero. At some stage the answer changes on at least $1/s$ of positives. For that step let $E$ be the sum over $\mathbb F_2$ of the newly imposed model and the value according to the actual gate rule just before this imposition, using the earlier imposed values. On negatives all impositions agree with the actual circuit by induction. On a positive where the answer changes, $E=1$ since an unchanged gate value would leave the entire suffix unchanged. Thus
$$
                          \nu_-(E=1)=0,\qquad \nu_+(E=1)\ge1/s.   \tag{4}
$$

**A symbolic calculation at this one gate.** Stop at the earlier marked gates and at inputs. For the value given by the gate rule, give each distinct stopping signal one Boolean variable. A variable is of type $L$ when its signal is low degree and of type $W$ otherwise. It is important to use just one variable for a shared signal. Compute the unique multilinear polynomial $F$ of this cut circuit treating these variables as independent. Group its nonzero monomials by their exact subsets of type $W$ variables. There are at most $3s+2$ stopping signals, counting input wires reaching a binary gate and the possible copy at the output.

Let
$$
 J=\left\lfloor\frac{\kappa\ln n}{16(H+1)}\right\rfloor,\qquad
 B_0=\lfloor d/b\rfloor.
$$
For large $n$, $1\ll J\ll B_0$. Suppose every nonzero monomial has at most $J$ type $W$ variables and at most $B_0$ variables in all. Within a group containing $w$ distinct type $W$ signals, the sum of the low-degree factors becomes a single raw coefficient of degree at most $b(B_0-w)$. Each type $W$ description is a sum of at most $n^H$ weighted conjunctions. Substituting these into a group and expanding gives at most $(n^H)^J$ terms. Products of cores merge to a single core or zero. The degree of each coefficient is at most $b B_0\le d$ since the number of type $W$ variables is fixed within the group. The newly imposed description adds at most $n^H$ terms. Thus the equation $E$ has a representation (2) with
$$
           S\le n^H+(3s+3)^J(n^H)^J\le S_*                       \tag{5}
$$
for large $n$. The count of subsets of size at most $J$ follows, for example, by padding sorted lists to length $J$ with one extra symbol. Equation (3) contradicts (4).

It follows that **one nonzero multilinear monomial** of $F$ uses more than $J$ type $W$ signals or more than $B_0$ total signals. This argument lets arbitrary numbers of terms on low-degree signals cancel before charging the count. No part of it assumes independence of actual wire values on the promise.

**Extracting distinct gates despite sharing.** Start with the single variable for the output of the rule under consideration. Expand wire variables in reverse topological order. In each term keep only one copy of any variable, using $x^2=x$. At an XOR choose one operand, at a NOT choose the constant $1$ or the operand in $1+x$, and at an AND keep both operands. A monomial with nonzero coefficient at the end has an odd number of contributing choices, hence at least one such history. Each gate is expanded at most once in this history. All selected nodes are actual earlier wires or the one gate being tested.

Orient the selected graph backwards from the tested gate. Remove the terminating type $L$ variables and their incident edges. Let $j$ be the number of selected ANDs at which neither input is low degree, including the tested gate if applicable. These are the only possible vertices with two outgoing edges in the remaining graph. A graph reachable from one root with at most $j$ such vertices has at most $j+1$ sinks, by counting edges. All selected type $W$ variables are sinks. If $j\ge J$ we have the first alternative after the endpoint adjustment below.

Suppose $j<J$. The monomial then has at most $J$ type $W$ variables and more than $B_0$ total signals. Let $p$ be the largest number of ANDs with at least one low-degree input on a directed segment between successive joins, or an end segment with no join. There are at most $2j+1$ segments needed to cover the graph away from the joins. Start at the root and just below the outgoing edges of each join, and follow the unique successor until reaching a join or stopping. Merging segments can be truncated at the first already covered vertex. An AND on a segment accounts for at most two removed low-degree variables. A NOT or XOR can contribute a selected low-degree variable only at the end of the segment. This proves the finite inequality
$$
                   B_0 < (j+1)+(2j+1)(2p+1).                    \tag{6}
$$
It follows that $p=\Omega_{\alpha,H}(n^{\alpha-\beta}/\log n)$.

**Endpoints and gate cost.** Only the root gate being tested can be marked among expanded gates. Every other expanded gate is unmarked. In a long segment, discarding the AND closest to the output suffices to leave each counted AND with a later AND descendant. For the join alternative one must also account for joins in parallel branches. Start at the root and follow the unique selected predecessor through XORs and NOTs until encountering the first AND. Every selected AND except that one has it as a later AND descendant. This also covers a tested root which is an AND. Removing at most one AND proves Theorem 1. $\square$

The logarithmic alternative can be phrased without asymptotic notation. If all segments are short enough to violate (6) for $j<J$, some expansion uses at least $J-1$ distinct unmarked nonterminal joins. Each such join combines two actual wires with no degree-$b$ polynomial on the chosen negative family, even if they can have small weighted descriptions.

### 3.1. A separate count when binary XORs are charged

With the same substitution proof, one can instead stop at arbitrary single products $A M$ of coefficient degree at most $b$, including raw inputs. Suppose in every contributing history the total coefficient degree at stopping wires is at most $d$. Count only binary XOR and NOT choices during the reverse calculation. A history with at most $a$ choices lies in a binary branching tree of depth $a$ once deterministic substitutions are suppressed. If every history ending in a nonzero monomial uses at most $a$ choices, there are at most $2^a$ such leaves. Discarding other histories is harmless because their monomials cancel. Each leaf gives one weighted term and the imposed model adds at most one. By (4) and the transfer corollary, $2^a+1>S_*$, forcing $\Omega_\alpha((\ln n)^2)$ distinct binary choices in a history. This statement concerns an implementation charging binary XORs and NOTs. It does not imply the same bound on ANDs with XORs free.

## 4. A control on the actual negative family

The last example of [Two closures, §7](two-closures.md) asks what happens if a proposed representation of a product of sums uses unrelated host rows. The formal probability bound in §2 gives an answer for unary tests even with polynomial coefficients. This distinction matters because (7) itself is a single product of disjoint pair tests in [Joint tests, §1](joint-tests.md).

Choose an integer $r$ with $b+(\ln n)^2=o(r)$ and $r=o(d)$, for example $r=\lfloor n^{(\alpha+\beta)/2}\rfloor$. On $2r$ distinct actual public rows use one nonconstant indicator per row to define $x_1,\ldots,x_r,y_1,\ldots,y_r$ and compute
$$
                          W=\prod_{\ell=1}^r (x_\ell+y_\ell).      \tag{7}
$$
The circuit takes $r-1$ ANDs and $r$ binary XORs. On the negatives alone every representation of $W$ by terms with arbitrary unary cores and coefficient degree at most $b$ needs more than $S_*/2$ terms, even allowing **every other row of the host** in both parts of every term.

Indeed, suppose there were at most $S_*/2$ terms. Add $W$ to the representation as one extra coefficient on an empty core. Its degree $r$ is below $d$, so the resulting test $P$ satisfies (2) and is zero on negatives. Fix the other rows to independent uniform formal letters. By §2 the expected number of completions on the $2r$ selected names where $P=1$ is at most
$$
                        q^{2r}\exp(-cd)=o(1).
$$
Hence some fixing makes the representation exact on the entire formal subcube of the selected rows. It is the same fixing for every completion.

Restrict each selected row to two symbols giving both indicator values. The $x$-by-$y$ matrix of $W$ is a permutation matrix of rank $2^r$ over $\mathbb F_2$. A unary core factors across the two sides. A coefficient of degree at most $b$ has matrix rank at most $\sum_{i=0}^b\binom ri$ by grouping the monomials on the $x$ side. Row and column scaling by the core cannot increase rank. Thus the sum has rank at most
$$
                    S_* \sum_{i=0}^b\binom ri = 2^{o(r)}
$$
since $b=o(r)$ and $\ln S_*=o(r)$. This contradicts the permutation rank.

Throughout this actual computation all wires have raw row degree at most $r$. Every quadratic readout has row degree at most $2r\le d$ for large $n$. If it vanishes on the negatives, §2 with a single empty core bounds its formal acceptance probability by $e^{-cd}$. A formally nonzero polynomial of degree at most $2r$ has formal acceptance probability at least $q^{-2r}$. To see this, fix all rows outside a monomial of maximum degree. Its coefficient persists, so at least one setting on its support works. As $q^{-2r}>e^{-cd}$, every such readout is zero everywhere. Consequently no positive is lost at any gate.

### 4.1. Both gate patterns can occur together without a loss

There is a stronger control on the same negative family. Set $r=\lfloor d/\sqrt{\ln n}\rfloor$, $t=\lceil(\ln n)^2\rceil$ and split the factors of (7) into a first half and $t$ further disjoint blocks, the latter as equal as possible. Compute the first half as a serial product of the affine factors. Compute each further block separately and multiply the block results into the first half one by one. The total is still $r-1$ AND gates. The rank proof above applies uniformly to every partial product here involving at least $\lfloor r/(3t)\rfloor$ factors. This number dominates $b+(\ln n)^2$ for the fixed $\beta<\alpha$. The upper size is $r=o(d)$. There are only polynomially many products, but uniformity actually follows from the host event itself.

Consequently the last quarter of the serial half already has $\Omega(r)$ consecutive unmarked products with low-degree second operands. Each of the $t$ final multiplications has two unmarked operands and is itself unmarked. All but the last supply another AND. In the reverse expansion of the final product stopped at marked wires, these parts are connected and present together. There are no XOR choices along those AND segments. The cut expression is nonzero. Otherwise the product would be zero on all negatives and would admit the zero representation, contradicting the rank bound above.

Thus one $O(r)$-gate computation exceeds **both** numerical thresholds of Theorem 1 and every positive still survives. What it lacks is (4) for a discrepancy at the end of those segments. Any argument using just the two counts loses this distinction.

## 5. Exact scope and checks

Equation (6) counts physical ANDs on a selected computation after earlier marked signals have been fixed to models. It is useful when many different parts of a circuit reuse polynomial descriptions on the negatives. The proof gives no upper bound on the number of joins of a general polynomial-size circuit. In particular a logarithmic number of joins, or a long path, is consistent with polynomial size. The negative family is a subset of the promised inputs. Hardness on it alone is used as a representation condition. The pivot itself is identically zero there.

Run `python3 -B checks/check_production_paths.py` with Python 3.10 or later and assertions enabled. The [accompanying program](checks/check_production_paths.py) checks the new finite steps on small instances. It includes a comparison against truth-table Möbius inversion of shared circuits, the count of distinct joins and segment lengths, weighted terms sharing their own row variables, the combined serial and block construction, and ranks of products of sums with extra variables. These experiments do not establish the asymptotic host statement or a separation of complexity classes.
