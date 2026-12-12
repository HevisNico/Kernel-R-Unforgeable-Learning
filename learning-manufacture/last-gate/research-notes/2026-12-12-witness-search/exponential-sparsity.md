# Kernel R · Exponential sparsity for the true pivot

*Proof for review · 12 December 2026*

## 1. The result and the boundary

All sums and products of bits in this note are over $\mathbb F_2$. Let $G=A_5$, let $h=(1\,2\,3)$, and take $n=60K$ with $K$ a power of two tending to infinity. A public row $E$ reports the ordered product $Y_E(z)$ of nine distinct positions in $z\in G^n$. The host is any fixed list of such rows. The bit is $f(z)=[z_i=e]$ at a fixed pin. Use the balanced words, with $K$ copies of each letter. The argument only needs the two slices $\Omega_e,\Omega_h$ with the indicated letter at the pin. Write $\mu_e,\mu_h$ for the uniform laws on those two slices.

Here sparsity means the number of conjunctions in an XOR representation. A conjunction with no tests has value one. Repeated occurrences of the same row are allowed. A row is a named ordered tuple, so overlaps between different rows are unrestricted.

**Theorem 1.** There is an absolute $c>0$ such that for every sufficiently large $n$ in this sequence, every exact representation
$$
          f(z)=\bigoplus_{j=1}^S
                 \prod_{E\in J_j}[Y_E(z)=a_{j,E}]                \tag{1}
$$
on the two balanced slices has $S\ge\exp(cn)$. This holds even with arbitrary row labels including the identity, arbitrary overlap, cancellations, and no length bound on a conjunction. It also holds with each singleton replaced by an arbitrary set of at most two letters. The bound is deterministic. If a public string occurs in both of the specified slices, there is no such representation.

Thus, when it exists, every extension of the true bit to the formal public cube has exponentially many nonzero monomials in the usual tensor basis of the constant and the 59 nonidentity indicators. This counts monomials after all Boolean simplifications on the formal cube. The minimum over extensions has the same lower bound.

There is a matching exponential order upper bound when the pin is identifiable. For each positive public string use one equality test for the full string and XOR them. The tests are disjoint and there are at most $60^n$ strings. Even in the 59-indicator basis an $\exp(O(n))$ upper bound holds. The span of all monomial evaluations on the promise contains the target, so a basis of at most $60^n$ evaluations suffices.

This resolves a distinction left by the control in Section 11 of [One host, one trace and two different outcomes at the final gate](batch-interactions.md). Its relabeled bit (23) is an XOR of a majority on $o(n)$ rows and polynomially many terms on a constant number of rows. The majority can be tabulated with $60^{o(n)}$ equality tests. **The relabeled bit admits a subexponential representation on the same host. Theorem 1 rules out such a representation of the true pivot.**

The next results allow additional acyclic computation and errors. Section 7 shows why the exponential count does not itself give an exponential gate lower bound.

## 2. A random pair of restricted domains

Let $C=\{e,h,h^2\}$ and $R=K/2$. Choose disjoint sets of frozen positions $F_e,F_h,F_{h^2}$ uniformly with $R$ members each, subject to $i\in F_e$. On the first side put letter $g$ on $F_g$. On the second side put $gh$ there. All other positions are free on both sides. A completion may be any word agreeing with the frozen positions on its side.

Define the two reference words $u_+,u_-$ by filling all free positions with $e$ and $h$, respectively. They are outside the balanced promise. They satisfy
$$
              (u_-)_j=(u_+)_j h,\qquad
              Y(u_+)=Y(u_-) .                                  \tag{2}
$$
Indeed their letters belong to the same cyclic group, and $h^9=e$. Their pins are different. The random frozen letters serve a second purpose. They destroy any specified long product of equality tests with high probability, even when many rows pass through the same positions.

For a conjunction $A$ as in (1), let $m(A)$ be the number of distinct hidden positions touched by its rows. This union size bounds its degree in the hidden letters. A hidden degree counts the number of distinct letter positions in a tensor monomial, over $\mathbb F_2$.

### 2.1. The estimate for one conjunction

**Lemma.** For all sufficiently large $n$, there is an absolute $\beta>0$ such that for $m=m(A)\ge4$,
$$
  \Pr[A\text{ is one on some completion on either side}]
                        \ \le\ 2e^{-\beta m}.                    \tag{3}
$$
The completion in this event need not be balanced.

Fix a side and substitute its pin letter. Select rows, adding a new nonpin position at each step, until their union outside the pin has size $w\ge m/1000$. This is possible since at least $m-1$ positions are available. We have $w\le m/1000+9\le K/8$ for large $n$. Ignore the other rows. During any exposure of the frozen marks on at most $K/8$ nonpin positions, the probability of each of the three specified frozen marks at the next position is at least $1/240$, since at least $K/4$ copies of each remain. This bound holds for either side.

We prove by induction on $j$ that for any family of constraints with at most $j$ variable slots apiece and union size $w\le K/8$, the probability of any compatible completion is at most $e^{-\beta_j w}$. Fixed group letters may be interspersed among the variable slots. All nonempty constraints still have distinct positions in their slots. Ignore constant constraints for this upper bound. An empty family has $w=0$.

Take a maximal collection of $\ell$ constraints with pairwise disjoint nonempty variable sets. In each, some all-frozen assignment to its slots falsifies the test. Indeed choose all but the last frozen mark arbitrarily. The last mark gives three distinct products, and the predicate accepts at most two. The probability of exposing the prescribed rejecting pattern is at least $p_j=240^{-j}$ conditionally on all earlier exposures. Therefore the probability of any completion is at most $\exp(-p_j\ell)$. For $j=1$ this gives the claim with $\beta_1=p_1$.

For $j>1$ let $H$ be the union of the selected variable sets, so $|H|\le j\ell$. Every remaining constraint meets $H$ by maximality. Enumerate all $60^{|H|}$ assignments of group letters to $H$. For each assignment ignore whether it agrees with the frozen marks there. Apply the induction hypothesis to the other positions under their original marginal law, **without conditioning on any marks in $H$**. The remainders with nonempty variable sets cover $w-|H|$ positions and have at most $j-1$ slots. This gives another upper bound,
$$
   60^{|H|}e^{-\beta_{j-1}(w-|H|)}
     \le\exp\big(-\beta_{j-1} w+j(\ln60+\beta_{j-1})\ell\big).
$$
Taking the better of the two bounds proves the claim with
$$
      \beta_j=\frac{\beta_{j-1}p_j}{p_j+j(\ln60+\beta_{j-1})}.
$$
Indeed the exponents agree when $\ell=\beta_{j-1}w/(p_j+j(\ln60+\beta_{j-1}))$. Taking $\beta=\beta_9/1000$ and summing the probabilities for the two sides proves (3). The constants are small and the conclusion is asymptotic.

The same proof allows any accepted set containing no entire translate $aCb$ for $a,b\in G$. This is the exact feature of the one-slot test used above.

### 2.2. Simultaneous restriction

Fix any list $\mathcal D$ of $S$ conjunctions, chosen after the host. For an integer $L\ge 3$ assume
$$
                       2 S e^{-\beta L}\le 1/4 .              \tag{4}
$$
With probability at least $3/4$, every member touching more than $L$ positions vanishes on **every** completion on both sides. Call the freezing good. Every remaining conjunction has hidden degree at most $L$ on the two domains. This reduction works simultaneously for the entire linear span of the list and for arbitrary coefficients multiplying the vanished terms.

## 3. Short parity identities on balanced completions

For every integer $0\le D<R$ and each side there is an odd list of balanced completions $T_\pm$ such that every binary polynomial $Q$ of hidden degree at most $D$ satisfies
$$
                   Q(u_\pm)=\sum_{z\in T_\pm}Q(z)
                         \quad\text{in }\mathbb F_2 .            \tag{5}
$$
The list length is at most $2^{464(D+1)}$. The construction can be randomized, without regard to the conjunctions, so that each individual leaf has marginal law $\mu_e$ or $\mu_h$ after averaging over the original freezing. No independence of the leaves is asserted.

**Construction.** Let $a$ be the smallest power of two strictly larger than $D$. It divides $R$, and $a\le2(D+1)$. On either side there are $n-3R=117R$ free letters initially equal to that side's reference letter. We must leave $R$ of them unchanged. For the other two letters in $C$ add $R$ copies each. For the 57 letters outside $C$ add $2R$ copies each. This takes $116$ stages of adding $R$ copies of a specified letter, in any fixed order.

At each stage select $2a-1$ disjoint packets of $R/a$ as yet unchanged free positions. This is possible even at the last stage since $2R$ unchanged positions remain then. Sum over every way of replacing all letters in exactly $a$ packets by the specified letter. Carry out later stages independently at each node, using its remaining positions.

As a function of the packet switches the degree is at most $D$, since each hidden position depends on at most one switch and repeated Boolean factors collapse. A monomial in $j<a$ switches occurs with parity
$$
                    \binom{2a-1-j}{a-j}\equiv [j=0]\pmod 2 .
$$
For $j=0$ use $(1+X)^{2a}=1+X^{2a}$. For $0<j<a$ the exponent is $a+(a-1-j)$ and the coefficient at $a-j$ vanishes. Hence summing over the chosen subsets reproduces evaluation with no replacements. Apply this equality backwards through all stages. The number of leaves is $\binom{2a-1}{a}^{116}\le2^{232a}$.

Choose ordered packets uniformly at every node. The construction including the initial freezing is invariant under every permutation of the positions other than the pin. Each leaf is balanced with the correct pin. This proves the marginal assertion by transitivity. The marginal assertion is used **before** conditioning on goodness. In particular, we bound the probability of a bad freezing and that of a list hitting an exception under the same unconditioned experiment, then add the bounds.

**A useful error estimate.** Given exceptional sets $E_+\subseteq\Omega_e$, $E_-\subseteq\Omega_h$ of total conditional mass $\eta=\mu_e(E_+)+\mu_h(E_-)$, the probability of hitting either list's exceptional set is at most $2^{464(D+1)}\eta$. In particular, if
$$
                     \eta<\tfrac12\,2^{-464(D+1)},               \tag{6}
$$
there is a good freezing for which both lists avoid all exceptions. The events need not be independent.

## 4. Sparsity and additional computation

For (1), take $L=R-1$ for large $n$. If (4) holds, choose a good freezing. The restricted expression has hidden degree at most $L$ on each side. Its two evaluations at the reference words agree since it is a common function of the public rows. By (5) exactness on balanced inputs makes the two values 1 and 0, a contradiction. Thus $S>e^{\beta(R-1)}/8$, proving Theorem 1.

The same proof allows each summand to have an additional multiplier $Q_j(Y)$ of raw row degree at most $b$ using **all** public rows. Use $D=L+9b<R$ in (5), since a row is a function of nine hidden positions and the two reference inputs are public collisions. For example $b\le n/3000$ and $L=\lfloor n/300\rfloor$ work for large $n$. Arbitrary binary linear combinations and cancellations are allowed. The multiplier can be constant one.

**Errors and shared gates.** Give the circuit every conjunction in $\mathcal D$ for free, along with all raw affine forms. Allow $r$ additional products of two current affine forms, with unrestricted reuse and a quadratic final readout. Write $b_0=\max(9,L)$. On a good restriction that readout has hidden degree at most
$$
                            D=(r+2)b_0 .                          \tag{7}
$$
To check the effect of reuse, for any span $V$ containing the constants let $V^j$ be the span of products of at most $j$ of its members. For $a,b\in V$,
$$
                       (V+\langle ab\rangle)^j\subseteq V^{j+1}.
$$
Each monomial needs the newest Boolean product at most once. Remove the products in reverse order. Thus if $D<R$, the error of the computation on the two pin slices must satisfy
$$
       \boxed{\quad\mu_e[\text{error}]+\mu_h[\text{error}]
                  \ge \tfrac12\, 2^{-464(D+1)} .\quad}           \tag{8}
$$
Otherwise choose the lists from Section 3 outside both error sets and argue as above.

In particular, choosing $L=O(1+\ln(S+1))$ to satisfy (4) proves the necessary tradeoff for exact recovery
$$
                   \boxed{(r+2)(1+\ln(S+1))=\Omega(n).}         \tag{9}
$$
For a polynomial list and a bounded number of subsequent products, the sum of errors is at least inverse polynomial. For $r\le n^{1-\varepsilon}$, $0<\varepsilon\le1$ fixed, an exact solver in this model needs $\exp(\Omega(n^\varepsilon))$ available conjunctions. A computation may have a much larger total number of gates to produce the initial list. Free access to it is an allowance in this result.

## 5. A necessary rank bound for any exact trace

One can charge the actual functions in an arbitrary trace, even if they have no syntactic decomposition into conjunctions. This version counts independent directions. It does not charge multiple copies of a shared value.

Let $\Omega=\Omega_e\cup\Omega_h$. For $b\ge9$ let $\mathcal B_b$ consist of functions on $\Omega$ admitting hidden degree at most $b$ **separately on each of the two slices**. Representatives on the full hidden alphabet can be chosen independently on the two sides. In particular $f$ itself belongs to $\mathcal B_0$. Write
$$
     M=\mathcal B_b+\sum_{A\in\mathcal D}A\,\mathcal B_b .
$$
Here $A$ denotes the value of the conjunction on the hidden word. This is a space for measuring representations of already computed functions. It is not a set of free inputs to the trace.

Let $V$ be the final span of 1, all public input indicators and all appended products of a trace of arbitrary length. For any exception set $E\subset\Omega$ write $G_*=\Omega\setminus E$ and
$$
 k=\dim\big((V|_{G_*}+M|_{G_*})/M|_{G_*}\big).
$$
If a quadratic readout on the trace is correct on $G_*$, then for every dictionary satisfying (4), with $D=(k+2)(b+L)$,
$$
 \boxed{D\ge R\quad\text{or}\quad
   \mu_e(E)+\mu_h(E)\ge\tfrac12\,2^{-464(D+1)}.}                \tag{10}
$$
In particular for **every** polynomial-size dictionary and fixed $b$, any exact trace needs $\Omega(n/\log n)$ independent directions outside $M$. With the empty dictionary there is no restriction event to check, so the proof allows $L=0$ and gives $(k+2)b\ge R$. Let $b$ be the maximum of 9 and the least representing degrees of all wires on either individual slice. Then $V\subseteq\mathcal B_b$ and $k=0$. Hence $b\ge R/2=n/240$. For large $n$ some wire of an exact trace must have hidden degree at least $n/240$ on at least one of the two individual pin slices.

**Proof.** Suppose both alternatives fail. Choose the freezing and the parity lists by (4)–(6). Traverse the trace in chronological order, retaining the products introducing new directions on $G_*$ modulo $M$ and earlier retained products. The inputs already lie in $M$. Exactly $k$ products are retained. For each skipped product choose one representation by an element of $M$ plus a binary combination of earlier retained products on $G_*$. Choose hidden polynomial representatives for each coefficient on each side.

Model the raw inputs by their actual products on the two restricted domains. Retained gates follow their actual product rule on the modeled operands. For skipped gates use the chosen representations on the appropriate side. Every modeled value agrees with the trace on the corresponding parity list, by induction. All the initially provided representatives of $M$ have degree at most $b+L$ after the restriction. Idempotence as in (7) bounds the degree of any quadratic in the modeled values by $(k+2)(b+L)$.

For each skipped gate, its modeled value plus the product of its two modeled operands vanishes on the whole parity list of its side. By (5) this discrepancy vanishes at the reference word on that side. Retained gates already follow their rules there. Thus, although the two representations of a skipped value might initially have had different reference values, both modeled traces **evaluate the actual circuit** at their reference words. Equality (2) forces identical outputs there. On the other hand (5) applied to the modeled readout forces the two different constant values of the target. This proves (10).

This chronological check is indispensable. Applying an ordinary degree lower bound directly to the target in $\mathcal B_b$ would give nothing since it is constant on each of the two slices.

## 6. The case of a loss with many detecting readouts

Call a quadratic readout sound when it vanishes on all negatives. A positive survives a trace if every sound readout vanishes there. A single loss consists of positives surviving immediately before a step and failing immediately afterwards.

Fix a dictionary and cutoff satisfying (4). Use $E=\varnothing$ in Section 5 and take $V$ immediately after any step. Let $\sigma(z)$ be the binary vector obtained by evaluating a basis of all sound quadratic readouts at $z$. Its zero set on positives is the survivor set. Suppose $t\ge1$ and
$$
                        D_t=(k+2t)(b+L)<R .                     \tag{11}
$$
For any polynomial $P$ of binary degree at most $t$ in the signature bits, with $P(0)=1$,
$$
                   \mu_e[P(\sigma)=1]\ \ge\
                             \tfrac12\,2^{-464(D_t+1)} .         \tag{12}
$$
Indeed, the product of at most $t$ quadratic readouts is in $V^{2t}$. The same backward elimination as in Section 5 bounds its modeled degree by $(k+2t)(b+L)$, charging the retained products once in total. The readout $1+P(\sigma)$ is zero on negatives. If (12) failed, its positive errors could be avoided by the lists of degree $D_t$, giving the same contradiction as in (10).

Two consequences clarify what remains after a first loss.

- If any one readout computes the bit exactly, take $P=1+\ell$ with $\ell$ its linear expression in the basis. Even $t=1$ in (11) is impossible.
- If the step eliminates every positive, no signature is zero on positives. But the image $\sigma(\Omega_e)$ must then have at least $2^{t+1}-1$ distinct nonzero values whenever (11) holds.

For the second assertion fix a good freezing and the parity lists of degree $D_t$. Every polynomial of degree at most $t$ in the signatures has the same parity sum on the two lists by the modeled evaluation at the common public input. The negative list consists of zeros and has odd length. Take the positive signatures with odd multiplicity and add the zero vector. This is a nonempty set annihilating every polynomial of degree at most $t$. If it had fewer than $2^{t+1}$ members, repeatedly split by a differing coordinate and retain the smaller nonempty side. At most $t$ steps isolate one member. The product of those affine tests contradicts annihilation.

For instance if $b$ and $k$ are bounded and the dictionary has polynomial size, a total loss would need $\exp(\Omega(n/\log n))$ different signatures. The dimension in bits can still be polynomial. A total loss need not make a single exact quadratic available. The conditional normal form in [One exact loss on the original inputs](one-exact-loss.md) would give both, assuming its inputs A and S.

## 7. A linear-size circuit with exponential sparsity and zero loss

The next control shows the precise limitation of this argument. It also checks the effect of allowing arbitrary extra raw rows while measuring every intermediate wire.

### 7.1. The computation and its lower bound

Take $m=\lfloor n/10000\rfloor$ rows with disjoint positions avoiding the pin and set
$$
          p_j=\prod_{\ell=1}^j [Y_{E_\ell}\in C],
              \qquad 1\le j\le m.                              \tag{13}
$$
A membership bit for $C$ is an affine combination of the initial indicators. All the prefixes cost $m-1$ ANDs.

For any dictionary satisfying (4), a good freezing can also be chosen with at least $m/2$ of these rows having their first position free. In fact each of the $m$ first positions is frozen with probability $(3R-1)/(n-1)\le1/40$. Markov's inequality and Section 2.2 give the joint event. Use the positive side. In each row with free first position, vary that letter between $e$ and some fixed $g\notin C$. For each switch reserve a different free partner outside the matching and give it the opposite value. Set all other free positions within the matching to $e$. There is room to complete the remaining counts to exact balance, since $9m<R$ and each frozen count is at most $R$. The same completion works throughout the switch cube.

All fixed factors in each chosen row lie in $C$. Its membership bit is one unless its own switch uses $g$, since $C$ is a subgroup. If $s$ rows have switches, $p_m$ therefore has degree exactly $s\ge m/2$ on the switch cube. Every member of $M$ in Section 5 has degree at most $b+L$ there. For $b+L<m/4$, even the prefix values corresponding to the last half of the switched rows are independent modulo $M$, since their degrees on the cube are distinct and larger than $b+L$.

Consequently $p_m$ alone needs $\exp(\Omega(n))$ conjunctions of the type in (1), even on the positive slice. Take $b=9$ and $L=\lfloor m/8\rfloor$ in the preceding contradiction. The whole prefix has $\Omega(n)$ independent directions beyond **every** polynomial-size dictionary with coefficients of fixed hidden degree. This example uses a three-letter test. It demonstrates why replacing “at most two” by “any proper subset” in the restriction lemma would fail. On a reference word every one of the membership tests in (13) passes.

### 7.2. Choosing the matching with no loss on a typical host

Take the host with $100n^2$ independent uniform ordered nine-tuples. Partition the hidden positions in advance into cells of 60 and reserve half the cells including the pin cell. Scan the rows, accepting one when its nine cells are distinct, unreserved and untouched by earlier accepted rows. Stop accepting after $m$ successes. Until that time the conditional success probability is bounded below by an absolute positive constant, so with probability $1-o(1)$ there are enough successes. Use them as the matching (13).

Join the nine cells of each success into a single group. Condition on the success indices and the values of the **index tuples** at the successes. The other tuples are independent. Each rejection before the stopping time is a uniform tuple conditioned on failure against a now fixed set of unavailable cells. Failure has probability at least $1/2$ since the first slot can hit a reserved cell. Thus its density relative to uniform is at most two. Rows after stopping have the original law. Each group has at most 540 positions.

For a set of $v$ outside rows define its defect as $9v$ minus the number of different groups hit other than the pin group. With conditional probability $1-o(1)$ the defect is at most $2v$ simultaneously for $v=1,2,3,4$. For fixed rows a defect of $2v+1$ costs $O_v(n^{-2v-1})$ by exposing slots and counting visits to the pin group or an earlier group, first in the independent uniform law and then multiplying by at most $2^v$. There are $O_v(n^{2v})$ choices.

Put one permutation of the alphabet in each original cell. Fix the pin cell with the chosen negative pin, and prescribe arbitrarily the products of the $m$ successful rows. Each ordinary group is independent of the others. Any one chosen position in it can carry any letter, since in a joined group the successful product can be restored at another of its nine positions in a different original cell.

For these prescribed products a quadratic readout of the prefix is a raw quadratic on the outside rows. We prove that if it vanishes on these balanced negatives, it vanishes on the entire formal outside cube. Use the tensor basis of row indicators and suppose there is a nonzero pair term for outside rows $E,F$. Let their defect be $a\le4$. On each side at least $9-a-2\ge3$ slots hit nonpin groups occurring only once in the pair. Indeed every unusable slot can be charged to the pair defect, except possibly one extra slot for each nonpin group repeated within that same row. The individual defect bounds the number of those groups by two.

Take simultaneous binary differences in **all** the private groups of the pair, changing the indicated letter in each. A term with just one of $E,F$ and a third row would need that third row to hit all private groups on the missing side. The triple defect would then be at least $a+9-a-2=7>6$. Two other rows would have to hit all at least $18-2a$ private groups, giving defect at least $18-a>8$ on the four rows. Terms of lower degree also miss a difference group. Only the chosen pair survives.

The repeated differences of each row span all 59 nonconstant indicator directions over $\mathbb F_2$. In the group algebra the augmentation ideal $I$ satisfies $I=I^2$ since the additive map $g\mapsto g-1\bmod I^2$ is zero on the generating three-cycles. Hence $I^j=I$ for every $j\ge1$. The row differences are products of single-letter differences with fixed invertible translations between them. Omitting the identity coordinate identifies $I$ with the 59-dimensional space. The surviving bilinear coefficient must therefore vanish, a contradiction. For a unary term at least five private groups are available by the single-row defect bound. A different row meeting them all would give pair defect at least five. The same differences remove each unary term, and the remaining constant is zero.

This is true for every prescription of the successful products. Thus the original readout vanishes on the entire public cube. No positive is lost anywhere along the prefix, even with access to all the other rows. The trace is normalized, since each appended product has a fresh formal monomial in distinct row predicates and a dependence on negatives would already be a quadratic identity before its gate.

## 8. Finite checks

Run `python3 -B checks/check_sparsity.py` with assertions enabled. The [independent implementation](checks/check_sparsity.py) uses only the standard library. The companion script named in the source was unavailable. The table gives results from this implementation.

| Component | Check |
| --- | --- |
| Collision and row constraints | All 19,683 nine-letter words in $C^9$ and 200 distinct translates $aCb$ |
| Intersecting rows | 3,522 reduction steps on 1,500 newly sampled families |
| Interpolation | 2,047 packet multiplicities and 126 complete balanced paths with 60 letters |
| Small complete parity tree | 1,225 leaves and all 2,048 nonconstant anchored monomials through degree three on the 12 free positions of a three-letter analogue |
| Signatures on four bits | Minimum supports containing zero have sizes 2, 4, 8 and 16 for orders zero through three |
| Compact expansion | 13 products generate a final switch function with 16,384 nonzero Boolean monomials on 14 switches |

The three-letter example takes $R=a=4$. Each of its two stages has $\binom{7}{4}=35$ branches. The monomial requiring the first four free positions to receive the first replacement letter has value zero at the reference but one on exactly 35 leaves. Its odd parity shows that the interpolation identity can fail at degree $R$.

These checks cover finite components of the argument. They do not prove the probability estimates for growing hosts. The induction in Section 2.1, the unconditioned marginals in Section 3 and the validation of skipped gates in Section 5 are the main steps for independent review.

## 9. What would still be needed

The exact pin forces both exponential sparsity and the rank obstruction (10). A short computation can generate both of these features without losing even one positive, as Section 7 proves. In particular a generic inequality bounding sparsity by a polynomial in the number of gates is false on the actual promise.

The unrestricted task is still to exclude a total first loss on the true pin at every polynomial budget along infinitely many sizes. Under the proposed exact-loss compilation it would suffice to exclude a total first loss with an exact final readout. The present arguments do not exclude traces with a large number of independent high-degree states. No separation of complexity classes follows from the exponential count here.
