# Kernel R · Nine slots and one exact loss

*Research note for independent review · 12 December 2026*

The [compiler and verification guide](checks/slots/README.md) reproduces the nine-slot construction. A [separate coefficient argument](six-pulse-slots.md) reduces the number of pulse slots to six under the same independent-mask premise.

## 1. Research summary

**The question.** On the random nine-letter host, does a single law on true positives put mass strictly below $1/r$ on every individual gate loss in every trace of length at most $r$? The intended budgets are $r=n^d$ for each fixed integer $d\ge1$.

This note proposes a proof of the compiler hypothesis S in [One exact loss on the original inputs](one-exact-loss.md) [O, §2]. The construction is independent of the earlier compiler cited there. It allows extra observations chosen after the prefix. All the intermediate products of the new construction are visible.

### The main implication

Let $\delta_r$ be the minimax loss in [G]. On the host event proved in Section 9, for each fixed $d$ there is a fixed $D(d)$ such that for every sufficiently large relevant size,

$$
  \boxed{\quad\delta_{n^d}\ge n^{-d}
       \quad\Longrightarrow\quad
       \delta_{n^{D(d)}}=1.\quad}                                      \tag{1}
$$

The right side has a concrete witness. One trace keeps every positive alive before its last AND and then computes the exact bit by a quadratic readout. The prefix also preserves the quadratic test after fixing any $t=\lfloor c\sqrt n/\ln n\rfloor$ public rows, for some sufficiently small absolute $c>0$. The same trace works on all these restrictions.

### What is new in the argument

Sections 2–6 build a circuit with independently varying auxiliary bits. A four-product identity preserves first and second moments in a precise sense. Two applications lower a quartic to a cubic. A directed triangle compresses a sum of quadratics. A separate construction collects all cubic terms into one. Every logical gate ends with a fresh representation of bounded length.

Sections 7–8 replace the independent bits by nine logarithmic-length inputs, called slots. They account for every unary function of each slot. Sections 10–13 adapt the public table and gluing argument of [O] to remove all auxiliary inputs at once. Section 14 gives the minimax reduction. Sections 15–18 reduce the open step to the production of a single linear form. The reference function it must match on negatives has bounded row degree and can be fixed before seeing the circuit.

Sections 19–20 address a separate question from [A cubic identity for the choice and the true pin](choice-and-the-true-pin.md) [A] about the selector in PR #63. A supplied valid selector can require exponentially many anchored XOR terms even when two anchored calls suffice with Boolean OR. Section 21 gives the checks and links.

> **Open step.** Equation (1) is an amplification implication. It leaves open whether the trace on its right can exist at polynomial cost. Proving that it cannot, with the quantifiers in Section 18, would give the requested bound. The present paper does not establish that bound for unrestricted polynomial traces or separate P and NP.

## 2. Quadratic transfer with extra observations

Work over $\mathbb{F}_2$. Let $x$ be a vector of public Boolean coordinates on a finite domain $X$. Write $N$ and $P$ for the negative and positive populations, assumed disjoint and nonempty. An observed list always includes 1. Its span is $V$, and $V^2$ is the span of pairwise products. A trace appends products of any two current linear combinations. Affine operations, reuse and the quadratic readout are free.

A positive survives when every member of $V^2$ vanishing on $N$ also vanishes there. Equivalently its vector of pairwise products is in the binary span of the negative vectors, by finite-dimensional duality. Write $H_N(V)$ for the survivors. The loss of a gate is the set difference between successive survivor sets. For a law $\mu$ on $P$,

$$
     \delta_r=\min_\mu\ \max_{\mathcal T,j}\ \mu(L_j(\mathcal T)),
       \qquad 1\le j\le|\mathcal T|\le r .
$$

The maximization uses traces increasing linear rank on $N$ at each step. Section 14 deals with normalization. The original law is used throughout a trace. Include the empty loss to cover an empty family.

### Proposed Theorem 1. The slot compiler

Given any fan-in-two Boolean circuit on $x$ of size $s$, there is a polynomial-size prefix with nine additional slots of $O(\log(s+2))$ bits each. One last product permits a quadratic readout equal to the circuit output for every $x$ and every slot setting. Let $W$ include $1,x$, all prefix wires and every unary function of each individual slot, using indicator bases.

For arbitrary subsets $N',P'\subseteq X$ and any finite list $Z(x)$, suppose every quadratic in $(1,x,Z)$ vanishing on $N'$ vanishes on $P'$. Then every quadratic in $(W,Z)$ vanishing on $N'$ at every slot setting vanishes on $P'$ at every setting. The prefix depends only on the circuit. Even the choice of $Z$ may be postponed. This is the property required in [O]. If 28 slots are requested, 19 can be left unused. Fix the unused settings when applying the nine-slot result.

### The local sufficient condition

Fix an old state $x_*$ and a target setting of the new bits. For each old state $x$, take a binary combination of new settings, of total weight one. Require a point mass at the target when $x=x_*$. Write $E$ for summation with these weights. The requirement on new wires $w_i$ is

$$
           E w_i\in V,\qquad E(w_i w_j)\in V^2.                    \tag{2}
$$

Here $V$ is the old span. All old quantities are fixed during summation. A mixed product with any extra old observation therefore also has the required degree. Applying $E$ to a vanishing quadratic, transferring on the old domain and evaluating at $x_*$ proves the implication. Such extensions compose by applying the last summation first. These are binary weights, with no positivity assumption.

## 3. Four observed products for one masked pair

Use $a,b$ for arbitrary elements of the old span. Supply four fresh independent bits $u,v,r,s$. The term independent means that every assignment is available on every old input. Compute four product wires

$$
  p=(a+u)b,\qquad q=(b+v)u,\qquad g=(u+r)v,\qquad h=(v+s)r .
$$

Set $d=p+q+g+h$. Direct cancellation gives

$$
                         \boxed{ab=d+rs.}                         \tag{3}
$$

The bits $r,s$ will connect different copies. The product $rs$ on the right is a formal term in a representation. Making it a wire at this point could expose $ab$ as a linear observation.

### Lemma 2. A lift with constant means at the two outputs

Condition (2) holds for the entire displayed list and the four fresh bits. Moreover $Er=r_*$ and $Es=s_*$ can be required as constants on the old domain. A star denotes evaluation at the target.

**Proof.** For each old state specify squarefree moments of the four fresh bits. Take

$$
\begin{gathered}
 Eu=a+a_*+u_*,\quad Ev=v_*,\quad Er=r_*,\quad Es=s_*,\\
 E(uv)=b Eu+q_*,\qquad E(rv)=E(uv)+g_*,\qquad E(rs)=E(rv)+h_* .
\end{gathered}
$$

Set every other moment to its value at the target, including $E1=1$. The squarefree monomials form a basis on a Boolean cube. Explicitly, the parity sum over all assignments supported within $S$ extracts the coefficient of the monomial on $S$. Thus any moment specifications determine weights. At $x_*$ these are exactly point evaluation.

Now $Ep=(a_*+u_*)b$ and $Eq,Eg,Eh$ equal the corresponding target values. All first moments are affine. All second moments are functions of the two bits $a,b$ alone for fixed targets. Every such function lies in the span of $1,a,b,ab$. This proves (2), even if the two input bits satisfy arbitrary relations. ∎

### Parallel use

When several modules take their inputs from the same old list, use the product of their binary weights conditional on the old state. An observation in one module times one in another has expectation equal to the product of their two affine means. This proves (2) for the combined list. The means of all designated output bits are constant. The following two sections check the additional products between modules separately.

> **A control.** In the finite test, adding $rs$ as a wire gives quadratic ranks 67 and 69 on a restricted and a full domain. Without that extra wire the four-factor construction in Section 4 has equal ranks 201 and 201 on the same pair of old domains with its fresh settings.

## 4. A quartic and a directed triangle

### Four factors become at most three

Apply (3) independently to $ab=d+rs$ and $ce=f+tu$. Add just one product wire $v=rt$. The old four-factor term has the representation

$$
             abce=df+dtu+rsf+vsu.                                 \tag{4}
$$

To verify (2), $Ev$ is constant by independence. For an observation from the first module, the expectation of its product with $v$ is a second moment from that module times the constant $Et$. For the second module exchange the roles. A product with an old observation is immediate and $v^2=v$. This proves the required extension.

In an expression of degree at most six, replace any four factors of a term using (4) and retain the other factors. The maximum length on each resulting branch decreases by at least one. After at most three levels a term gives at most $4^3$ terms of degree at most three. The new wires persist and can all be observed. Each application is valid relative to the entire current list.

### Three quadratic terms become two

For $i=1,2,3$ use independent copies of (3) on the three pairs $a_i,b_i$. Append

$$
                   r_1s_2,\qquad r_2s_3,\qquad r_3s_1 .
$$

Let $d'$ be the sum of these wires and $d_1,d_2,d_3$. Then

$$
 \sum_{i=1}^3 a_i b_i
       = d'+(r_1+r_3)(s_1+s_2)+(r_2+r_3)(s_2+s_3).                \tag{5}
$$

In fact expanding the two products on the right gives the three diagonal terms $r_i s_i$ and exactly the three cross terms above. The latter cancel in $d'$.

Each added wire has constant mean. Its mixed moments with any earlier observation have degree at most two by the argument for (4). In the product of two distinct added wires, only one module can occur twice. The other two give constant means. The repeated module contributes a moment of degree at most two. This proves (2). The orientation of the triangle ensures this count. No assertion about necessity of this orientation is required.

Repeatedly replacing the last three quadratic terms by (5) leaves two products plus a linear expression. Pad a short list with zero terms to length three so that the last operation is always performed. Both pairs of final factors then consist of sums of fresh bits from that last operation. They have no dependence on earlier mask settings. All dependence on the old argument outside the two products is carried by the linear expression.

## 5. One triple is enough for a whole list

Consider a list of terms $a_i b_i c_i$ on the old span. Use a separate unit for each $i$. Within the unit apply (3) twice, the second time using a bit supplied by the first module,

$$
 a_i b_i=d_i+r_i s_i,\qquad s_i c_i=e_i+t_i w_i,\qquad
 a_i b_i c_i=d_i c_i+r_i e_i+r_i t_i w_i .                       \tag{6}
$$

All $r_i,t_i,w_i$ are fresh bits. An empty list can be padded with a zero triple.

### The moments that permit interactions

Within a unit use composition. Given the first module state, apply the second lift with its target input $(s_{i*},c_{i*})$ and its target fresh bits. Then apply the first lift. This takes first moments to affine functions and second moments to quadratics. In addition

$$
 \begin{aligned}
 &E r_i,\ E t_i,\ E w_i \text{ are constant},\\
 &E(r_i t_i),\ E(r_i w_i) \text{ are constant},\qquad
      E(t_i w_i)\in V .
 \end{aligned}                                                    \tag{7}
$$

Indeed the second lift has constant means at $t_i,w_i$. Its conditional expectation of $t_i w_i$ equals $s_i c_i$ plus the affine conditional mean of $e_i$. The first lift sends $s_i c_i$ to $s_{i*}c_i$. Squares of these bits also have constant means.

Use product weights across units. We may include every cross product of designated bits from distinct units. A cross wire times an internal observation has degree at most two after summation, since only one unit can be repeated. In two cross wires, a unit occurring once contributes a constant and a unit occurring twice contributes at most an affine function by (7). There are at most two repeated units. This proves (2) also for these wires.

### The aggregate identity

Write $R=\sum r_i$, $T=\sum t_i$, $U=\sum w_i$. Compute $p_i=r_i(T+t_i)$ and $q_i=r_i(U+w_i)$, which are sums of permitted cross products. It suffices to observe the two aggregate products per unit. Then

$$
 \boxed{\displaystyle
 \sum_i a_i b_i c_i= R T U+
     \sum_i (d_i c_i+r_i e_i+p_i U+q_i t_i).}                    \tag{8}
$$

The term $p_i U$ removes all triples $r_i t_j w_k$ with $j\ne i$. The term $q_i t_i$ removes precisely those with $j=i$ and $k\ne i$. Only the diagonal remains. Thus a list of cubics becomes one fresh triple and a list of quadratic corrections. Apply Section 4 to the corrections together with any original quadratic terms.

## 6. Resetting the dependence on earlier bits

Represent a logical bit $F$ by eight linear forms in the available physical wires. Their meaning is

$$
                        F=b+A B+C D+R T U.                       \tag{9}
$$

The last seven forms will be sums of bits from the current node's own fresh block. All individual physical AND outputs remain in the observed list.

### One logical node

Use a fan-in-two XOR and AND circuit, implementing a complement by XOR with one. A raw input or constant initially has just its linear term. To process an XOR, concatenate the incoming representations. To process an AND, expand the product of the two representations. There are at most 16 terms, each with at most six factors. These are formal identities used to choose gates. No product of unmasked logical inputs is needed as an intermediate wire.

Use (4) until the degree is at most three. Apply (8) to the cubic list and (5) to the resulting quadratic list. Retain the sum of all linear corrections as $b$. With the padding conventions above this always gives (9), with fresh final factors. If the circuit has no internal node, apply the same procedure to its output.

The node uses a bounded number of products and fresh bits, since $16\cdot4^3$ bounds the length after degree reduction, (8) is linear in that length and (5) removes one pair per application. The absolute bound can be large. Denote the number of logical nodes by $s$ and pad each node's fresh block to the maximum width $B$ of a node. Here $B=O(1)$ independently of $s$.

### Why the blocks remain local

Fix the raw input. The seven final factors in (9) depend only on the current block. Since $F$ is the actual logical value regardless of the auxiliary bits, the identity forces $b$ itself to depend only on this block as a function. This assertion concerns the outgoing interface. Internal wires can still involve both parents.

Every product wire inside a node is consequently a function of at most three blocks, the node's block and those of its two immediate parents. All XOR intermediates are in the span of the product wires, raw inputs, constants and mask bits. Thus every linear observation has block degree at most three and every quadratic at most six, for each fixed input. Block degree counts the distinct blocks used in a summand.

By composing (2), quadratic transfer holds for the entire prefix with all independent block settings and any old extras $Z(x)$. One final product $RT$ makes (9) a quadratic readout. The next step is to retain this transfer while observing the functions that supply the bits. Independence of a few random coordinates in probability would not establish a parity identity.

## 7. Nine slots and all their unary observations

Let $\mathcal M=(\mathbb{F}_2^B)^s$ be the space of independent blocks. Call a vector supported on at most one block a pulse. One slot supplies an index and a $B$-bit payload. The map $p$ writes the payload into the indicated block and zero elsewhere. Unused indices map to zero. Fix a zero code $0$ and use

$$
                            m=\sum_{j=1}^9 p(\lambda_j).
$$

The alphabet size of a slot is polynomial. Indicators of a slot index can be built by successive binary splits. Multiplying each indicator by the desired payload bit and taking XORs supplies the masks. Every generator wire is unary in one slot or a sum of such terms. Formula (9) is correct even when the nine slots choose only a few nonzero blocks.

### Two facts about degree

A sum of functions on at most $h$ blocks per term is determined by the settings with at most $h$ nonzero blocks. Expand in the tensor basis anchored at the zero state of each block, or take mixed differences from zero on each subset of at most $h$ blocks. Translations and differences preserve this upper bound. Separately, a Boolean function with vanishing differences in every $k+1$ distinct bit directions at every background has ordinary multilinear degree at most $k$. Apply the differences to any maximal monomial of larger degree to see this.

### Removing slot-dependent coefficients

Write $U(x,m)$ for the independent prefix including all mask bits and $Z(x)$. Suppose a quadratic in the enlarged list vanishes on $N'$ for all slot settings. It has the form

$$
     F=Q(U)+\sum_{j=1}^9 L_{j,\lambda_j}(U)+C(\lambda),            \tag{10}
$$

where $L_{j,a}$ are linear with $L_{j,0}=0$, and $C$ is a sum of functions of at most two slots each. Absorb the zero-code terms into $Q$. The case $N'=\varnothing$ is immediate since raw transfer then forces $P'=\varnothing$.

Change the codes of two slots in two ways with the same sum of pulses $m_0$. Let $L$ be the sum of the four corresponding linear forms. Subtract the two identities on $N'$. Terms in $C$ missing both changed slots cancel. With $z$ the sum of the other seven pulses, we have

$$
             L(U(x,m_0+z))=c+\sum_{\ell\ \mathrm{remaining}}
                                  c_\ell(\lambda_\ell).           \tag{11}
$$

The right side is independent of $x$. Two further distinct slots can vary between zero and any bit directions. Their mixed difference kills the right side. The five slots left can supply every background supported on at most three blocks. The degree-three fact above, after translation by $m_0$, makes the mixed difference vanish everywhere.

## 8. Recovering a common quadratic on masks

For each $x\in N'$, the left side of (11) is therefore affine in the individual mask bits on all of $\mathcal M$. Its values at $m_0$ and at $m_0$ plus any unit vector are common to all these $x$, by (11). The affine function is the same. Subtract it from $L$. This is an independent-prefix linear identity, so Section 6 transfers it to $P'$ for every $m$.

### An additive map on each block

Take equivalence classes of linear observations on $(N'\cup P')\times\mathcal M$ modulo affine functions of the mask bits alone. By (11) the class of $L_{j,a}$ depends only on the pulse. Indeed move a pulse between two slots, leaving the other code zero, or change its code without changing its value. This also handles duplicate encodings of zero. Within one block compare pulses $p,q$ in separate slots to $p+q,0$. The class is additive on that block.

For each mask bit $i$, choose a representative $L_i$ of the class at its unit vector. Consequently each $L_{j,a}$ equals the sum of the $L_i$ selected by $p(a)$, up to a mask-only affine form depending on $j,a$. In (10) the main sums give $\sum_i m_i L_i(U)$, a quadratic in the independent observations. The affine errors give a function of slot degree at most two since each $m_i$ is a sum of unary functions. On both populations we now have

$$
                        F=Q'(U)+C'(\lambda),                      \tag{12}
$$

with $C'$ of slot degree at most two and $Q'$ independent of the slot decomposition.

### Why nine suffice

On $N'$ the function $Q'(U(x,m))$ has block degree at most six. For any three distinct bit directions, vary three slots between zero and the respective unit pulses. The third difference of $C'$ is zero. The other six slots supply every background with at most six nonzero blocks. By Section 7 the third difference vanishes on the whole mask space, even for directions within one block.

It follows that $Q'(U(x,m))$ has ordinary bit degree at most two in $m$. It agrees on $N'$ with a single quadratic $q(m)$ independent of $x$, because the values at bit weights at most two determine it and are prescribed by (12). Apply independent-prefix transfer to $Q'(U)+q(m)$. It vanishes also on $P'$ for all $m$. Finally $C'(\lambda)=q(\sum p(\lambda_j))$ on all slot settings by any one negative point. This proves Theorem 1. ∎

> **Order of choices.** The forms $L_i$ and the auxiliary quadratic $q$ are selected only in the proof of transfer. They create no new gates. The prefix is identical for every extra observation list, every restriction and every tested quadratic.

## 9. Raw transfer on many restrictions

Take $G=A_5$, $60\mid n$, and $100n^2$ independent public row names, each sampling nine distinct positions in $[n]$ uniformly in order. A word $z\in G^n$ gives an ordered product in each row. Let $X=G^{100n^2}$ with 59 nonidentity indicators per row. The pivot bit is $[z_i=e]$. Use balanced words with $n/60$ copies of each letter, or a larger identifiable promise containing them. The transfer proof uses balanced negatives. Fixing an identity at the pivot instead gives the same raw conclusion for balanced positives.

### The expansion argument from [C, Section 8]

With high probability every polynomial of row degree at most $D_0=\lfloor R/(10\ln n)\rfloor$ vanishing on the negatives vanishes on $X$, where $R=\lfloor c_0\sqrt n\rfloor$ for small absolute $c_0$. Here and below a row polynomial uses the tensor basis of 1 and the 59 indicators. Partition positions into cells of 60 in advance. Fix a permutation of letters with nonidentity pivot in its cell. Every other cell can take any permutation independently.

Write $U(J)$ for the nonpivot cells visited by $J$. With $\varepsilon=1/\ln n$, failure of $|U(J)|>(6+\varepsilon)|J|$ at size $v\le R$ requires $(3-\varepsilon)v$ repeat or pivot hits. Each conditional slot cost is at most $Cv/n$. Counting names and patterns gives $(C n^{-1+\varepsilon}v^{2-\varepsilon})^v$. The base is uniformly $o(1)$ up to $n^{1/4}$, then at most $1/2$ for small $c_0$. Sum over $v$.

For a set of row names $|B|\le D_0$ take the largest maximizer $K(B)$ of $6|J|-|U(J)\setminus U(B)|$ with $|J|\le R$. Comparison with $B$ gives $\varepsilon |K|<3|B|$ for nonempty $K$. Two maximizers fit together. Supermodularity gives a largest one and it contains $B$. Each nonempty set disjoint from $K$ with admissible union adds strictly more than six cells per row on average. Hence a row touching three cells of $U(K)$ belongs to $K$. Inclusion $B'\subseteq K$ gives $K(B')\subseteq K$ by adding $K(B')\setminus K$ to $K$. This costs at most as many new cells as adding it to the intersection in the score for $B'$, where the gain is nonnegative.

Choose a maximal occurring closure in a nonzero polynomial. Keep its nonzero supports and start with $I=\varnothing$. Until $K(I)$ reaches the chosen closure, the union of kept supports outside $K(I)$ is nonempty. It has more than three times its size in new cells met only once, by twice the expansion minus nine times the size. Choose a row with three such cells for differences. Add it to $I$ and keep only supports containing it. The closure strictly increases and $I$ stays in a kept support. Every support hitting all chosen cells has a closure containing each selected row by the three-cell rule. It therefore contains the chosen closure and equals it by maximality. Discarded supports in that class miss a chosen cell.

Excluded terms cancel in the differences. Expand the kept terms in indicators on $I$. Some coefficient is nonzero for some assignment on the other kept rows. Realize it by peeling those rows at private cells and solving backwards, using expansion on every subfamily. They avoid the chosen cells. The three differences per selected row span all 59 directions. Indeed in $\mathbb{F}_2[G]$ the augmentation ideal $I_G$ equals $I_G^2$, since $g\mapsto g-1\bmod I_G^2$ is additive and 3-cycles generate. Thus $I_G^3=I_G$ and fixed interleaved factors can be absorbed by translation. Each varying letter is available in its own cell. A mixed difference detects the nonzero coefficient. Constants are immediate.

On fixing any $t=\lfloor D_0/2\rfloor$ rows or fewer to any values, multiply by that cylinder indicator to obtain the same transfer on the remaining formal cube through degree $D_0-t$. One host event gives every such restriction.

## 10. One prefix on the original public input

**Proposed Theorem 3.** On the event in Section 9, any polynomial-size circuit for a Boolean function $f$ on $X$ admits a polynomial-size trace on the original inputs. One final AND gives an exact quadratic readout of $f$ everywhere on $X$. Before that AND, for every cylinder $B$ fixing at most $t$ rows, a quadratic vanishing on $N\cap B$ vanishes everywhere on $B$. In particular, if $f$ solves the promise, the last gate alone loses all positives.

Sections 10–13 adapt the table argument of [O, Sections 3–7]. We give details to specify exactly how Theorem 1 is used. We increase the number of repetitions and exclude those touched by the restriction. All restrictions share one choice of tables.

### The public generator

Let $K=9$ and bound each slot alphabet $\Lambda_s=\mathbb{F}_2^{m_s}$ by $M=\operatorname{poly}(n)$. First decode a vector $z_s\in E_s=\mathbb{F}_2^{4m_s}$ to $\lambda_s$ using $\phi(a,b,c,d)=ab+cd$ per bit. Both fibers affinely span the four-cube. The zero fiber contains zero and the four unit vectors. In the one fiber take $1100,1110,1101,0011,1011$. Products give the same property for the whole decoder $\Phi_s$.

Take $q=n$ repetitions and a power of 16 with $n^C\le L<16n^C$ for a large fixed exponent $C$. Each repetition $j$ and slot $s$ uses an address $a_{js}\in[L]^2$, supplied by $g=2\log_2 L$ nonconstant binary predicates on separate public rows. Use distinct names throughout. This needs $qKg=O(n\log n)$ rows. Choose independent uniform tables $h_{js}:[L]^2\to E_s$ and set

$$
  v_{js}=h_{js}(a_{js}),\qquad z_s(x)=\sum_j v_{js},\qquad
                   \lambda_s(x)=\Phi_s(z_s(x)).
$$

Compute row and column indicators by binary trees. For each table row $b$ and payload bit $h$, compute the product of its row indicator and the sum of column indicators selecting a one. Its value is

$$
                [\operatorname{row}(a_{js})=b]\,(v_{js})_h .       \tag{13}
$$

The observations before decoding are spanned by the indicators and (13). Call this formal list $\Gamma$. Each entry has raw row degree at most $g$ when the tables are fixed. Its syntax uses the address and the supplied payload, independently of the as yet unchosen entries.

The inner sum selecting a one is a linear combination of column indicators, even if its coefficients are chosen using the entire table. This distinction lets us count the formal expressions in Section 11 before revealing the table entries. The trace uses $O(qKL(1+\log M))$ generator products and polynomially many products for the decoder and the compiler.

## 11. Why the count omits generator quadratics

Let $\bar W(x,z)$ contain the prefix $W(x,\Phi(z))$ and all unary indicators of individual $z_s$. This includes the decoder products in its span. Write $D_*$ for its length. Both $D_*$ and $M$ have polynomial bounds independent of the address exponent $C$. Before the last gate a readout is

$$
     F=T+S_0,\qquad T=Q(\bar W)+\sum_{\gamma\in\Gamma}\gamma L_\gamma(\bar W).
                                                                    \tag{14}
$$

Here $S_0$ is quadratic in the generators, $Q$ is quadratic and the $L_\gamma$ are affine. Soundness in this section means $F=0$ on $N\cap B$. There are at most $2^b$ formal choices of $T$, where $b=D_*^2+D_*|\Gamma|$, including 1 in the lists as needed.

Work inside a fixed cylinder $B$. At least $q-t$ repetitions have no address row fixed. For one such $j$, fix every other table and $T$. On $a_j=\tau$ replace the $K$ entries of repetition $j$ by arbitrary values $v$. Define $B_{\tau,v}$ as the restriction to this formal cell of a row-degree $\le2g$ representative of the resulting $T$ on its negatives, if one exists. Uniqueness follows from Section 9 by multiplying by the cell indicator of degree $a=Kg$. Absent entries get a placeholder zero. Soundness forces presence and equality to $S_0$ on the formal cell at the actual entries $v^*(\tau)$.

Call an address tuple good if all entries exist and on the cell

$$
     B_{\tau,v}(x)=b_0(x)+\sum_s b_s(x,v_s)+
                             \sum_{s<l} b_{sl}(v_s,v_l).           \tag{15}
$$

The constant and unary coefficients have representatives of degree at most $2g$. The last ones are constant in $x$. Test by differences in three slots from zero at all remaining slot settings. If they vanish, the anchored expansion has only constant, unary and pair terms. Test the latter for independence of $x$. Pair each slot's addresses into fixed pairs. Each bad tuple permits a prescription of at most $K+3$ independent entries that prevents soundness for every $S_0$.

For an absent entry prescribe it. For a nonzero triple difference switch the three addresses to their partners, obtaining eight corners on the formal cube. Carry the witness background across these switches. The sum of $S_0$ cancels since each term misses an address. The sum of the eight representatives as a function of table entries is nonzero because differencing in the three original entries retains only the original corner and its witness.

For a two-slot difference varying with $x$, take the two witness backgrounds in the same cell. Use the same address switches on the two squares. Only products seeing both switched addresses survive within each square, and these are identical across backgrounds. Their sums cancel. Differencing the sum of representatives in the two original entries gives the disagreement. In either case a nonzero prescription contradicts soundness. Realizing a placeholder already contradicts presence.

## 12. Simultaneous tables and the decoder correction

Set $\ell=L^{5/4}$, $\eta=M^{-4(K+3)}$. If $\ell$ bad tuples use disjoint address pairs in every slot, choose such a collection before revealing the active tables. The exclusion events of Section 11 are independent conditional on the other tables and each costs at least $\eta$ in probability. A union bound over all cylinders, eligible $j$ and expressions $T$ gives failure probability at most

$$
                 61^{100n^2}\ q\ 2^b\exp(-\eta\ell)=o(1).
$$

Indeed $|\Gamma|=O(qKL(1+\log M))$ and $L^{1/4}$ beats the fixed polynomial factors for large $C$. All tables can also be required to be surjective by a union bound of $qKM^4\exp(-L^2/M^4)$. Fix these tables once. For a sound readout and each untouched $j$, a maximal disjoint collection of bad tuples gives exclusion lists of at most $2\ell$ addresses per slot. Avoiding these lists defines a nonempty region $Y_j$ consisting only of good tuples. Write $Y$ for the union over untouched repetitions.

### A change of target that does not change the left side

Fix a reference $z^0$ and let $C_0$ be the event $z(x)=z^0$ inside $B$. Its indicator has degree at most $e=g\sum_s4m_s$, since a bit is a sum of degree-$g$ lookups. For each target $\lambda$ use product weights on $\Phi_s^{-1}(\lambda_s)$ with mass one and mean $z_s^0$, possible by affine spanning. At the reference target $\lambda^0=\Phi(z^0)$ use point evaluation. Write $\mathcal A_\lambda$ for this summation. Form

$$
 T^\sharp(x,\lambda)=\mathcal A_\lambda Q(\bar W(x,z))+
   \sum_{\gamma\in\Gamma}\gamma(x)\,\mathcal A_\lambda L_\gamma(\bar W(x,z)).
                                                                    \tag{16}
$$

This is quadratic in $W(x,\lambda)$ and actual generators. On a decoder fiber $W$ is fixed, unary averages remain unary in the corresponding slot, and distinct slots factor.

On $C_0\cap\{a_j=\tau\}$ offsets are fixed. To impose $z$ set the active values to $v^*(\tau)+z+z^0$. In (13) this changes the coefficient of an affine form by a fixed indicator times $z_{s,h}+z^0_{s,h}$. Its average times any $W$ term, constant or unary on a different slot vanishes. A unary term from the same slot can leave a correction depending only on $\lambda_s$, zero at the reference. Include the sum of those corrections in the average of $B_{\tau,v^*(\tau)+z+z^0}$ to obtain $P_{j,\tau}(x,\lambda)$. By (15) its constant and unary coefficients admit degree-$2g$ representatives and its pair coefficients are independent of $x$. On negatives of this good reference cell it equals (16) for every target.

## 13. Extending across all exceptional points

Let $J$ be the untouched repetitions. Inside $B$ put

$$
  A_j(x,\lambda)=[C_0]\sum_{\tau\ \mathrm{allowed}}
                         [a_j=\tau]P_{j,\tau}(x,\lambda).
$$

Its degree for fixed target is at most $d_0=e+a+2g$. On negatives in $Y_j\cap Y_k$ the two expressions agree by (16) or are both zero. Multiply their difference by $[Y_j][Y_k]$. Its degree is at most $d_0+2a\le D_0-t$, so Section 9 gives agreement on the entire formal intersection.

For each $j\in J$ reset its address rows to a fixed state in $Y_j$ by $S_j$. These operations commute and stay inside $B$. For $I\subseteq J$ write $S_I$ for their composition. Every polynomial $H$ of row degree less than $|J|$ satisfies

$$
                      \sum_{I\subseteq J}H(S_Ix)=0.              \tag{17}
$$

Each monomial misses a block. Choose $i(I)\in I$ for each nonempty $I$ and put

$$
              A(x,\lambda)=\sum_{\varnothing\ne I\subseteq J}
                               A_{i(I)}(S_Ix,\lambda).
$$

This has degree at most $d_0<|J|$. For $x\in Y_k$, all terms can use $A_k$ by agreement on intersections, so (17) gives $A=A_k$ there.

Anchor differences at $\lambda^0$. The pair differences of $P_{j,\tau}$ are constants common to all allowed tuples. Indeed any two from distinct repetitions can be imposed simultaneously inside $B$ with $z(x)=z^0$ by surjectivity of the tables of a third untouched repetition. Agreement for all targets gives the claim. Compare tuples in one repetition through another. Call these pair functions $c_{sl}$. Write $\lambda^{(s)}$ for changing only slot $s$ to $\lambda_s$. Set

$$
 \begin{aligned}
 b_s(x,\lambda_s)&=A(x,\lambda^{(s)})+A(x,\lambda^0),\\
 P^\sharp(x,\lambda)&=S_0(x)+\sum_s b_s(x,\lambda_s)+
                              \sum_{s<l}c_{sl}(\lambda_s,\lambda_l).
 \end{aligned}                                                    \tag{18}
$$

On $N'=N\cap B\cap C_0\cap Y$ this equals $T^\sharp$ by the anchored expansion and soundness at the reference. On *all* of $B$ the reference value of (18) equals $S_0$.

Use $\Gamma,S_0$ and all $b_s(x,\alpha)$ as $Z$. If a quadratic $H$ in $(1,x,Z)$ vanishes on $N'$, then $[C_0][Y_j]H$ vanishes on $N\cap B$ with degree at most $e+a+2d_0\le D_0-t$. Thus $[C_0]H$ vanishes on $Y$ and hence on $B$ by (17), since $e+2d_0<|J|$. This gives raw transfer to $P'=B\cap C_0$. Theorem 1 applies to $T^\sharp+P^\sharp$, a quadratic using slot indicators and $Z$. Evaluation at the reference gives $F=0$ on $P'$. Vary $z^0$ to finish Theorem 3. ∎

## 14. An all-or-nothing implication across budgets

Fix a host as in Theorem 3 and a determined, nonempty promise with both pivot values. Call a trace robust here if its pre-final span has the cylinder transfer in Theorem 3. The trace is allowed to depend on the host.

### Normalization

If an appended product is linearly dependent on earlier wires on $N$, the difference between the product and its earlier expression is a sound quadratic immediately before this gate. In the prefix of Theorem 3 it must vanish on all of $X$ by the empty restriction and inclusion of the earlier span. Substitute that expression in all later gates and delete the product. This leaves the same span as functions on $X$ and preserves robustness. A dependent final gate could lose no point, so it remains when the promised loss is nonempty.

### Combining different traces

For a loss in a trace of length at most $r$ take a basis of the sound quadratic readouts just after the selected step. There are at most $(m+r+1)^2$ of them, with $m=5900n^2$ public bits. A point lost at this step is detected by some basis member, by linearity. Their Boolean OR vanishes on $N$ and accepts the entire loss, possibly also points lost earlier.

For any polynomial number of such losses, even across different traces, form the OR of all these detectors. Realize each trace and its basis by ordinary Boolean gates with polynomial overhead. The coefficients can be hardwired. Apply Theorem 3 to this circuit. One robust final loss now contains the union. Neither computing the bases efficiently nor finding the tables uniformly is required for this statement.

### Proof of (1)

Start with $S=P$. If some loss covers at least $|S|/r$ points of $S$, remove them and repeat. If the process stops with $S$ nonempty, its uniform law gives *strictly* less than $1/r$ to every loss at the original budget. This is a single law chosen before any tested trace.

If $\delta_r\ge1/r$, no such stop is possible. Each removal multiplies the remaining size by at most $1-1/r$. For $r>1$ it takes at most $\lfloor r\ln|P|\rfloor+1$ removals to reduce it below one. For $r=1$ the first removal suffices. Since $\ln|P|\le m\ln2$, this list has polynomial length for $r=n^d$. The combined circuit solves the promise. The robust trace above has a single loss equal to $P$. Its polynomial cost is bounded by $n^{D(d)}$ for a fixed sufficiently large integer $D(d)$, independent of the host and the choices in the removal process. This proves (1).

> **Contrapositive.** Exclude the indicated robust trace at the larger budget and the procedure must stop with a nonempty simultaneous witness at the smaller one. This argument gives no efficient way to search the loss family. The change of exponent is essential to this deduction.

## 15. The seven factors can be chosen in advance

The next refinement gives a concrete test for the last obstruction. Use an ordinary circuit size bound $n^h$, $h\ge1$ fixed. The following random function $p$ is specified without knowing a solver. Only seven output bits of the generator are needed to define it.

### The distribution

Let $k=1344h$, $u=\lfloor n^{1/4}\rfloor$, and let $L$ be the largest even integer at most $\binom{u}{k}$. Work at sufficiently large $n$. Use the first $L$ size-$k$ subsets of $[u]$ in lexicographic order, denoted by $\mathcal D$. For each of seven slots, in each of $n$ repetitions, take two lists of $u$ fresh public row predicates $\xi,\zeta$, for instance identity indicators on consecutive rows. Use distinct rows everywhere. Put $M_I(\xi)=\prod_{i\in I}\xi_i$.

Independently for each slot and repetition take a table of independent uniform four-bit entries $H_{IJ}$. Its contribution, computed componentwise, is

$$
           v=\sum_{I\in\mathcal D} M_I(\xi)
                        \sum_{J\in\mathcal D} H_{IJ} M_J(\zeta).     \tag{19}
$$

For each slot, sum these contributions across repetitions and apply $\phi$ of Section 10. Denote the seven resulting bits in order by $A,B,C,D,R,T,U$. Define

$$
                         p=AB+CD+RTU.                              \tag{20}
$$

Each bit has raw row degree at most $4k$. Consequently $p$ has row degree at most $12k$, independent of $n$. All coefficients are public. The constants here are deliberately loose.

### Proposed Theorem 4

Fix a host on the Section 9 event. With probability $1-o(1)$ over (19), *simultaneously for every* circuit $f$ of size at most $n^h$, a trace of length at most $n^{336h+2}$ has the following properties. Its span $V$ contains the seven specified bits and the bit $b=f+p$ on all of $X$. Every quadratic in $V$ vanishing on $N\cap B_0$ vanishes throughout $B_0$ for every cylinder $B_0$ fixing at most $t$ rows. Appending $RT$ gives the exact output.

### Seven independent coordinates

In (9) the seven final forms are linearly independent on the last block. In (5) each side has rank two on its three fresh bits. The two sides use disjoint bits. The triple sums in (8) use three further disjoint nonempty sets. Make these seven forms coordinates by an invertible linear change inside that block. Give each its own one-bit slot. Apply the nine-slot argument to all remaining mask coordinates, padding blocks as needed. In (10) the seven extra bits are included in $U$ since their unary functions are affine. Equation (11) forces the same affine function for all negatives *and* all values of the seven bits. The argument through (12) is unchanged. This gives a 16-slot variant of Theorem 1.

## 16. Using only a layer of each address cube

Use (19) in all 16 slots with table entries in $E_s$ of the corresponding dimension. The first seven slots are exactly those of Section 15. Use fresh rows for the remaining nine. There are $32nu=O(n^{5/4})$ rows required. Compute all side monomials up to size $k$ by multiplication. In each output coordinate of (19) append one product per $I$ and sum. Include these products and the side monomials in $\Gamma$. For fixed $k$ the count of monomials on one side is $O_k(L)$.

### What happens away from selected addresses

A selected address has support exactly $I$ on the first side and $J$ on the second, with $I,J\in\mathcal D$. There (19) equals $H_{IJ}$, and the product for row $I'$ equals $[I'=I]H_{IJ}$ coordinatewise. Thus all active observations on such a cell depend only on the address and the single table entry. Outside the layer several terms can be active. There we keep their actual individual values in $\Gamma$. Each has degree at most $2k$.

Use Sections 11–13 with $K=16$, $g=2u$ and only selected addresses in the active cells. Inactive repetitions can take arbitrary values on the formal cube. Their tables are already fixed for the test. The tests of Section 11 switch only between selected addresses and never consult another entry of the active slot. All expressions (14) are still counted by their coefficient lists. The inner sums of (19) use only the side monomials.

Each $Y_j$ requires selected addresses in every slot and avoids the exclusion lists. It is nonempty. The third repetition in Section 13 can realize arbitrary entries at selected addresses. All indicators of cells and $Y_j$ have degree at most $Kg$. In particular $e+a+2d_0=O_h(u\log n)=o(D_0-t)$ and $e+2d_0<|J|$. Formula (17) extends over the entire formal cube, including points outside the selected layer in every repetition. These observations verify each use of the address assumptions.

### Counting with the solver chosen last

Pad the nine alphabets to common widths for the size bound. Then $M=O(n^h)$ and $D_*=O(n^{4h})$, with absolute constants from the node construction. The logarithm of the number of fan-in-two circuits is $O_h(n^h\log n)$ by recording each gate and its predecessors. The log cost for all choices in the union bound, including cylinders, is at most

$$
             O_h(n^{8h}+n^{4h+1}L\log n+n^2+n^h\log n).
$$

Here $L=\Theta_h(n^{336h})$, while $\eta\ell=\Omega_h(n^{-76h}L^{5/4})$. The latter dominates since $84h-76h>4h+1$. The surjectivity bound also tends to zero. Thus one full table draw works for all circuits with high probability. Its first seven tables then admit a completion, giving the claimed marginal probability. The product count is $O_h(nL\log n+n^h)$, below the stated budget. This proves Theorem 4. ∎

## 17. A public function that ignores the pivot

There is a useful choice of the designated rows in (19) on the random host. Take a fixed set $D$ of $\lceil n^{11/12}\rceil$ hidden positions avoiding the pivot. Use the first $14nu$ public row names whose nine positions all lie in $D$ for the seven specified slots. The other nine slots only need disjoint row names. Use nonidentity as the binary predicate.

The number of eligible names is binomial, with expectation

$$
  100n^2\prod_{i=0}^8\frac{|D|-i}{n-i}=(100+o(1))n^{5/4}.
$$

Its variance is at most its expectation. Thus the required rows exist with high probability. Intersect this event with Section 9. Table sampling takes place after the host is fixed. On actual hidden words $p$ now depends only on letters in $D$. On the formal cube the designated row names can still vary freely.

### The swap test on balanced words

For any positive word take a nonidentity position outside $D$ and swap its letter with the pivot. Such a position exists since $|D|=o(n)$ and there are $59n/60$ nonidentity letters. The resulting word is a negative with the same seven bits. Write $x(z)$ for the public image of a word. Once $b=p$ on all negatives, the requirement $b=1+p$ on all positives is equivalent to

$$
      b(x(z))+b(x(z^{i\leftrightarrow j}))=1                      \tag{21}
$$

for every such positive and swap, where $i$ is the pivot. For the converse it is enough to require one such swap per positive. In particular, when every letter of $D$ is the identity, (19) vanishes and $b$ itself is the requested value. This restriction on hidden letters need not preserve prefix transfer.

### Why the final eight observations alone do not rule it out

On every cylinder fixing at most $t$ rows all 128 patterns of the seven bits occur on balanced negatives. They occur on balanced positives too. Indeed use surjectivity in one untouched repetition on the formal cube. Each pattern indicator has degree at most $28k$, so Section 9 gives a witness for either pivot value, using a fixed permutation with the desired pivot in the pivot cell.

On the negative graph $b=AB+CD+RTU$ the 37 squarefree monomials of degree at most two in the eight bits have full rank. Write a relation as $Q+bL$ with $L$ affine in the seven bits. Quartics after substitution kill its coefficients on $A,B,C,D$. Cubics containing $AB$ kill its coefficients on $R,T,U$, and the $RTU$ term kills its constant. Then $Q=0$. Replacing $b$ by $b+1$ is an invertible affine change. Thus these eight observations pass quadratic transfer on their own. The intermediate trace is crucial.

## 18. Can a prefix produce this one linear form?

Fix a sequence of identifiable balanced hosts on both high-probability events above. Let $\mathcal E_h(p)$ mean that some trace of at most $n^{336h+2}$ products has a span $V$ satisfying all three conditions below.

1. Quadratic transfer holds from $N\cap B_0$ to $B_0$ for every cylinder fixing at most $t$ rows.
1. The seven public functions used in (20) belong to $V$.
1. Some $b\in V$ agrees with $p$ on $N$ and disagrees with $p$ on *every* point of $P$.

The seven functions and $p$ are sampled as in Sections 15 and 17. The trace may be chosen after all tables are known. In $\mathcal E_h(p)$ the notation $p$ includes its sampled seven factors. Condition 3 forces this particular linear form to have formal row degree greater than $D_0$. Otherwise $b+p$ would contradict Section 9.

### An equivalent target with explicit quantifiers

The following two statements are equivalent along this sequence.

$$
 \begin{aligned}
 &\forall d\ge1\quad \exists^\infty n\quad \delta_{n^d}< n^{-d},\\
 &\forall h\ge1\quad \exists^\infty n\quad
                    \Pr_p[\mathcal E_h(p)]<1/2 .
 \end{aligned}                                                    \tag{22}
$$

Exponents are integers. In the first line the law may depend on the host and budget. In the second line the probability refers only to the seven public tables per repetition.

If the first line fails, for some $d$ the greedy construction of Section 14 gives an ordinary solver at every sufficiently large size with a fixed polynomial size bound $n^h$. Theorem 4 then gives probability tending to one for that $h$. If the second line fails, for some $h$ at every sufficiently large size at least one trace satisfies the conditions. Append $RT$ and read $b+AB+CD+(RT)U$. After normalization this is a total loss at budget $n^{336h+3}$, contradicting the first line. In fact the threshold $1/2$ can be replaced by any fixed number strictly between zero and one.

### A constraint on each parity certificate

For $x\in P$ in such a cylinder, condition 1 provides negatives inside it whose quadratic moment vectors sum to the vector at $x$. Adjoin $x$ to this set. Every pre-final quadratic sums to zero there. Condition 3 gives sum one for $RTU$. Each of the eight pattern indicators of $(R,T,U)$ differs from $RTU$ by a quadratic. Hence every pattern occurs oddly in the augmented set. This holds for every certificate in that cylinder.

If either line of (22) were established, the pin could have no polynomial-size circuit family. Otherwise Theorem 3 and normalization would contradict the first line. Completion with a prescribed pivot belongs to NP by guessing the hidden word and checking its counts and products. Hardwiring each identifiable host into a circuit for completion would solve its pin. Thus (22) as a lower-bound target would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and $\mathrm P\ne\mathrm{NP}$.

> **Open.** I do not have the exclusion in the second line of (22). The rank calculation in Section 17 explains why testing only the eight output bits cannot supply it. A proof must address what the earlier products allow.

## 19. Exact cost of XOR reconstruction

This section answers a separate question raised in [A, Sections 4–6] on PR 61. How short can one always make the anchored XOR in its cubic reconstruction? A valid chooser can force exponentially many summands even when its own extra work beyond evaluating the bit is small. This is a worst-case statement about a supplied chooser.

### Proposition 5

Let a Boolean promise bit $f$ admit four public labels $\ell_1,\ldots,\ell_4$ with values in $[M]$, $M\ge2$ even, such that every label tuple occurs in each population. There is a chooser using four evaluations of $f$, two label comparisons and constant additional Boolean work on the comparison results. It meets the rank and exposure requirements on *all* input tuples.

The minimum number of anchored summands whose XOR equals $f$ is exactly $M$. A summand puts the variable input in one position, fixes the other three inputs, and applies any Boolean function to the returned pair of truth tables. The function can depend on the position and anchors. Positions may be mixed. Even individual soundness is unnecessary for the lower bound. On the other hand, two sound quadratic tests from two anchored calls suffice with Boolean OR.

### A valid chooser

For four inputs $x_1,\ldots,x_4$, choose position 1 if $\ell_1(x_1)=\ell_2(x_2)$ and position 2 otherwise. Independently choose position 3 if $\ell_3(x_3)=\ell_4(x_4)$ and position 4 otherwise. Call the winners $a,b$. With $s$ the four selector bits and $c$ the first nonwinner in index order, return

$$
        g(s)=[s_a=f(x_a)][s_b=f(x_b)],\qquad h(s)=g(s)s_c.       \tag{23}
$$

In translated and permuted coordinates $u,v,w,z$ these are $uv,uvw$. Besides the 11 raw quadratics the moment span adds precisely $uvw,uvz,uvwz$. Thus it has rank 14. Multiplying $uv$ by the four indicators of $(w,z)$ gives all four point indicators in the plane, using the listed monomials. Each point outside belongs to a three-cube with $u=0$ or $v=0$ where all readouts have even parity. This verifies the required exposure directly.

### Comparing the two populations

For each label tuple $y$ compare a positive and a negative with those same labels. For a summand at position $j$, the tables are identical across the two inputs when $j$ loses. When $j$ wins, the pair of tables for each value of $f$ is fixed, because the other contest and the remaining inputs are fixed. Its binary difference is therefore zero or exactly

$$
           [y_j=d]\quad(j=1,3),\qquad
           1+[y_j=d]\quad(j=2,4),                                \tag{24}
$$

where $d$ is the opposing anchor's label. This applies to every function of the tables.

## 20. An exponential example on balanced inputs

An exact reconstruction requires the sum of (24) to be one for every $y\in[M]^4$. Group by position. Varying just $y_j$ forces each group sum to be constant. Some group is identically one. Singletons need all $M$ distinct labels to do this. Complements need all $M$ as well. If the vector of their multiplicities modulo two is $v$, the output vector is $v+(\sum v_i)\mathbf1$. Its sum is $\sum v_i$ because $M$ is even. To equal $\mathbf1$ this sum must vanish, forcing $v=\mathbf1$. This proves the lower bound even for mixed positions.

For positive anchors use the quadratic

$$
            g(\mathbf1)\big(1+g(\mathbf1+e_j)\big).              \tag{25}
$$

If $j$ loses, the two entries agree. If it wins, (25) equals $f(x)$. This is an individually sound test. At a fixed position choose opposing anchors with all $M$ labels and take the XOR. There is one hit or $M-1$ hits for a positive, both odd. For an even position two distinct opposing labels already guarantee at least one hit, so Boolean OR suffices with two tests. One call alone fails by (24). This proves Proposition 5. ∎

### Public labels on the actual host

Put $l=\lfloor n/2400\rfloor$ and $M=2^l$. With high probability the host has $4l$ pairwise disjoint nine-position rows avoiding the pivot. To see this, accept such rows greedily. Until the goal is met, at most $36l+1$ positions are forbidden, so the next row succeeds with conditional probability at least $1/2$ for large $n$. The count dominates a binomial process up to the stopping threshold. The failure probability after $100n^2$ trials tends to zero.

Split these rows into four lists of length $l$. Use their public nonidentity flags as labels. For any prescribed labels set eight letters in each row to the identity and the ninth to the identity or a fixed three-cycle according to the requested bit. Choose either pivot value. At most $36l+1\le n/60$ letters in total are assigned for large $n$. Fill all remaining counts arbitrarily. This proves joint surjectivity on both balanced populations.

> **Scope.** On the true pin this chooser has polynomial cost *if* the pin has a polynomial solver. On the elementary domain $(f,y)\in\{0,1\}\times[M]^4$ with the first bit public it is unconditionally small. The example rules out a short XOR guarantee for an arbitrary supplied chooser on the strength of the selector conditions alone. It leaves open how to find an efficient chooser for the true pin, or one with a better reconstruction. Reading the variable input directly inside a summand or combining different calls nonlinearly changes the model.

## 21. Checks and source map

Run `python3 -B checks/slots/run_checks.py` from this research directory with Python 3.10 or later. Each check runs in a fresh process with assertions enabled and a recorded transcript. The programs use the standard library. The following numbers identify the five original checks. A sixth program tests the [six-slot supplement](six-pulse-slots.md).

### The independent and slotted circuits

`check_lifts.py` verifies 256 binary weight systems for (3), then 16,384 source and target comparisons for the composed triple unit. `check_ranks.py` computes exact ranks of quadratic columns as squarefree polynomials. Restriction to a Boolean downset deletes monomials outside it, since those remaining form its triangular evaluation basis.

For the graph in [T], take public bits $a,b,c,d,ab+cd$, add $bd$ as an extra observation, and omit only $1111$ from the negative domain in the four free bits. Raw ranks on the negative and full domains are $(15,15)$. Adjoining $ac$ gives $(15,16)$. Compiling $abcd$ with 204 prefix products and 164 independent mask bits gives $(69376,69376)$ before the last gate and $(69747,69748)$ after it. The symbolic check covers all $2^{164}$ mask settings and verifies exact output. These counts concern the independent version.

`check_slots.py` certifies rank 746 for a 909-column small instance of (10) using an explicit dimension bound and independent rows. It also executes a six-node circuit with 15,013 products and a separate implementation of the nine pulse slots.

### Public tables and selectors

`check_public.py` checks decoder corrections, gluing on 289 cylinders with 17,728 tests outside all available regions, and the sparse address construction. In 415 cases the formula valid on the selected layer fails elsewhere. The program also checks 2,048 executions using seven prescribed factors, both ranks 37, and 512 small greedy cases.

`check_choice.py` verifies all 16 pairs in (23), enumerates anchor comparisons and finds shortest XORs over the complete difference dictionaries for $M=2,4,6$. Their lengths are $2,4,6$. These finite calculations do not verify the asymptotic probability estimates or the general proofs. The public table choices in Theorems 3 and 4 are existential.

### Repository snapshots

The links below point to the revisions reviewed on 12 December 2026. Sections 9–14 adapt arguments from [C], [O] and [G]. The new compiler is presented directly in Sections 2–8.

[O] [One exact loss on the original inputs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/one-exact-loss.md)

[G] [How much can one gate eliminate?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/one-gate.md)

[C] [Constant cover, Section 8](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/constant-cover.md)

[T] [Two losses, proof notes](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/proofs/two-losses.md)

[A] [A cubic identity for the choice and the true pin](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/choice-and-the-true-pin.md)

[PR 63, selector model](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3dcb3f92528d26a92f8d719c5ee1b3c5708d477c/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md)

[Marked bits at modulus three](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3dcb3f92528d26a92f8d719c5ee1b3c5708d477c/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/zero-three.md)

[Public recovery and pivot survival](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/public-recovery-and-pivot-survival.md)
