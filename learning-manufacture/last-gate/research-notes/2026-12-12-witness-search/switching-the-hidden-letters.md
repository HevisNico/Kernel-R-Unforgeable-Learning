# Kernel R · Switching the hidden letters

*Research draft for independent review · 12 December 2026*

## 1. What changes on a positive input?

Let $G=A_5$, let $e$ be the identity and choose a three-cycle $u$. Let $\tau$ be the permutation of the 60 **letters** interchanging $e$ and $u$ and fixing all other letters. Apply it at every position. It is not a group automorphism. For $n=60K$, each balanced word has exactly $K$ occurrences of every letter. On the slice
$$
                  \Omega=\{z\text{ balanced}:z_i=e\},
$$
the word $\tau z$ is balanced, differs at exactly $2K$ positions and has pin $u$. This pairs all words in $\Omega$ bijectively with the balanced slice of pin $u$. Each public row is an ordered product of nine hidden letters. Write $Y(z)$ for the public array encoded by the nonidentity row indicators.

For any public function $v$ put
$$
                 \Delta v(z)=v(Y(z))+v(Y(\tau z)) .
$$
Arithmetic is over $\mathbb F_2$. The true bit has difference **one everywhere on $\Omega$**. For a sound detector, meaning a bit zero on all true negatives, the difference on $\Omega$ is exactly its acceptance indicator there. The last section contrasts the alternative label from [M] with this property.

Let $\mathcal H_b$ be the span, on $\Omega$, of functions depending on at most $b$ hidden positions each. There is no bound on the number of summands. For a circuit append one product of affine combinations of current wires per step, starting with the constant and the public inputs. For $V$ the span of the wires, define
$$
     k_b(V;A)=\dim\big((\Delta V|_A+\mathcal H_b|_A)/
                                       \mathcal H_b|_A\big),
              \qquad A\subseteq\Omega .                         \tag{1}
$$
This rank ignores all common values of the two runs, however complicated they are. It also ignores differences of low hidden degree. It can be measured on a subset on which the representations are accurate.

**Theorem 1.** Suppose $K$ is a power of two and $b\ge9$ is an integer. For any host, every exact solver whose final answer is affine in the computed wires satisfies
$$
                    (2k_b(V;\Omega)+3)b\ \ge\ K .              \tag{2}
$$
In particular at $b=9$ it needs at least $n/1080-3/2$ independent wire differences beyond hidden degree nine. When $3b<K$, an affine-output circuit of any size whose wire differences all belong to $\mathcal H_b$ cannot solve this task, even with arbitrary extra initial bits that have the same value in the two runs. This last assertion assumes their differences are identically zero on the paired domain.

This is a linear lower bound on a rank that can be much smaller than the gate count. Earlier direct degree counting in [G, §6] already gives a linear gate bound. The new feature is that only the changes of the wires are charged. Theorem 2 below treats the free quadratic readout in the definition of $\Pi$. The two output conventions have different costs in this argument.

## 2. Interpolation and mass on the balanced slice

Through §4, retain the hypotheses that $K$ is a power of two and $b\ge9$ is an integer. Two elementary facts will be useful. Write $\mu$ for the uniform law on $\Omega$. By a polynomial on all hidden words we mean a sum of products of unary indicators in the hidden positions, reduced by the row relations. Its degree counts distinct positions per monomial.

### 2.1. Evaluation at the constant word

Write $z^0=e^n$. For every hidden polynomial $P$ of degree less than $K$,
$$
      P|_\Omega=0\quad\Longrightarrow\quad P(z^0)=0 .          \tag{3}
$$
This is the balanced interpolation of [G, §6]. Starting at $z^0$, keep the pin intact. For each of the 59 other letters in turn, choose $2K-1$ unpinned positions still equal to $e$ and sum modulo two over all choices of exactly $K$ of them to change to that letter. Even at the last stage $2K-1$ such positions remain. A monomial in $j<K$ replacement bits occurs with multiplicity
$$
                     \binom{2K-1-j}{K-j}\equiv[j=0]\pmod2 .
$$
For $j=0$ use $(1+X)^{2K}=1+X^{2K}$ in characteristic two. For $0<j<K$ write the exponent as $K+(K-1-j)$. Summing thus reproduces the value with no changes at each stage. The terminal words are in $\Omega$. This proves (3). The key point for this switch is
$$
                     Y(z^0)=Y(\tau z^0)
$$
since $u^9=e$. All actual public input differences vanish at that point. Values of arbitrary internal wires outside the promise will never be assumed to have low degree.

### 2.2. Nonzero mass

For $0\le L<K$ put
$$
      \alpha_L=\frac{((K-1)_L)^2}{(n-1)_{2L}},
      \qquad (m)_j=m(m-1)\cdots(m-j+1).
$$
A nonzero function in $\mathcal H_L$ has $\mu$-mass of ones at least $\alpha_L$. To see this, if the function is nonconstant, transpositions of unpinned positions connect the slice. Some swap changes the value. Fix the two different letters in the two possible orientations and take the difference on the remaining slice. This is nonzero and has degree at most $L-1$, because terms missing both positions cancel. At each remaining assignment where the difference is one, at least one of the orientations gives one. After $j$ such steps every remaining letter count is at least $K-1-j$, so the probability cost of one specified orientation is at least
$$
       \frac{(K-1-j)^2}{(n-1-2j)(n-2-2j)} .
$$
Multiply the bounds, stopping early if the function becomes the constant one. In particular for $L\le K/2$ we have $\alpha_L\ge120^{-2L}$.

Consequently any degree-$L$ identity holding on $A$ with $\mu(\Omega\setminus A)<\alpha_L$ holds throughout $\Omega$ and at $z^0$. This fact applies to the low-degree proxies introduced next.

## 3. Propagating zero change without controlling the common values

Fix $A\subseteq\Omega$, and write $k=k_b(V;A)$. Traverse the gates in chronological order. Retain a product whenever its difference on $A$ is independent of the previous retained differences modulo $\mathcal H_b|_A$. The input differences have degree at most nine, so exactly $k$ products are retained.

Define a proxy $d_v$ for each wire difference as follows.

- For an ordinary input use its actual polynomial difference on all hidden words. For an invariant extra initial bit use zero.
- For a retained output use zero.
- For a skipped output choose a degree-$b$ polynomial representing its difference on $A$ modulo the earlier retained differences. Use that polynomial as $d_v$.

Extend proxies linearly to affine combinations of wires, taking zero for a constant. These are formal linear combinations of the coordinate list. No uniqueness of a proxy beyond the promised set is needed.

At a retained gate with operands $a_j,b_j$ form a factor $(1+d_{a_j})(1+d_{b_j})$. Let $Z_j$ be the product of those factors strictly before the gate being processed and $Z$ the product over all retained gates. On $A$ wherever $Z_j=1$, all earlier retained differences are zero, and actual earlier differences agree with the proxies. Indeed the two operand differences at each retained gate vanish there by induction. Products of equal inputs are equal. The chosen representations then give agreement for skipped gates as well. This argument makes no assertion about common wire values.

For a skipped product $v=ab$ the following polynomial is zero on $A$.
$$
                        Z_j d_v(1+d_a)(1+d_b).                \tag{4}
$$
Its degree is at most $(2k+3)b$. The identity only uses the implication that an AND output can change only if an operand changed.

Assume $L\ge(2k+3)b$, $L<K$ and $\mu(\Omega\setminus A)<\alpha_L$. Equation (4) then holds at $z^0$ by §2. Starting with the zero changes at the inputs, the proxy of every skipped gate is zero there. Retained proxies are zero by definition and each of their selector factors is one there. Hence
$$
               Z(z^0)=1,\qquad d_v(z^0)=0\quad(v\in V).        \tag{5}
$$
On $A\cap\{Z=1\}$ all proxies agree with actual differences.

For an exact affine answer $D$, the polynomial $Z(1+d_D)$ is zero on $A$. It has degree at most $(2k+1)b$ but equals one at $z^0$, a contradiction. Taking $A=\Omega$ proves Theorem 1. The proof also covers approximate representations through the stated minimum-mass condition.

## 4. Free quadratic readouts and a loss

Write $v(z)$ for the vector of wire values including the constant, evaluated at $Y(z)$, and $d(z)$ for its proxy vector. Let $Q_1,\ldots,Q_t$ be sound quadratic readouts, $t\ge1$. Regard each $Q_i$ as a polynomial of degree at most two on formal wire vectors. Subtract its constant to obtain $Q_i^0$. Its polarization is the alternating matrix $B_i$ satisfying
$$
          Q_i(v)+Q_i(v+h)=Q_i^0(h)+v^\top B_i h .
$$
Here $Q_i^0(h)=Q_i(h)+Q_i(0)$. Write on $A$
$$
                              v=\beta+U\gamma ,
$$
where $\beta$ is a vector of hidden polynomials of degree at most $b$, $\gamma$ a vector of arbitrary functions on $A$ and $U$ a binary matrix. For instance use a basis of the ordinary wire span modulo $\mathcal H_b|_A$ for $\gamma$. Define $h$ to be the dimension of the span **on $A$** of the entries of all vectors
$$
                              U^\top B_i d,\quad 1\le i\le t.  \tag{6}
$$
This counts linearly independent low-degree factors multiplying uncontrolled common values in the readouts. Any valid choices of representatives, basis or lifts can be used. The result holds for every such choice.

**Theorem 2.** With $k=k_b(V;A)$ as in §3 and $h$ as in (6), set
$$
                L=b\,\max\{2k+3,\ 2k+h+2t\}.
$$
If $L<K$ and $\varepsilon=\mu(\Omega\setminus A)<\alpha_L$, then
$$
 \boxed{\quad \mu\{z:\ Q_i(v(z))=0\text{ for all }i\}
                               \ \ge\ \alpha_L-\varepsilon .\quad}       \tag{7}
$$
In particular for a single exact quadratic readout on the whole slice,
$$
                  b\,\max\{2k+3,\,2k+h+2\}\ \ge\ K .         \tag{8}
$$

**Proof.** Choose $h$ entries of (6) forming a basis on $A$. Call their polynomial representatives $p_j$, using the actual expressions from (6). Put $T=\prod_j(1+p_j)$. By (5), $T(z^0)=1$. On $A\cap\{T=1\}$ all the vectors in (6) vanish. On the additional event $Z=1$ the differences of the readouts equal
$$
                R_i=Q_i^0(d)+\beta^\top B_i d .
$$
These are polynomials of degree at most $2b$ and vanish at $z^0$. Hence
$$
                      ZT\prod_{i=1}^{t}(1+R_i)                \tag{9}
$$
has degree at most $L$ and takes value one at $z^0$. By (3) and §2.2 its support in $\Omega$ has mass at least $\alpha_L$. On $A$ in this support every readout difference is zero. Its value at $Y(\tau z)$ is zero by soundness, so its value at $Y(z)$ is zero too. Removing the complement of $A$ proves (7).

### 4.1. Application to the single-gate game

For a fixed step, let $V$ include the new gate. Among all sound readouts in $V^2$ take representatives of a basis modulo the old sound readouts, working on the promise. A point lost at this gate was undetected by all old sound readouts and is detected by at least one of the chosen representatives. Thus (7) lower-bounds the missed fraction of this particular loss. A zero-dimensional quotient means no loss. The same bound holds for any other family of sound readouts covering the loss.

For example, if $A=\Omega$ and $L<n/(2\log_2(120)\log_2 n)$, the step misses more than $2^{-n/\log_2 n}$ of the balanced positives for large $n$. This is a local sufficient condition at a step. The proof does not give that bound on $L$ for every polynomial trace. A first total loss alone also need not supply one exact quadratic readout.

### 4.2. Why (6) matters

Consider a deliberately enlarged model in which all functions constant on each switched pair are given as free initial bits. Suppose $Y$ identifies balanced words. For the pair indexed by $z\in\Omega$ choose the first public bit at which $Y(z)$ and $Y(\tau z)$ differ. Supply the one-hot indicators $a_j$ for this choice and an orientation bit $c$ equal to one plus the chosen bit on the positive member. Set all these bits to zero on the other pin classes. These functions are defined on promised public inputs and are constant on the pairs. The quadratic
$$
                          c+\sum_j a_j x_j
$$
is exact. At the input stage $k=0$ for $b\ge9$, since the extra inputs have zero difference. Thus a bound on changing directions alone could not control a free quadratic readout in this enlarged model. The term $h$ records the interaction with the common values. This example does not produce the extra functions cheaply from actual public bits.

The companion note [P](paired-products.md) returns to the ordinary model. It uses acyclic production of all wires to rule out even a single lost point when a rank of changes is small, including a completely free quadratic readout. Its scale is smaller than the linear one in (2).

## 5. A direct distinction from the alternative label

Take the multiscale label $L_*$ of [M, equation (2)](multiscale-relabeling.md) on the random host. Here the star simply denotes the multiscale label, without any extra fallback. The $m_0=4000\lfloor n^{0.46}\rfloor+1$ mask rows and all the other rows in its definition are chosen independently of the host contents. The total number of used rows is $O(n^{5/7}+n^{0.49})=o(n)$, also when the optional two triple arrays are used.

Use the fixed-cell law $\nu_e$ of [M] with uniform independent permutations outside the pin cell. We also use the switch on the hidden word generating that law. With high probability over the host, at least $m_0/2$ mask rows have nine distinct cells outside the pin cell touched by no other row used by the label. Indeed, for each mask row the chance of any of these collisions is $O((m_0+n^{5/7}+n^{0.49})/n)=o(1)$ by a union bound. Markov's inequality controls their total number. Only collisions with rows used by the label matter.

On such an isolated row the ordered pair of products is the product of nine independent uniform choices from
$$
                       \mathcal D=\{(a,\tau a):a\in G\}
                           \subseteq G\times G .
$$
Here $\tau a$ means application of the letter permutation. The finite check in [P, §2] gives $|\mathcal D^5|=3600$, so every ordered pair has probability at least $60^{-9}$. After the mask bijections to $\mathbb Z_{30}\times\mathbb F_2$, each pair law therefore contains a uniform component of weight at least $\eta=3600\cdot60^{-9}>0$ on the product of two mask groups. The isolated pairs are independent of one another and of everything else used by this label. Conditional on the remaining data, the two additive label coordinates in the two runs are fixed offsets plus the sum of these pairs. If even one uniform component is chosen, their pair is uniform. Thus
$$
 d_{\mathrm{TV}}\!\left(\mathcal L_{\nu_e}
      (L_*(Y(z)),L_*(Y(\tau z))),\ \operatorname{Unif}(G^2)\right)
       \le (1-\eta)^{m_0/2}
       =\exp(-\Omega(n^{0.46})).                              \tag{10}
$$
In particular, conditional on the original alternative label being $e$, the chance it is still $e$ after the switch differs from $1/60$ by at most $\exp(-\Omega(n^{0.46}))$. For the true pin that conditional probability is exactly zero. The calculation concerns the cell law. It makes no claim of independence under the uniform law on all balanced words.

A second version fixes the entire pin cell and makes the same letter interchange in every other cell. The argument for (10) is unchanged because all isolated rows avoid the pin cell. The true answer now stays the same with probability one. This produces a direct invariance test that the example in [M] fails. This experiment uses the hidden words. It gives no algorithm on the public input alone.

## 6. Status and references

The distinction in §5 rules out one specific comparison with the alternative label. Theorems 1 and 2 give necessary conditions on genuine solvers and sound readouts. Neither shows that an arbitrary polynomial circuit cannot meet those conditions. No separation of complexity classes follows from the present estimates.

- [G] [How much can one gate eliminate?](one-gate.md), especially §§1–3 and 6. The interpolation identity is taken from §6.
- [P] [Paired products and a lower bound before any loss](paired-products.md).
- [M] [A multiscale counterexample to the strengthened tests](multiscale-relabeling.md), §§1–2 and 5.
- [Independent finite checks](checks/check_switch.py) include the group calculation, three-letter interpolation and minimum-weight examples, a selector with a skipped product and 131,072 polarization cases. See the [run record](checks/README.md).
