# Kernel R · When is a third bit necessary?

*12 December 2026 · Research note for review · Discrete guarded networks*

**Question.** Suppose a run has finished. The public record gives its start, its end, the training orders and the allowed controls. An observer could have stored three particular coincidences while the run was happening. Can we tell from the public data whether two bits would always have sufficed?

**Result.** Four known runs realize the four even answer triples. Either those are all the answers, or all eight triples occur. Every pair of answers stays uniform among successful runs in both cases. Deciding whether a third bit is necessary is NP-complete. For each input length the apparatus, its five training lessons and its endpoints stay fixed. Only the permissions on the rewrite lines vary.

With positive access to those permissions, one-read reachability has the power of monotone circuits up to polynomial size. The two-read record question can express any monotone predicate in NP. Section 4 gives an unconditional separation under this access convention.

The lower bound below survives a combination of NOT gates and arbitrary information about the **number** of available lines, within a stated budget. There is also a converse. A monotone function with an ordinary small circuit has a small AND/OR circuit on every band of a fixed number of consecutive input weights. The converse explains why the lower bound here leaves general circuits open.

The input convention is important. A permission bit enables an optional line during rewriting. Training uses the same fixed lessons on every input. An algorithm that can test arbitrary absences for free falls outside the lower bound.

These are paper arguments with finite checks. The circuit lower bounds used as premises are identified by theorem name and pinned revision. The new results are unformalized. The checks below do not require a Lean build.

## 1. What is observable?

Use the transition in [the original kernel](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/closure.py) and [the honest rewrite construction](../honest-rewrite/README.md). A read presents any subset of the allowed external lines. In topological order, a cell with a nonempty pulse set fires if the sum of old gains on the pulsed ports meets its threshold. Otherwise it increments each pulsed gain up to its cap. The constructed networks have threshold one, cap two and at most three ports per cell. They write only to ports with zero gain, so all reachable gains are zero or one.

Fix a network, two honest states $X,Y$, their training histories, permanently available data lines, and $n$ optional controls. An input $A\in\{0,1\}^n$ enables the controls with $A_i=1$ during rewriting. Training is independent of $A$. An honest state is reached from zero using the curriculum and is fixed by every lesson in it. The public record can also include the four reference runs constructed below. The actual two read subsets and the midpoint are private.

For a successful two-read run $P$, let $b(P)$ consist of three answers. Answer $i$ says whether the marked line $i$ came in the same read as the reference line $T$. Every such line comes exactly once in our construction. An observer can read the answers from the midpoint and store a fixed-length word. After the run a questioner can choose any of the three indices. All answers must be exact for every successful run.

Write $B(A)=\{b(P):P\text{ succeeds}\}$. For a fixed public record, with unrestricted encoding and decoding, the minimum number of stored bits when $B(A)$ is nonempty is

$$
\ell(A)=\lceil\log_2 |B(A)|\rceil.
$$

Two distinct answer vectors must receive distinct words because some future question distinguishes them. Conversely an index in the list of vectors suffices. We study $D(A)=[|B(A)|\ge5]$. It is monotone in $A$, since extra permissions preserve all old runs. The complementary question is whether two bits suffice. This is a question about the **set** of runs. Recovering a missing answer of the actual run from the final state is a different task.

## 2. One read characterizes monotone circuits

**Proposition 1.** With fixed endpoints, starting gains strictly below cap, nonnegative integer gains, an integer cap, fixed thresholds, at most three ports per cell and availability as the only variable input, exact one-read reachability has a polynomial-size monotone circuit. The indicators of membership in the greatest successful read, set to zero on failure, have the same upper bound. Conversely any monotone fan-in-two circuit has a linear-size honest one-read implementation.

**Upper bound.** The proof unrolls the pruning algorithm in [network.py](../honest-rewrite/network.py). Reject a difference outside $\{0,1\}$. Within a cell let $D_c$ be the set of ports that must change. If it is nonempty the cell must be silent, see exactly those pulses and have old sum there below threshold. Check that sum once. Every other cell must fire whenever it sees any pulse, since a silent pulse would increase some gain.

Compute static trigger sets $P_p$ for the ports. An external line starts with its singleton. A required writer propagates the empty set and every other cell propagates the union of its input trigger sets. On any successful read, port $p$ is pulsed exactly when the selected set meets $P_p$, by induction on the wiring.

Start with all available lines, deleting fixed forbidden lines and every trigger of a forbidden port at a required writer. Call the remaining indicators $L_i$. For every nonwriter compute

$$
u_p(L)=\bigvee_{i\in P_p} L_i,\qquad
v_c(L)=\left[\sum_{p\in c}X_p u_p(L)\ge\theta_c\right].
$$

For a fixed cell this is a monotone function of at most three pulse bits, implemented by the OR of its minimal accepting conjunctions. Simultaneously replace each indicator by

$$
L'_i=L_i\land\bigwedge_{\substack{c\text{ a nonwriter}\\ i\in\bigcup_{p\in c}P_p}} v_c(L).
$$

No successful subset is lost. A line in such a subset that reaches a nonwriter forces it to fire there, hence also passes its threshold on the larger trigger set. Every strict round removes at least one line, so the number of lines bounds the required rounds. At the fixed point, require every requested writer port to be hit and any pinned-present lines to survive. On success, induction from the sources verifies the surviving read itself. It is the greatest successful read.

Unroll a fixed number of rounds, with fan-in-two gates and shared intermediate results. With $S$ counting lines, ports and cells, $O(S^3)$ gates suffice. Fixed pins, both present and absent, are allowed. Thus a one-read question asking if at least five of the eight membership triples are feasible also has a monotone circuit, by testing all eight pin patterns and counting to five. A fixed acyclic arrangement of such queries with AND and OR connections still expands at polynomial cost. Explicit NOT gates between queries remain chargeable one for one.

**Converse.** Use a data line for every input and gate. Gate lines are always available. Constants use permanently allowed or forbidden lines. Use a guard $G$ on fresh controls $a,b,c$ and the training table in Section 3 with $E$ empty. For each gate line $z$ make a unary relay on $z$. For $z=u\lor v$ install a cell with inputs (relay of $z$, raw $u$, raw $v$). For $z=u\land v$ install two cells, each with the relay and one raw child. Collapse repeated children. The relay learns on $W$. The test cells learn only their raw ports on $W$ and are protected by those ports on $U,V_0$. Their relay port must remain zero. Thus selecting $z$ requires one child for OR and both for AND.

To require selecting the output, send its raw line through two unary relays, then to a cell with the second relay and $G$ as inputs. The relays learn on $W,U$. The last cell learns its guard port on lesson two and its signal port only in the target history on $V_0$. This signal port is the sole required change. The endpoints are honest by the guard calculation below. Every successful read selects only true gates by induction in the original circuit. Conversely selecting all true nodes succeeds if the output is true. Rewriting uses data lines only.

## 3. Two reads with an exact number of witnesses

**Proposition 2.** Let $V(r,w)$ be any bounded fan-in Boolean verifier circuit with an $n$-bit request vector and a fixed-length witness. Put

$$
m(A)=|\{(r,w):r\le A,\ V(r,w)=1\}|.
$$

There is a network of size $O(n+|w|+|V|+1)$ at depth at most four with five lessons and fixed honest endpoints such that each even answer vector has exactly two ordered successful runs and each odd vector has exactly $2m(A)$. In particular

$$
D(A)=[m(A)>0],\qquad \ell(A)=2+D(A).
$$

When $m=0$ the observer can retain any two answers and compute the third by XOR. When $m>0$ all eight vectors occur. Each prescribed pattern on any two coordinates has exactly $2(1+m)$ ordered runs, hence probability $1/4$. The uniform law here counts ordered successful pairs of reads, without inserted idle reads. No probability assumption enters the length bound.

### 3.1 Fixed training and split tests

Use the [five-lesson guard and split monitors](../honest-rewrite/README.md#3-five-lessons-produce-two-honest-endpoints). The only change to training is the inclusion of optional controls in $W$. Data lines $\mathcal D$ are $T,F$ and a positive and negative line for each Boolean variable, including internal gate variables. Write $E$ for all optional lines $e_i$. Only $\mathcal D$ and the enabled members of $E$ can be used during rewriting.

| Lesson | External lines |
|---|---|
| $A_0$ | $a,b,c$ |
| $B_0$ | $a$ |
| $W$ | $a$, all of $\mathcal D$, all of $E$ |
| $U$ | $b$, all of $\mathcal D$ |
| $V_0$ | $c$, all of $\mathcal D$ |

Train $X$ by $A_0 B_0 W U V_0$ and $Y$ by $B_0 A_0 W U V_0$. The guard $G$ fires on lesson two and on $W$ in both histories. On $U,V_0$ it fires in the first history and learns $b,c$ successively in the second. It ends fully trained in both.

None of the old monitors reads an optional line, so the [two-read characterization](../honest-rewrite/README.md#4-where-the-bit-lives) applies without change. Every data line occurs exactly once. The $T$ and $F$ lines occur separately, as do the members of each complementary pair. The $T$ side represents truth irrespective of time order. Each prescribed split must meet both sides. The first signal gains of a marked singleton and the reference singleton agree at the midpoint exactly when that answer is true. Both gains are one at the end.

### 3.2 Enabling a request without encoding the input in the histories

For request $r_i$ add unary relays $R_i$ and $Q_i$ on its positive literal and on $e_i$ respectively. Add three test cells. The table gives their ordered gains at both endpoints.

| Ports | Gains |
|---|---|
| $R_i,F,e_i$ | $0,1,1$ |
| $Q_i,r_i$ | $0,1$ |
| $Q_i,T$ | $0,1$ |

On $W$ the relays learn and the tests see only the raw ports. On $U,V_0$ the raw data ports protect each test. On the first two lessons none sees data. The same observations verify finality after training. The test cells have no outgoing wires.

In rewriting the first test requires $e_i$ whenever $r_i$ is with $T$, since then $F$ is absent. Otherwise a permanent unwanted write occurs. The other tests allow $e_i$ only with both $r_i$ and $T$. Thus $e_i$ occurs precisely once for a true request and never for a false one. All three tests stay unchanged exactly under that rule. The enabled lines impose $r\le A$ with a unique choice of optional pulses. The public training histories, $X$ and $Y$ have no dependence on $A$.

### 3.3 Unique gate extensions and the answer count

Write $\operatorname{split}(S)$ for the requirement that $S$ meet both sides. A binary implication $x\Rightarrow y$ uses $\operatorname{split}(\{\neg x,y,F\})$. For a fresh variable $z=\operatorname{NOR}(x,y)$ impose

$$
\operatorname{split}(\{x,y,z\}),\quad z\Rightarrow\neg x,\quad z\Rightarrow\neg y.
$$

If either input is true, the implications force $z=0$. If both are false, the split forces $z=1$. The forced value always passes. Signed inputs, constants $T,F$ and repeated inputs are allowed. A negation exchanges signed lines. NOR gates therefore give a unique extension to all internal variables for any circuit on the primary bits.

Take free marked bits $b_1,b_2,b_3$ and compute $g=b_1\oplus b_2\oplus b_3$. Impose $v\Rightarrow g$ for every primary request and witness bit $v$, and $g\Rightarrow V(r,w)$. For even parity all primary request and witness bits are zero, with a unique gate extension. These four runs can be supplied in a fixed orientation before seeing the permissions. For odd parity every accepted pair $(r,w)$ has a unique extension. Each extension permits exactly the two orders of the $T$ side and the $F$ side. The permission gadget contributes no extra choices. This proves Proposition 2.

Every monotone NP predicate $f$ fits this form. Use its ordinary verifier on $r$ in place of its input, then $f(A)=1$ iff some $r\le A$ verifies, by monotonicity and the option $r=A$. No witness for the true predicate is used during network construction. Conversely for any polynomial-size apparatus, five distinct answer vectors and their successful runs certify $D=1$. With uniformly constructed networks this gives NP membership. For a nonuniform verifier the construction has the corresponding nonuniform meaning.

## 4. A lower bound with a shared budget for counts and negations

The next result concerns **arbitrary** circuits over AND, OR and a limited number of NOT gates. It therefore applies after expanding the one-read procedures of Section 2. Count input and constant entries and use fan-in two. We permit free choice of a different circuit for each possible summary of the input weight. Cost is the size of the largest such circuit.

### 4.1 The two repository premises

Let $t\ge2$, $L=1+\lfloor\log_2 t\rfloor$, and choose a prime

$$
64t^2L<p\le128t^2L.
$$

For a $p\times p$ input mask, $H_0$ asks whether the mask contains the graph of some polynomial of degree less than $t$ over $\mathbb F_p$. A witness gives its coefficients. Evaluation at all $p$ arguments and checking the requested entries is polynomial. Use disjoint blocks to define

$$
H_{u+1}(x,y,z)=\operatorname{Maj}(H_u(x),H_u(y),H_0(z)),\qquad
N_u=(2^{u+1}-1)p^2.
$$

The size $N_u$ counts mask bits. An NP verifier certifies selected true leaves by polynomials, sets the remaining leaves to zero and evaluates the majority tree. Monotonicity gives soundness and choosing all true leaves gives completeness. Proposition 2 therefore realizes $H_u$ as the third-bit predicate.

The two precise premises, at revision [ef7dbed](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean), are as follows.

- [MonoPoly.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/MonoPoly.lean), theorem **poly_exp_sharp**, gives $8^t\le 2s$ for every monotone circuit of size $s$ for $H_0$. The packaged theorem **poly_exponential_sharp** supplies the prime via the interval above.
- [NegPoly.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/NegPoly.lean), theorem **recMaj_poly_sharp**, gives $8^t\le2s$ for $H_j$ with at most $j$ NOT gates.

The [recursive majority proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/notes/NegLimited_plan.md) explains how fixing two blocks removes the first NOT. Section 4.2 fixes only a small part of each discarded block, leaving room to adjust the weight without changing the answer.

Already for $u=0$, Proposition 1 implies a size lower bound $2^{\Omega(t)}=2^{\Omega(N_0^{1/4}/\sqrt{\log N_0})}$ for positive one-read procedures computing the answer for this two-read family. Sharing intermediate results is allowed.

### 4.2 Arbitrary summaries of the number of enabled controls

**Theorem 3.** Fix $0\le q<p$ and the single predicate $H_q$ on $N=N_q$ bits. Let a freely chosen map $\lambda$ send the integer $|A|$ to one of at most $2^b$ labels. For each label, allow a separate circuit of size at most $s$, with at most $j$ NOTs, that need only be correct on masks with that label. If $b+j\le q$, then

$$
s+O(N^2)\ \ge\ 8^t/2.
$$

The label may group distant weights together. It depends only on the count, never on the identities of the permissions. All branches may be nonuniform and share arbitrary intermediate computations within a branch.

**Proof.** It suffices to take $j=q-b$ by increasing the NOT allowance. Put $K=2^b$ and $m=N_j$. We will preserve $H_j$ on $m$ free bits while forcing the whole input to have one fixed label.

Follow the left child down $b$ levels. At each step from $H_{u+1}$ to $H_u$, force the right $H_u$ to zero and the last $H_0$ to one. The latter costs $p$ fixed ones, a constant polynomial graph. Forcing $H_u=0$ costs at most $(u+1)p$ fixed zeros. At level zero erase one full row. At each further level force its last leaf and one recursive child to zero. These fixes work regardless of all remaining entries.

Outside the retained block this costs at most

$$
\sum_{u=j}^{q-1}(u+2)p \ \le\ b(q+1)p\ \le\ (K-1)p^2.
$$

The last inequality uses $q+1\le p$ and $b\le2^b-1$. There are $N-m=(K-1)(m+p^2)$ positions outside the block. Thus at least $(K-1)m$ positions remain free to adjust the weight without changing the answer. Write $c$ for the number fixed to one.

Among the $Km+1$ weights $c,c+1,\ldots,c+Km$, at least $m+1$ share one label. Choose them in increasing order $w_0<\cdots<w_m$. For an input $x$ on the retained block of weight $r$, put ones on the first

$$
d_r=w_r-c-r
$$

free outside positions and zeros on the rest. We have $0\le d_0\le\cdots\le d_m\le(K-1)m$. Each outside position is consequently a monotone threshold of $|x|$ or a constant. All thresholds can be computed together in $O(N^2)$ AND/OR gates using the recurrence for “at least $v$ among the first $u$ bits”,

$$
T_{u,v}=T_{u-1,v}\lor (x_u\land T_{u-1,v-1}).
$$

The constructed input has weight $w_r$, hence always selects the same branch. Its output is $H_j(x)$. Substituting these monotone wires in the selected circuit gives a circuit of size $s+O(N^2)$ with at most $j$ NOTs for $H_j$. Apply the second premise. This proves the theorem, including $b=0$ when no padding is needed.

**Example.** With $p=2,q=1,b=1,j=0$, the retained block has four entries. Pin a zero row in the right block and the graph of zero in the last block. Four positions remain free. A binary label on the nine weights from two through ten takes one value at least five times. Those five weights suffice to carry the four-bit cube. This example tests the restriction alone. It lies outside the asymptotic prime regime.

**Asymptotic consequence.** For $q\ge2$ take $t=q\lceil\log_2(q+1)\rceil$ and the prime above. Then

$$
\log_2 N=q+4\log_2 q+6\log_2\log_2 q+O(1).
$$

The same apparatus therefore requires size $N^{\Omega(\log\log N)}$ for **every** split of $q$ resources between count-summary bits and NOTs. The additive $O(N^2)$ is negligible here. The polynomial cost of expanding one-read procedures leaves this superpolynomial conclusion unchanged. This extends the no-summary case of the recursive majority argument.

## 5. Simulating negations when the weight is nearly known

The reverse direction matters for interpreting Theorem 3. Fix a monotone Boolean function $f$ that already has an ordinary circuit of size $s$ on $n$ bits. If $|x|=k$ is known, each missing input can be recovered using positive tests alone,

$$
\neg x_i=\left[\sum_{h\ne i}x_h\ge k\right].
$$

After computing both signs of each input, compute each gate and its complement in parallel by De Morgan's laws. This has polynomial cost even for a circuit with shared intermediate results.

**Proposition 4 (consecutive weights).** For $0\le a\le b\le n$, there is an AND/OR circuit agreeing with $f$ throughout $a\le |x|\le b$, of size at most

$$
\operatorname{poly}(n,s)\sum_{u=0}^{b-a}\binom{n}{u}.
$$

In particular every constant-width band has polynomial cost if $s$ is polynomial.

**Proof.** Fix a candidate weight $k\in[a,b]$ and set $d=b-k$. For each subset $J$ of at most $d$ coordinates, clamp all entries of $J$ to zero. Form $C_{k,J}$ by the preceding positive simulation of the ordinary circuit, assuming the clamped vector has weight $k$. This is an AND/OR circuit on all inputs. It is required to be accurate only when $|x\setminus J|=k$, writing $x$ for its set of ones.

Build gates in decreasing order of $|J|$. For $|J|=d$ take $B_J=C_{k,J}$. Otherwise take

$$
B_J=C_{k,J}\land
\left[\sum_{i\notin J} B_{J\cup\{i\}}\ge n-k-|J|\right].
$$

All occurrences of the same subset at the same $k$ share their work.

- If $|x|=k$ and $f(x)=1$, every $B_J$ with $J$ disjoint from $x$ is one. The clamped input is unchanged and there are exactly $n-k-|J|$ unused zeros to give successful children.
- If $|x|=k+e$ with $0\le e\le d$ and $f(x)=0$, every $B_J$ with $J\subseteq x$ and $|J|\le e$ is zero. At size $e$ the clamped input has weight $k$ and is below $x$, so $C_{k,J}=0$ by monotonicity of $f$. At size less than $e$, all children obtained by adjoining a one fail by induction. At most $n-k-e$ children can succeed, strictly fewer than $n-k-|J|$.

Finally OR the gates $[|x|\ge k]\land B_{\varnothing}$ over $k=a,\ldots,b$. A positive input in the band passes at its actual weight. A negative input fails at all candidate weights. The subset count and polynomial threshold circuits give the stated size.

For two neighboring weights $k,k+1$, the key threshold is particularly simple. At weight $k$ there are $n-k$ zeros one may clamp without changing a true input. At a false input of weight $k+1$, clamping any of its $k+1$ ones exposes a false input of weight $k$. At most $n-k-1$ tests can then vote yes.

### From weight bands back to NOT gates

Let $h=\lceil\log_2(n+1)\rceil$ and fix a constant $c\le h$. Compute the high $h-c$ binary digits of $|x|$, retaining both signs with one NOT each. In descending order, if $z_\ell$ are the already obtained digits, the next is

$$
z_i=\left[|x|+\sum_{\ell>i}2^\ell(1-z_\ell)\ge 2^h-2^i\right].
$$

The high positions add to a string of ones. The comparison tests digit $i$. Repeated wires implement the positive integer weights with polynomial size since $2^h\le 2(n+1)$. Negate this digit once. The result identifies a consecutive band of at most $2^c$ weights. Use one copy of Proposition 4 for each band and select it using the computed signs. Alternatively a free count summary can directly identify the band, or supply any prefix of these high digits.

Consequently any monotone function with polynomial-size ordinary circuits has polynomial-size circuits with $h-c$ NOTs for **each fixed** $c$. The polynomial exponent can depend on $c$. This proof starts with a circuit for $f$. Applying it to a verifier instead does not eliminate the existential quantifier over witnesses.

## 6. The same question can carry SAT

To see the uniform issue without assuming hardness of the polynomial-graph predicate, take a fixed verifier for padded encodings of SAT. For each of $n$ formula bits supply two permissions, one for each possible value. A witness chooses exactly one permission per position and supplies a satisfying assignment for the selected encoding. On a formula input enable precisely its indicated permission at every position. Then $D=1$ iff the formula is satisfiable. The network, endpoints and four even runs are fixed for a given length. The only varying data are permissions. The one-per-position instances all have the same weight $n$.

This proves NP-completeness of the third-bit decision, and coNP-completeness of its complementary two-bit sufficiency question, on the constructed family with the promised four even answers. Certificates for the positive question are five successful runs with distinct answers. An algorithm deciding the positive question on arbitrary public apparatus descriptions in deterministic polynomial time would give $\mathrm P=\mathrm{NP}$. The circuit analogue concerns $\mathrm{NP}\subseteq\mathrm{P/poly}$.

One may put both phenomena in a single uniform family. At each $N=N_q$ from Section 4, use disjoint permissions for $H_q$ and for the paired encoding of an $N$-bit formula, and accept a witness for either branch. There are $3N$ permission inputs. Setting all formula permissions to zero restricts the answer to $H_q$ and preserves the weight of the first block. Setting the first block to zero gives the SAT reduction. Sizes can be chosen uniformly by trying primes in the stated interval, and by taking the first $q$ with room for a self-delimiting formula followed by zero padding. Choose the smallest eligible prime for each $q$. Since $N_q=2^{q+O(\log q)}$ and the prime interval has bounded endpoint ratio, the padding is polynomial. The lower bound in Section 4 is established on the polynomial-graph restriction. It gives no lower bound for the constant-weight SAT encoding itself.

For this combined monotone family, a superpolynomial size bound at $h-c$ NOTs, for any fixed $c$ with $h=\lceil\log_2(3N+1)\rceil$, would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ by Section 5. Conversely, if $\mathrm{NP}\not\subseteq\mathrm{P/poly}$, this family has no polynomial-size unrestricted circuits because of the padded SAT restriction. Section 4 reaches a **growing** deficit of order $\log\log N$ from $h$. Substituting that growing deficit into Section 5 gives a growing exponent, so the two inequalities do not meet. A polynomial upper bound in this circuit model would need a polynomial-time uniform construction to imply a deterministic polynomial-time SAT algorithm.

### The cost of getting a lived run

The [adjacent exchange experiment](../adjacent-exchange/README.md#5-what-can-be-computed-without-the-hidden-order) already gives the same probability for a single marker. Here it appears only in the joint parity of three answers. Section 3 gives eight even runs and $8m(A)$ odd runs. Under the uniform law on successful ordered pairs,

$$
\Pr[b_1\oplus b_2\oplus b_3=1]=\frac{m(A)}{1+m(A)}.
$$

For example take $p=2,t=1$ and request exactly the graph of a constant polynomial, with a unique coefficient encoding. The two masks below both enable two entries.

| Enabled positions | Number of witnesses | Answer vectors | Minimum record | Probability of odd parity |
|---|---:|---:|---:|---:|
| $(0,0),(0,1)$ | 0 | 4 | 2 bits | 0 |
| $(0,0),(1,0)$ | 1 | 8 | 3 bits | $1/2$ |

Every pair of answers is uniform in both cases. In a yes instance the probability of odd parity is at least one half. In a no instance no valid odd run exists. A polynomial-time sampler of runs within total variation $1/4$ of the uniform law on successes would therefore give a randomized polynomial-time SAT test with one-sided error. Check the returned runs directly and accept only a valid odd one. Three independent trials give success probability at least $1-(3/4)^3>1/2$ on satisfiable inputs. This would place SAT in RP. The four supplied even runs are easy to generate but alone give zero chance of observing an odd one.

This identifies the missing computational step in a sampling approach. It is enough to produce a valid odd run with inverse-polynomial probability whenever one exists. On the SAT restriction that already supplies a satisfying assignment. Nothing here gives such a generator, a general circuit lower bound, or a deterministic polynomial-time algorithm for SAT.

## 7. Reproduction and limits

Use Python 3.10 or later with assertions enabled. From this directory run

    python3 -B check.py

[check.py](check.py) reuses the [network builder and transition](../honest-rewrite/network.py) and calls [ranks.py](ranks.py) and [bands.py](bands.py). The latter two can also run independently.

| Check | Coverage |
|---|---|
| One-read pruning | 182,592 comparisons with brute force over all available subsets on small sampled networks, with fixed pins included |
| Converse | 11,520 circuit and mask pairs for three inputs and three binary gates |
| Unique extensions | 288 signed NOR truth cases, 1,280 raw two-read cases for one request across both permissions, 1,024 signed parity assignments and orientations including incorrect auxiliary values |
| Paired SAT | All 16 masks for two signed unit clauses on one variable, including four formula encodings at the same weight. All primary choices were checked. |
| Polynomial examples | All 1,056 masks across four small parameter pairs. For $p=3,t=2$, 298 masks need three bits and 214 need two. |
| Weight restriction | All 512 binary labelings of nine consecutive ranks on the small example, all 16 retained inputs and their cube edges. Larger instances use sampled chains. |
| Band simulation | All 197 monotone functions on one through four bits, all consecutive bands and inputs in each band, 22,480 comparisons |
| Binary count digits | Every mask through length 13 and every prefix length |

For the polynomial examples the program enumerates primary witness assignments and constructs their canonical gate extensions. It simulates both time orders and filters the resulting paths by the controls they use. Only the single-request test enumerates every raw pair of subsets. The small finite polynomial examples use truth tables for ease of checking. The general construction uses a polynomial-time verifier. The small examples check gadgets and counts, never the asymptotic lower bound.

The [recorded run](results.txt) used the original [closure.py](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/closure.py) to compare the state, write flag and firing vector on all 128,252 transitions routed through the test wrapper. To reproduce this optional comparison with a trusted copy, run

    python3 -B check.py --reference /path/to/kernel-R/research/order-necessity/closure.py

**Scope.** The extra permissions are an explicit input convention for this experiment. No lower bound is claimed for arbitrary preprocessing that sees the permission vector, for an input-dependent choice of network or endpoints outside the stated cost model, for random hosts, or for unrestricted Boolean circuits. The exact counting statement assumes the actual read identities and midpoint are absent from the public record. The results are about discrete networks and fixed-length, zero-error records.
