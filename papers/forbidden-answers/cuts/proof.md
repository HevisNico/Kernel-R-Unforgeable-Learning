# A cut from a circuit and a circuit from a cut

[Experiment](README.md) · [Gate checks](circuit.py) · [Ordered states](slots.py)

Circuits have a single Boolean output, constants, binary AND and OR gates, unary NOT gates, arbitrary depth and shared wires. Size counts gates. We use $\mathrm{AC}^0$ for polynomial size and constant depth with unbounded fan-in AND and OR and unrestricted negations. All size comparisons below allow polynomial overhead in the input length and the given circuit sizes.

The starting point is [Gülce Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*](https://eccc.weizmann.ac.il/report/2026/354/download/), especially Lemma 5.1 and Theorem 6.3. That proof uses a rank defined with the maximum number of decreases on an incoming chain. The question here is how much freedom a circuit has to choose a different rank. We give both conversions explicitly. The two-layer construction below specializes the monotone substitution argument in Lemma 5.1.

## 1. The cut criterion

Let $n=2^m-1$, $m\ge 2$, $r=m-1$ and $M=2^r$. Write $w(x)=|x|$. Edges set one zero bit to one. For a Boolean function $f$ put

$$
V=\{x:f(x)\ne (w(x)\bmod 2)\}.
$$

A cut $U\subseteq V$ contains $0^n$ if it belongs to $V$, excludes $1^n$, and satisfies $x\in U\Rightarrow y\in U$ for every edge $x\to y$ with both ends in $V$. Such a cut exists exactly when there is no path in $V$ from bottom to top. The states reachable from the bottom in $V$ give the least cut, taking the empty set if the bottom is absent.

**Claim.** Polynomial-size circuits for $f$ using at most $r$ NOT gates exist exactly when $f$ and some cut $U$ both have polynomial-size unrestricted circuits. At finite size every cut is realizable by the following construction.

### Reading a cut

List the NOT outputs in topological order, most significant first. Append constant zero bits if necessary to get $r$ bits. Let $z(x)$ be their unsigned value and set

$$
D_C(x)=2(M-1-z(x))+f(x).
$$

On an increasing edge the first changing NOT output must fall. Its input is monotone in the original inputs and the preceding NOT outputs, which stayed fixed. If all NOT outputs stay fixed, the final output cannot fall. Thus $D_C$ never decreases, and increases by at least one whenever $f$ changes. This argument allows arbitrary sharing.

On an edge in $V$ the output changes and weight increases by one. Hence

$$
U_C=\{x\in V:D_C(x)>w(x)\}
$$

is forward closed. At a marked bottom $D_C$ is odd and positive. At the top $D_C\le n$. This gives the required endpoints. Reading the wires and comparing integers takes polynomial size.

### Realizing a prescribed cut

Set

$$
D(x)=w(x)+2\mathbf 1_U(x)-\mathbf 1_V(x).
$$

Its parity is $f$. Its values lie in $[0,n]$ by the endpoint conditions. A decrease across an edge would require the offset to go from $+1$ to $-1$, exactly the transition forbidden by closure. So $D$ is monotone.

For $1\le k\le n$, let $H_k=[D\ge k]$. It is zero below weight $k-1$ and one above weight $k$. We need monotone circuits for these thresholds without paying for the NOT gates inside the supplied circuits for $f,U$.

* First build an unrestricted circuit for $H=H_k$ by evaluating the displayed formula. Push negations to the inputs by keeping both polarities of each gate. This costs linear overhead.
* For each input $i$, write $y=x_{-i}$ and replace the negative literal $\neg x_i$ by
  $h_i(y)=H(0,y)\lor[|y|\ge k]$, where the zero fixes coordinate $i$. We have $H(0,y)\le h_i(y)\le H(1,y)$. On a true input every true negative literal stays true. On a false input every false negative literal stays false. The resulting output is therefore unchanged.
* To build $h_i$ monotonically, only weight $k-1$ needs the circuit for $H(0,y)$. There replace each negative literal $\neg y_j$ by $[|y_{-j}|\ge k-1]$, which is exact on that layer. AND the result with $[|y|\ge k-1]$ and OR it with $[|y|\ge k]$. Thresholds have polynomial-size monotone circuits by counting how many initial inputs meet each threshold. All replacements can be shared.

It remains to read the low bit of $D$. Compute its bits $D_b$ in decreasing order, $b=r,\ldots,0$. After computing each bit except the last, use one NOT gate to save its complement. For each possible higher prefix $p$ of length $r-b$, let $p_i$ denote bit $i$ counting from the right, starting at zero. Use

$$
D_b=\bigvee_{0\le p<2^{r-b}}
\left(H_{(2p+1)2^b}\ \land\
\bigwedge_{\substack{b<j\le r\\p_{j-b-1}=0}}\neg D_j\right).
$$

For the true prefix $q$, a passing threshold requires $p\le q$. The mask requires every one bit of $q$ to be a one bit of $p$, hence $q\le p$. Only $p=q$ can contribute, and its threshold reads exactly bit $b$. There are $n$ terms in total. The first NOT input is $H_M$, the output is $D_0=f$, and $D_C=D$. Consequently $U_C=U$.

**Other lengths.** If $n+1$ is not a power of two, put $r=\lceil\log_2(n+1)\rceil-1$. Then $D=w+\mathbf 1_V$ already fits in $[0,2^{r+1}-1]$ and is monotone. The same readout works with constant-zero thresholds above $n+1$. Every unrestricted polynomial-size family meets this budget at these lengths.

## 2. Turning transitions into a single output

Consider layers $0,\ldots,d$ with a single source and sink. Interior labels are bit strings. A link from $x$ in layer $i-1$ to $y$ in layer $i$ exists when some string $a$ passes $V_i(x,y,a)$. Use at least one witness bit per link, adding a dummy bit if needed. A consistent choice consists of sets $S_i$ of labels containing the source, excluding the sink, and carrying membership across every link.

We give a function $F$ for which cuts induce exactly the consistent choices, with polynomial cost in both directions. The number of layers, widths and verifier sizes must be polynomial. If a verifier is a circuit, extend its witness by one value per gate. Checking each local gate equation and the output bit in parallel gives a constant-depth test of the same existential relation.

### The order of insertions

Give each label bit and witness bit two fresh positions. A choice sets one of them. Filling sets the other and erases the choice. For each link in order perform these steps.

1. Choose the next label, then the witness, one bit at a time in a fixed order.
2. Check $V_i$ immediately after the final witness choice. This check occupies a state and consumes no extra bit.
3. Fill the witness pairs, then the preceding label pairs, in a fixed order.

The source and sink have width zero. Add single padding positions at the ends to reach $n=2^m-1$, taking $M=2^{m-1}\ge 2d$ and enough space for all pairs. The state between links has only the current label exposed. Every earlier pair is full and every later pair is empty. Call this state $c_i(x)$ for label $x$. Use the actual bottom and top for the two endpoints.

For each step define a flag. A choice uses OR of its pair, a fill uses AND of its pair and padding uses the bit itself. The sum of the flags is exactly $w$, even out of order. Let $t$ be the number of consecutive true flags starting with the first. A state is ordered if the flags consist of ones followed by zeros, equivalently $t=w$.

Define $F$ to be one for even $t$ and zero for odd $t$. Flip this answer only at an ordered state that fails its scheduled check. The output is in $\mathrm{AC}^0$. Each possible first missing flag is a conjunction of earlier flags and one negated flag. Order is the conjunction of adjacent implications. Neither a weight counter nor parity on arbitrary input bits is required.

### Why the encoding works

An ordered state is marked exactly when it passes its check, if any. From an ordered marked state a step out of order leaves the first missing flag missing, so $t$ and the output stay fixed while weight changes parity. The new state is unmarked. Thus a marked path starting at a center cannot leave the order. Between centers the two labels are fixed at verification, and filling removes every trace of the chosen witness. A marked path between consecutive centers exists exactly for a valid link.

Restrict any cut to the centers to obtain $S_i$. Conversely, given $S_i$, select only ordered marked states. From the last check up to but excluding the next check use membership of the current label in $S_i$. At the next check switch to membership of the new label in $S_{i+1}$. Use the source value before the first check and the sink value from the last check onward. The required label stays exposed throughout each interval. Closure at a switch follows from the verified link. All other marked steps preserve the selected label. This proves the equivalence, including for cuts with unreachable states.

If there is no source-to-sink path, $r$ NOT gates suffice by Section 1. They are necessary. Along any fully ordered chain the unmodified output has $M$ drops from one to zero. Flipping one value destroys at most one drop. At least $M-d\ge M/2$ drops remain, and $r-1$ NOT gates permit at most $2^{r-1}-1$ drops by the transcript argument. With a path, $M$ drops are possible and $r$ gates cannot suffice.

### Consequence for constant depth

Suppose a family in $\mathrm{P/poly}$ admits the budget at every length but cannot meet it in polynomial size. Section 1 localizes the obstruction to lengths $2^m-1$. Use its marked cube as the layered graph, with one layer per weight and one link per marked edge. If either endpoint is absent, the empty cut or all marked states suffice, so only lengths with both endpoints marked matter. Illegal labels can be isolated. Extend a cut of the cube by rejecting those labels, and restrict in the reverse direction.

Each link tests the layer weights, the single-bit change and the two values of the original function, so it has a polynomial-size circuit. The encoding above produces a family in nonuniform $\mathrm{AC}^0$ with the same obstruction. Choose a fixed integer $C$ large enough to pad each length to $2^{Cm}-1$ and use a constant function at other lengths. This preserves polynomial size in both directions and keeps lengths distinct. Conversely $\mathrm{AC}^0\subseteq\mathrm{P/poly}$. Thus for this question about families already in $\mathrm{P/poly}$, it suffices to study constant-depth outputs.

**Why the target is sufficient.** Even for nonuniform functions the least cut would be small if $\mathrm{NP}\subseteq\mathrm{P/poly}$. Given an ordinary circuit description and a state, existence of a marked path from the bottom to that state is in NP. A verifier checks at most $n+1$ states against the circuit. Hardwire the original polynomial-size circuit description into the hypothesized circuits for this NP language. This supplies a small cut. The argument does not assert that hardness of the least cut implies hardness of every cut.

## 3. Locating the separator at the first NOT

Use two links with one $q$-bit middle label $x$, witnesses of the same length $a\ge 1$ and tests for sets $A,B$. Take $q+2a\le M-1$ and $M\ge4$. Put $M-q-2a$ padding positions first and $M-1-q-2a$ last. Each middle state $c(x)$ has weight $M$ and is marked. A path reaches it from the bottom exactly for $x\in A$. A path reaches the top from it exactly for $x\in B$.

Suppose $A\cap B=\varnothing$. A consistent middle choice is precisely a separator $A\subseteq S\subseteq\overline B$. The construction uses exactly $r$ NOT gates, and so must every circuit within budget. At the middle $f=1$ and

$$
D_C(c(x))>M
\quad\Longleftrightarrow\quad z(c(x))<M/2
\quad\Longleftrightarrow\quad
\text{the first NOT input is one}.
$$

Every circuit therefore exposes a separator at that wire, in any topological ordering of its NOT gates. Every separator is attained by building the corresponding cut. Evaluating the wire on $c(x)$ uses the two bits $(x_i,1-x_i)$ of each label pair and constants elsewhere. This is a polynomial-size **ordinary** circuit on $x$ if the original circuit is small.

For a disjoint NP pair over all string lengths, encode a string $u$ as $u1$ followed by zeros up to length $q$. Reject the all-zero encoding in both tests. Pad the two verifiers to a common nondecreasing polynomial witness bound $a(q)$ including local gate checks. At each sufficiently large $M$ choose the largest $q$ with $q+2a(q)\le M-1$. Smaller lengths can use constants. For any input length $k$, the first power of two $M$ accommodating $q=k+1$ is polynomial in $k$. A separator at each padded length restricts to a separator at every original length. In the other direction, use the original separators for lengths below $q$ and select by the delimiter. This proves the family statement without assigning multiple functions to one input length.

## Counting negations on the original graph

Take $q=\binom v2$ edge bits for $v\ge 4$ vertices. The tests in the [experiment](README.md) check a two-bit color at each vertex and the required edge parity. A sequence of running parity bits can be supplied with each witness to make the check constant depth, or one may use the parity test directly for the finite experiment.

Let $L=\lfloor v^2/3\rfloor$. A three-colorable graph has at most $L$ edges. For class sizes $a,b,c$ there are at most $ab+ac+bc$ edges, maximized by balancing the three sizes. Adding the edges of a balanced complete tripartite graph in any order forces a separator to alternate from one on this whole chain. It must drop $\lceil L/2\rceil$ times. Thus the exact minimum number of NOT gates for a separator on the **raw edge bits** is

$$
\left\lceil\log_2(1+\lceil L/2\rceil)\right\rceil .
$$

Indeed the transcript gives the lower bound. For the upper bound use even parity of $\min(|E|,L)$. Apply the bit readout in Section 1 to $1+\min(|E|,L)$ with the indicated number of NOT gates. This integer fits, has the desired low bit and has monotone threshold tests.

At the middle state both polarities of each edge are present. Even and odd parity can be maintained together by AND and OR gates of linear total size using these pairs. Both wires of every edge are necessary for the monotone input to the first NOT gate. Adding a first edge forces a fall, so the decreasing wire must matter. Adding the same edge after a different edge forces a rise, so the increasing wire must matter too. This concerns the restriction to middle states. It gives no lower bound beyond polynomial size on the full circuit.

## 4. Which answers are forced across all circuits?

Here the reader may choose the next input after seeing the entire vector of NOT outputs on earlier inputs. This tests whether adaptive observations can recover more than the value at a single middle state.

**Model.** On an input of length $k$, use a polynomial-time computable length $n(k)=2^m-1\le\operatorname{poly}(k)$ and a Boolean function $f_k$ on that many bits, evaluable in deterministic polynomial time, uniformly in $k$. Write $f=f_k$ and assume that at least one circuit for $f$ fits the budget $r=m-1$. A deterministic polynomial-time reader can request the NOT transcript on $O(\log(k+2))$ chosen states of this same circuit. Use one fixed topological order and pad with zeros as in Section 1. The reader must return the correct bit for **every** finite circuit within budget and every allowed order. It has no access to the rest of the circuit description.

**Claim.** The languages obtainable this way are exactly $\mathrm{NP}\cap\mathrm{coNP}$. One request suffices for the reverse inclusion. If we additionally require that a polynomial-size realization exists at each length, keeping the same correctness condition, the class is exactly $\mathrm{NP}\cap\mathrm{coNP}\cap\mathrm{P/poly}$.

**Upper bound.** Consider just the circuits built from cuts in Section 1, including cuts of arbitrary finite circuit size. On a request $x$ their answer is

$$
z(x)=M-1-\lfloor D(x)/2\rfloor .
$$

At an unmarked state this is fixed. At a marked state one membership bit of $U$ determines the entire transcript. Use the prescribed membership at the two endpoints. Expand the reader into a binary tree by branching on that bit, retaining inconsistent branches for now. There are polynomially many nodes. Impose the reader's time and query bounds even on inconsistent histories.

A branch prescribes some marked states in the cut and others outside. Include the marked bottom with the positive prescriptions and the marked top with the negative ones. The branch is impossible exactly when there is a marked path from a positive prescription to a negative one. A path of length zero covers contradictory answers to a repeated query. For sufficiency in the other direction, take all marked states reachable from the positive prescriptions. This cut realizes the entire branch, including its adaptive queries.

To certify output $b$, give one conflicting path for every leaf returning $1-b$. Each path has length at most $n$ and can be verified by evaluating $f$ along it. At least one branch is realizable. The same certificate rule works for both values of $b$. This proves the upper bound. If a small circuit also exists, give one such circuit and its order as advice and simulate the reader. This adds the $\mathrm{P/poly}$ bound.

**Polynomially many readings along resets.** The same classification holds if the reader makes polynomially many requests on a constant number of labeled chains. Require that on each realizable execution any two marked requests with the same label are connected in one direction by a marked path. The chains may depend on previous answers and may be interleaved. On each chain membership in a cut is a threshold in the weight, since selection persists along marked paths. For $c$ labels simulate the reader for all $(n+2)^c$ choices of thresholds in $\{0,\ldots,n+1\}$. This covers every realizable execution of the constructed circuits. Discarding an opposite answer again needs just one path conflict. The bound also applies when requests visit successive marked states along one reset history.

**Lower bound.** For $L\in\mathrm{NP}\cap\mathrm{coNP}$ take $A=L$ and $B=\overline L$ in Section 3, with uniform polynomial-time verifiers. Their local circuit checks and the ordered-state test are uniformly evaluable in polynomial time. At each encoded input exactly one of the two links admits a witness. Every first NOT input therefore equals the required bit. Complement the first transcript bit to read it. If $L$ also has small circuits, $L$ itself supplies a small separator and the construction gives a small realization.

With polynomial advice for the reader and evaluator the same proof gives $(\mathrm{NP/poly})\cap(\mathrm{coNP/poly})$ in the finite-size model. For the reverse inclusion hardwire the two advice strings in the verifier circuits at parameter $k$.

**Scope.** In particular, a uniform reader recovering three-colorability this way would imply $\mathrm{NP}=\mathrm{coNP}$. The proof needs correctness even on large circuits and a polynomial list of candidate executions. What can be forced by polynomially many unrestricted adaptive requests remains open here. For the related notion of an oracle reduction correct for every separator of a disjoint pair, see [*Disjoint NP-Pairs*, Definition 2.3](https://cse.buffalo.edu/documents/selman/NPpairs.pdf#page=5).
