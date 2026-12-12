# Kernel R · What one response reveals before two histories merge

*Research note for review · 12 December 2026 · M2 with a partially observed order*

The [last-writer experiment](../README.md) removes one lesson, fixes an opening and permits a new order for the suffix. Here **all lessons remain**. The public schedule fixes the order of the blocks. Only the order inside designated pairs is private. Every permutation, even a rejected one, fills every port.

On the [sixteen-clause example](../../abstentions/README.md), 64 private inputs have identical ordinary FIRE responses, dose counts and final memory. Only four would still meet the required responses if two neighbouring public lessons traded places. Reading one named contact at step 1,522 identifies those four. By step 1,523 the state is exactly what it would have been without the measurement.

Three questions require different information.

- **What would happen to this run?** A single bit recorded during the run answers the exchange question. In the worst case the ordinary record alone can no longer answer it.
- **Could another run change only the last response?** Matching the earlier response word and changing the last bit is NP-complete, even given a fully named reference order.
- **Can we find such a run efficiently?** Two exact procedures work on the example. Both have explicit families on which their cost grows superpolynomially.

The [offline replay](replay.html) and [finite checks](results.txt) use a discrete cell with threshold and cap one and a growing set of ports. The arguments are on paper. No Lean or physical implementation is claimed. P versus NP remains open.

## 1. Start with three lessons

A port starts at zero. With threshold and cap both one, a nonempty lesson that meets a full port **fires**, returns 1 and changes nothing. Otherwise it returns 0 and fills every port it touches. Write $A=\{h,p\}$, $B=\{h\}$ and $T=\{p\}$.

| Order | First two answers | Full ports before $T$ | Answer at $T$ | Full ports after $T$ |
|---|---|---|---|---|
| $B,A,T$ | 0, 1 | $h$ | 0 | $h,p$ |
| $A,B,T$ | 0, 1 | $h,p$ | 1 | $h,p$ |

The very contact that reveals whether $p$ was full makes it full in both runs. Every later experiment on the cell starts in the same complete discrete state. Couple the experimenter's randomness and use induction on the next requested lesson. Even adaptive experiments that write have identical future observations. A record of which lesson came first would settle the question immediately.

## 2. What the observer receives

The public data give the port set of each lesson, the block schedule, a prescribed word of responses up to the last lesson, and the final memory. The response word says which **time slots** fired. It does not disclose which member of a private pair occupied the first slot. A complete named reference order is supplied separately for the search problem. The alternative order need not match that reference inside private pairs.

The [repository audit](../README.md#7-repository-audit-trail) covers the underlying M2 rule and the difference between an actual and a possible past. Three details matter for this experiment.

- [Predictability](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/General.lean) makes finding some order for a common endpoint trivial. Reproducing intermediate responses is an extra constraint.
- The [cycle of slots](../README.md#32-assignments-from-whole-writes) synchronises occurrences of a variable. Here the required first response at every pair enforces consistency. No lesson is deleted.
- [Rigidity of non-writing reads](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderRigidity.lean) concerns reads that never change the state. Our measuring contact can write. The state agrees again at the end of the pair.

## 3. One adjacent exchange

**Theorem.** For any CNF formula $F$ on $n\ge1$ input bits, the construction gives one curriculum, two public schedules and a known reference run. Their numbers of ports, events and incidences are linear in the number of inputs and literal occurrences plus the number of clauses. Every lesson has at most three ports. Every port belongs to at most three lessons. All lessons are distinct. Every permutation ends with every port full.

Each public schedule is a list of fixed events and designated private pairs occupying adjacent slots. The two neighbours $C,D$ are fixed events. A history uses every lesson exactly once. An accepted history must reproduce every prescribed response before the final singleton $T$. Write $T=1$ when that last lesson fires and $T=0$ when it writes. The required outcomes are $C=1,D=0$. The early schedule asks for $C,D$ in this order. The late schedule asks for $D,C$. The two corresponding chronological responses are therefore 10 and 01. All other required responses are identical.

Let $m$ count the satisfying assignments of $F$. The table counts **fully ordered histories**, including every private choice.

| Public order | Accepted with $T=0$ | Accepted with $T=1$ |
|---|---:|---:|
| $D,C$ | 1 | $2^n$ |
| $C,D$ | 1 | $m$ |

The known order with $T=0$ is constructible without solving $F$. Within either row the two proposed complete response words differ in the last letter alone. The comparison between rows also transposes the two public events and their required responses.

### Boolean checks

A run is active when its flag $s$ is 1. Enforce $s\lor\neg x_i$ for each input. A zero flag forces $x=0^n$. Compute the output literal $y=F(x)$ with binary gates. Every gate uses its full truth relation. For $z=a\lor b$ use

$$
(\neg a\lor z),\quad(\neg b\lor z),\quad(a\lor b\lor\neg z).
$$

For $z=a\land b$ use

$$
(a\lor\neg z),\quad(b\lor\neg z),\quad(\neg a\lor\neg b\lor z).
$$

Signed wires and repeated inputs are allowed. A singleton fold passes its literal through. For constant false and true use $x_1\land\neg x_1$ and $x_1\lor\neg x_1$. Thus each $s,x$ allowed by the flag has a unique internal labelling.

### How the cell enforces a label

Give each literal occurrence a separate site on its variable's cycle. Include an occurrence of $\neg s$ and one of $y$ for $C$, and one extra marker site for $s$. For an ordinary site $i$ let $h_i$ be a private common port, $e_i$ the link to the next site on its cycle, and $P_i,N_i$ two initially empty ports. At that site present the following two lessons as an adjacent private pair, with the required response 01.

$$
L_i^1=\{h_i,e_i,P_i\},\qquad L_i^0=\{h_i,e_{\mathrm{prev}(i)},N_i\}.
$$

The first must write. Its identity selects the bit. The other fires on $h_i$. A 1 immediately followed around the cycle by a 0 would make two first lessons write the same $e_i$, which is impossible. A nonconstant cyclic word has such a transition, so the bit agrees throughout the cycle. Conversely a constant choice on each cycle gives disjoint first writers. A one-site cycle uses the same link on both alternatives and also works.

At the marker site for $s$, replace $P_i$ by a fresh $r$ and omit $N_i$. This leaves $r=s$. Each of the ordinary Boolean checks is now one public lesson on the selected literal ports, positive $P_i$ or negative $N_i$. Require FIRE. Inductively these tests write nothing on an accepted prefix, so each checks its intended disjunction in the original assignment. This is a filter on possible orders. The cell does not choose satisfying internal labels for us.

### The two public neighbours and cleanup

Let $a$ be the port for $\neg s$ and $b$ the port for $y$. Give a fresh port $d$ to

$$
C=\{a,b,d\},\qquad D=\{d\}.
$$

With $D$ first, $d$ is full when $C$ is attempted, so $C$ always fires. With $C$ first, the named outcomes are preserved exactly when $\neg s\lor F(x)$. If this is false, $C$ itself fills all three ports and $D$ fires. The required record has already failed.

After the two neighbours, present the two singleton lessons on $P_i,N_i$ at each ordinary site in private order with required answers 01. Exactly one is empty, so the order is forced. Present singleton lessons for all $h_i,e_i$ with answer 1. Finish with $T=\{r\}$. This gives the table. The choice at every pair is forced by the labels, and conversely every accepted order supplies precisely these labels. With one marker, an accepted run is full just before $T$ except possibly at $r$.

Each port has a singleton, including $D$ and $T$. Whatever the permutation, each port is full by the time its singleton finishes. A hub or link occurs in two choices and its singleton. A literal port occurs in one choice, at most one check and one singleton. The other ports occur twice. This proves the claimed bounds, including on rejected runs. For a fixed accepted late order, the state just before the two neighbours suffices to test the swap. If the swap succeeds, only $D$ writes in this block in both orders, so the state and every later response agree. Finding an accepted late order with $s=1$ on which that swap succeeds is exactly SAT.

## 4. A read of the lived history

**Counterfactual.** Keep all private choices of an accepted active late run fixed. Would moving $C$ immediately before $D$ have preserved the named responses?

For $s=1$, the answer is the value of $b$ just before the two neighbours. With $D$ first, $C$ leaves $b$ untouched. In the ordinary cleanup the empty port of the output pair comes first. The first identity alone therefore answers the question. An experimenter who controls this one cleanup pair can put the singleton on $b$ first, followed by its complementary singleton, and save the first response. It is $F(x)$. The location of this output pair is fixed by the construction before the private choices are made. The pair of responses becomes $(F(x),1-F(x))$.

Both orders of these two contacts fill the same two ports, with the same singleton doing the writing. Immediately **after the pair** the whole state is restored to the ordinary trajectory and the rest of the schedule is unchanged. The intervention can alter the local response word. Its first contact sometimes writes. This is compatible with the repository's non-writing rigidity theorem.

**One bit is necessary in the worst case.** For any nonconstant $F$, choose two active late inputs with opposite outputs. All required responses, the terminal response, all per-step dose counts, all per-step lesson sizes and the final memory agree. Each ordinary choice writes three doses, the active marker writes three, the cleanup pairs each write one, and public events have fixed outcomes. Any rule that only sees that common view gives the same answer on both inputs. Recording the one live response above suffices. Revealing the full chronological identity list would also suffice by simulation.

**If the question is chosen later.** Concatenate $k$ disjoint copies of the active late protocol for the identity function on one bit. This still uses one discrete cell, with fresh ports for each copy. All $2^k$ private inputs have the same ordinary public view. Asking about the exchange in copy $i$ retrieves $x_i$. A zero-error additional record of fixed length that permits any one of these questions after the run must distinguish all $2^k$ inputs, so it needs at least $k$ bits. Keeping each output pair's first identity suffices. This counts extra stored information and permits unlimited postprocessing. It says nothing about circuit size on an explicit formula.

### Two distinct bits

The counterfactual just measured is $F(x)$ for a **particular** active history. The final singleton reads $s$. In a late run $s$ can be one even on a failed assignment. In an early run with the prescribed earlier responses, $s=1$ implies $F(x)=1$. This conditioning is essential.

If $g_j$ is the number of doses written at slot $j$, the single-marker construction with $N$ ports obeys

$$
T=1-N+\sum_{j<\mathrm{last}}g_j .
$$

Each port receives exactly one dose and the last singleton writes $1-T$. The earlier counts determine the final response by addition. If just the first slot of the marker pair is unmetered, every remaining preterminal count is identical on all accepted early histories. The omitted number is $2+s$. Deciding whether $T=1$ is possible stays NP-complete, even with those other counts and the full zero reference. This claim assumes that the omitted count is not recoverable from a separate log of the marker lesson's identity or arity.

## 5. What can be computed without the hidden order?

An order is a polynomial certificate verified by replay. Section 3 gives the converse reduction from SAT. This establishes NP-completeness of changing the last answer while reproducing the prescribed prefix. The unrestricted endpoint question on these same curricula has the constant answer yes. Also, if there is an active solution, the ordinary early prefix is compatible with both last answers. Membership of 1 in the possible answers does not identify which answer actually occurred.

**Recovering the feasible prefixes.** Add marker sites for a selected list of inputs $x_I$, with their own final singletons after $T$. The accepted early suffixes, including multiplicities over histories, are

$$
\{(0,0^{|I|})\}\ \uplus\ \{\!\{ (1,x_I) : F(x)=1\}\!\}.
$$

Each satisfying input contributes one active order. A prefix can have many extensions. One fixed tagged curriculum suffices for all queries about the listed bits. Take $I$ to list all inputs in order and require the flag to be 1. A total polynomial-time rule that is correct whenever a prefix forces the next bit would decide SAT. Choose successively and verify the completed assignment. If the current prefix has an extension and both answers work, either preserves extendibility. A rejection at the end is conclusive under this guarantee. This applies the [forced-decision induction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/SelfReduction.lean) to the new protocol. A reference with flag zero is not a witness of a flag-one prefix.

**Where the apparent probability gain comes from.** In the single-marker version, draw uniformly among all accepted early orders before looking at $T$. Then

$$
\Pr[T=1\mid\text{required early prefix}]=\frac{m}{1+m}.
$$

The probability is zero on an unsatisfiable input and at least one half on a satisfiable one. Drawing an active late input uniformly and trying the swap succeeds with probability $m/2^n$. The unique anchor and the one-to-one encoding prove both formulas. A polynomial-time uniform sampler of accepted early orders would give a one-sided randomized SAT algorithm by replay and verification. A deterministic polynomial-time estimate of the first probability with additive error strictly below $1/4$ would decide SAT by thresholding at $1/4$. The experiment supplies neither primitive. Sampling arbitrary private orientations or choosing an arbitrary accepted order does not have the conditional distribution.

## 6. Two algorithms tested on the public data

### Recover the constraints from the contacts

The input format declares the blocks and the fixed outcomes. Each private initial pair has a Boolean choice of first member. For each port, list the literals saying that a first member fills it. A common hub or link must have exactly one such writer because choices write disjointly and its later singleton must fire. There are two candidates, so this gives an equality or a complement relation. The paired cleanup requires exactly one of its two rails to have been written. Each rail has one candidate. Contract these relations by traversing the signed graph. On the promised format no inconsistent cycle exists.

An ordinary test must meet at least one selected writer. It becomes a disjunction of its port literals. For early $C$, drop the still empty $d$. For late $C$, drop the entire test. A required readout pins the corresponding component. This reconstruction also runs backwards. Put each selected writer first, use the fixed tests, then put each empty cleanup port first. Replay verifies the ordered result. The public decoder in [public.py](public.py) receives renumbered ports and shuffled blocks within the relevant phases. It receives no source formula, variable names or gate types. As with all decoders in this note, the specified public block format is assumed.

**Counting.** Multiply the local zero-one tables that mention one chosen variable and sum over its two values. Keep a successful choice for reconstruction. Summing out a variable preserves the number of completions of every remaining assignment. With $w$ the largest number of remaining neighbours at elimination, dense tables cost $2^{O(w)}$ times polynomial overhead, including integer bit costs. The implementation uses minimum current degree. Even an easy source $\bigwedge_{i<j}(x_i\lor x_j)$ gives a clique on the $n$ inputs through the gate rows, so this dense procedure has $w\ge n-1$ regardless of order. An all-ones input works immediately.

### Repair an actual reference order

For each contracted component let $z_i=1$ mean that its choices are reversed relative to the reference. In each test let $A$ be the components supplying a full port in the reference and $B$ the components supplying an empty one. Remove tautologies first. The exact obligation is

$$
\left(\bigwedge_{i\in A} z_i\right)\Longrightarrow
\left(\bigvee_{j\in B}z_j\right).
$$

Every reference check fired. Consequently $A$ is nonempty and $|B|\le2$. Impose the desired marker changes. The implementation propagates singletons and optionally fixes variables occurring with only one polarity in the remaining rows. The latter preserves existence and can change counts.

If all original supports of a test have been turned off and no replacement is on, a replacement must change. With none available the branch fails. With one available it is forced. With two available the algorithm branches on changing or keeping one of them. When no obligation fails, every undecided variable can stay as in the reference. This proves correctness by induction on the free components. With only one possible replacement per test and no pure-variable shortcut, the forced additions give the least feasible set of changes if one exists.

For a quantitative bound take a maximal matching of size $r$ in the graph of remaining two-way replacements. Its $2r$ endpoints meet every such pair. Branch only on these endpoints. Each path fixes a new endpoint at each split, giving $O(4^r\,\mathrm{poly}(N))$ time for existence and one replay, with $N$ now the input size. A two-way choice alone does not force any branching if its test never loses all support.

### An explicit failure of the repair strategy

Put $t$ independent exclusive choices $(a_i\lor b_i)\land(\neg a_i\lor\neg b_i)$ first. Then require all four sign patterns on $u,v$ as binary clauses. Finally include $(\neg a_i\lor\neg a_j\lor\neg u)$ for all $i<j$. This joins the otherwise separate choices to the impossible core for $t\ge2$.

Use the supplied zero order, pin the active flag and retain the displayed gate order. Unit propagation forces every conjunction input and hence the output of each source clause. It leaves the two-literal source clauses. Each last three-literal clause still has an intermediate OR whose inputs are $\neg a_i,\neg a_j$. If both $a$ bits change, that OR can become false while $\neg u$ remains true. Otherwise it can stay true. None of these rows forces an early choice of $u$ or rules out a choice of one bit per pair. All remaining variables have both polarities.

In the stated scanning order the first unresolved pair needs either $a_i$ or $b_i$. Changing the chosen endpoint satisfies the positive clause. Keeping it forces the other endpoint. The negative clause allows both possibilities separately. Forced repairs on the later ORs do not cut these branches. After all $t$ choices, trying either alternative for the final positive $u,v$ forces both true by the mixed clauses, or leads to a direct conflict. The first $t$ decisions and the final fork therefore form a complete binary tree of depth $t+1$ with $2^{t+2}-1$ nodes for this rule. The input size is polynomial in $t$.

A two-sided check of $u$ with unit propagation rejects the whole family immediately. The provided probe tries every component and only rejects when both signs fail. It abstains on the eight clauses containing all sign patterns on three inputs in the tested encoding. The exact repair procedure rejects that example. The example limits the probe and the first tree limits one search rule. Neither limits unrestricted algorithms.

## 7. Replay and controls

Use the [16-clause input from PR 63](../../abstentions/README.md) with all sign choices on $x_5,x_6$ in each $x_i\lor(\pm x_5)\lor(\pm x_6)$ for $1\le i\le4$. If $x_i=0$, one of the four clauses fails for any fixed suffix. Thus the only viable four-bit prefix is 1111 and it has four completions. This gives independent ground truth. The [Latin construction](../../latin-search/README.md) encodes the same prefix set with changed signs. Here the query pins responses in a single fixed curriculum.

| Measurement | Result |
|---|---|
| One marker, 1,376 ports and 2,212 lessons | One known early order ends in response 0. Four others match all 2,211 earlier responses and end in 1. The public decoder reconstructed and replayed all four. |
| All 64 active late inputs in that version | Identical entire ordinary response and dose records. Recording only step 1,522 in the modified cleanup predicts exactly the four successful swaps. The states are restored by step 1,523. |
| Flag plus four input readouts, 1,388 ports and 2,232 lessons | Early counts are four at 1111 and zero elsewhere. Late counts are four at each prefix. Both use the same public incidence data. |
| Public decoder after scrambling | 54 Boolean components and at most eight remaining neighbours in the tagged experiment. A separate 128-input conjunction fixing 32 bits has $2^{96}$ active early histories and peak three. |
| Reference repair | Seven search nodes to find one active history on the 16-clause input. The positive-pair case at 48 inputs needs no branch after pure-literal fixing. The connected example at $t=10$ takes 4,095 nodes before the separate two-sided probe is added. |

### Reproduce

Download [replay.html](replay.html) and open it offline. Compare inputs 111000 and 111100 in each of the three modes. The page carries the actual lesson incidence and one schedule recipe per active input. It computes the responses locally. The UI shows the private inputs so that the reader can vary them. They are excluded from the observer's view.

Run `python3 -B run.py` in this directory with Python 3.10 or later and assertions enabled. It checks the embedded schedules against the model without rewriting the page. After a deliberate change to the generator, `python3 -B export.py --refresh` replaces the embedded data.

The [reference output](results.txt) also includes `node test_page.js` with Node 18 or later. This optional check runs all 192 replays, the mode buttons and the input toggles using stand-ins for the browser controls. It does not test visual rendering. Both suites use only their standard libraries.

- [cell.py](cell.py) and [verify.py](verify.py) implement the transition and check small unrestricted pair orientations, internal gate labels, ordinary permutations and truth tables.
- [measure.py](measure.py) checks the intervention and the eight deferred exchanges.
- [public.py](public.py) and [experiment.py](experiment.py) reconstruct and replay from the anonymised blocks in [public-example.json](public-example.json). The test reverses the two clock entries in memory to compare the schedules. No source formula is passed to the decoder.
- [repair.py](repair.py) and [check_repair.py](check_repair.py) implement reference repair, the independent probe and adverse controls.

**What remains open.** A one-bit sensor can report the fate of a proposed run. The missing procedure must find a compatible successful run or correctly deal with its absence from public data alone. In particular, a rule that approximates the conditional probability in Section 5 needs an independent polynomial cost analysis for forming or bypassing the conditioning. The family here was designed. It yields no new lower bound on the random $A_5$ pivot and no proof of either P = NP or P ≠ NP.
