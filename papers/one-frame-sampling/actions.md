# Can a record guide the next action?

**Kernel R · 20 December 2026** · Companion to [Drawing one frame of a long memory](paper.pdf) · [Checks](check_actions.py) · [Output](action-checks.txt)

The paper gives a necessary cost for a message that a reader could recover from a frame. Here the question is what the system itself can still do with its past. A single reusable bit is already of interest. Its storage rate per site can go to zero.

The follow-up [Can a fading trace call itself back?](return.pdf) removes the external request to act. It separates a spontaneous signal, the timing of the next action and the choice of action. The [guide](return.md) gives the intervention tests and reproduction commands.

[Keeping the next change possible](change.pdf) asks which differences in the past a controller must retain to keep several ways of acting open indefinitely. The [example on page 7](change.pdf#page=7) needs one bit even though no fixed window of recent observations and actions suffices.

## A test under common commands

Let $X_0$ and all commands $U_t$ be independent fair bits. Two machines act by displaying the current bit. Their rules are

$$
X_{t+1}=X_t\oplus U_t \qquad\text{and}\qquad X_{t+1}=U_t .
$$

Watching actions alone gives exactly the same law, even on arbitrarily long paths. For either rule each prescribed path determines one starting bit and one command word. At all $T\ge1$ both have $I(X_0;X_T)=0$.

Now fix the commands and change the starting bit. The first pair stays opposite at every date. The second agrees from the first update on. Conditional on the commands, the first rule carries one bit about the start. With the commands hidden, the first machine can still **use** the running parity without being able to recover the start from the final bit. The test fixes interventions. It makes no claim that an experimenter can synchronize private noise in two physical runs. Compare [paired replay](../continuity-of-experience/continuity.pdf#page=18).

For a proposed recovered scale or threshold, change an old event, keep future inputs the same and measure the distribution of an actual action. Then replace both putative traces by a common value and test again. If feasible, exchange the two traces and ask whether the actions follow them. Control external cues and effects of the intervention itself. Check that the summary can still be changed after long waits while the next cycle keeps a fixed resource margin. Convergence to one common attractor alone would pass a simple test of repeatability.

## The deterministic summary

For a deterministic response $A$ to a finite history of commands, put $h\sim h'$ if $A(hw)=A(h'w)$ for every common continuation $w$, including the empty one. The equivalence is preserved on the right, so the equivalence classes implement the desired state machine. Conversely histories producing the same complete state agree on every continuation. Thus $N$ classes require and suffice for $N$ states, or $\lceil\log_2N\rceil$ bits when finite. This is the output-valued version of [Myhill and Nerode](https://www.cs.columbia.edu/~tal/3261/fall24/Handouts/3_Myhill_Nerode.pdf).

A distinction can survive arbitrarily long chosen continuations in a finite machine exactly when the pair of classes can reach a cycle off the diagonal in the product graph driven by common commands. To keep every distinction under every continuation, each command must be injective on the reachable classes, hence a permutation when finite. To be able to revise a class one must also check reachability. This counting argument concerns deterministic machines. Finite hidden states can support infinitely many conditional probability vectors.

## Simultaneous reliability on a fixed machine

Let $P_u$ be time-homogeneous Markov kernels for finitely many commands. The complete state includes the resources available next cycle. An intended finite summary follows $m\mapsto f_u(m)$ and is used only for scoring. Assume any summary can be taken to any other by commands. Let the disjoint sets $D_m$ comprise the states that actually give response $m$ and retain the required operating margin. Suppose the sets are compact in a Polish state space and each kernel is weakly continuous. Finite spaces suffice.

**Claim.** Allow a preparation for each starting summary, chosen before the commands. There exist preparations and a common $\rho>0$ with probability at least $\rho$ of correct responses and resource margins at **every** date through $T$, for every word and horizon, exactly when there are nonempty measurable sets

$$
S_m\subseteq D_m,\qquad P_u(x,S_{f_u(m)})=1
\quad(x\in S_m,\ \text{every }u).
$$

Starting in the sets gives probability one by induction. For necessity, draw iid commands with full support. On pairs $(x,m)$ take the compact safe set $D=\bigcup_m D_m\times\{m\}$. Write $v_r$ for the probability of staying in $D$ from time zero through $r$. These functions are upper semicontinuous by induction, starting with the indicator of $D$ and using weak continuity. The compact sets $\{v_r=1\}$ decrease. If their intersection is empty, some finite stage is empty. For a nonempty safe set take such an $r\ge1$. Compactness gives $q=\max_D v_r<1$. Success through $T$ has probability at most $q^{\lfloor T/r\rfloor}$, contradicting the lower bound averaged over commands. An empty safe set is immediate.

Otherwise the intersection is absorbing under every command by full support and the Markov property. Its sections give the required sets, all nonempty by reachability. This is an application of the absorbing-set argument of [Tkachev and Abate, Lemma 1 and Theorem 1](https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf#page=9). It does not show that a prescribed initial law lands in those sets. For adversarial errors the robust condition requires *all* allowed successors to stay in the designated next set.

## Reading on just one date

Suppose now that the physical state space is finite and the commands permute the summaries transitively. Suppose a fixed reader of the physical state alone gets the current summary right with probability at least $1/2+\epsilon$ at each prescribed date for every command word, from a preparation fixed in advance. Then **some reachable closed part of the machine admits an exact state labelling** that follows the permutations. The available reader need not implement this labelling.

Again use iid full-support commands. In any recurrent class $C$ of the lifted chain let $F(x)=\{m:(x,m)\in C\}$ on its physical projection. For any transition $x\to y$ under $u$ of positive probability one has $f_u(F(x))\subseteq F(y)$. Permutations preserve cardinality and the class is strongly connected. Every fibre therefore has the same size $k$, and every inclusion is equality.

Put the stationary distribution of the projected chain on physical states and distribute its mass at each $x$ uniformly on $F(x)$. The physical transition is independent of the scoring label given $x,u$. Each possible transition carries the uniform fibre distribution to the next one. This constructs the unique stationary law on $C$. Even the best state reader succeeds there with probability $1/k$. Cesàro averages converge to a mixture of stationary laws on reachable classes. Average success strictly above $1/2$ forces a class with $k=1$. The physical projection is closed under every command and the unique label in the fibre does the job.

For example, keep a perfect internal bit but invert the reported action with independent probability $0.1$ at every read. Success at any chosen date is $0.9$. Success throughout $T$ reads is $0.9^T$. The quantifiers matter even for two actions. Compare the [surprise visit experiment](../memory-without-a-clock/memory.pdf).

Under the paper's full independent final noise on a fixed $n$-bit state, a simple obstruction applies. Represent each flip by replacement with a fresh fair bit with probability $2p$, and copying otherwise. With probability $(2p)^n$ the entire frame is replaced. For a fair bit written once with no future access, even the best state reader at $T$ succeeds with probability at most

$$
\tfrac12+\tfrac12[1-(2p)^n]^T .
$$

This does not preclude a lifetime growing with $n$.

## Where an old message can contribute

Here is a separate consequence of the partition argument in [The cost of hidden memory on graphs](../local-arrow-of-time/bridge.tex#L1444-L1490) and the ordered weights in [the proposal in PR 146](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ab34433dc71516ce106b2dba437c932bcc55da3b/papers/cycle-observations/paper.tex#L2373-L2445). This paragraph does not enter the main paper.

Assume bounded degree and fixed radius $R$ with independent local seeds. Use the vanishing mean two-frame distances $t_S$ of [Observation 9](paper.pdf#page=15) at each fixed radius. At any predetermined $t=t_n\ge1$ put $X=X_{t-1}$, $Y=X_t$, and fix any order independently of the data. For an arbitrary initial message put

$$
w_v=I(M;Y_v\mid Y_{\prec v})\le I(X;Y_v\mid Y_{\prec v})\le C(p)=1-h_2(p).
$$

This follows by the Markov property and fresh final noise. The weights sum to $I(M;Y)$. A nonzero weight can require many earlier outputs to be useful.

For fixed $a>0,K$ peel connected parts $F$ of size at most $K$ with fewer than $a|F|$ outgoing edges in the remaining graph until none qualify. A vertex is interior if its radius-$R$ ball stays in its part. Write $J_F$ for each removed interior, $J$ for their union, $L$ for the remaining interior and $D$ for all other vertices. At most $an$ cut edges imply $|D|\le2an V_R$ for a uniform bound $V_R$ on ball size. Then

$$
\sum_{v\notin L}w_v\le I(X;Y_J)+|D|C(p)
  \le\sum_F I(X;Y_{J_F})+|D|C(p).
$$

For the first bound use the weights for $X$ above. The positive entropies outside $L$ sum to at most $H(Y_J)+|D|$. In the subtracted terms condition also on all of $Y_L$. Interiors use disjoint seeds given $X$, and the boundary has fresh independent noise. For the second bound use the same conditional independence across removed interiors.

The conditioning argument of Observation 9 bounds the probability of each interior word under any input by at most $1+p^{-2K}t_F$ times its stationary probability. Hence each mutual information is at most $\log_2(1+p^{-2K}t_F)$ by comparison with that fixed marginal. Each disjoint connected $F$ lies in the $K$-ball of its own chosen vertex. Their total contribution is $o(n)$ for fixed $K$, uniformly in the message law, date and order.

First take large graphs, then $K\to\infty$, then $a\downarrow0$. This gives $\limsup I(M;X_{t_n})/n\le\theta C(p)$ with the [expanding fraction of the family](../local-arrow-of-time/bridge.tex#L222-L254). For a local limit $\mu$ and bounded nonnegative local weight $f$, the marked-limit transfer in PR 146 would further give

$$
\limsup_n n^{-1}\sum_v f(G_n,v)w_v\le C(p)\int_{\mathcal K}f\,d\mu ,
$$

where $\mathcal K$ is the proposed canonical core. This last assertion is conditional on that geometric input. It uses only an upper bound. Attainment of a one-step optimum gives no persistence guarantee.

## Scope of the checks

[The script](check_actions.py) compares the passive laws and common commands through nine steps. It then tries all $7^6$ nonempty successor-support specifications on three physical states with hold and flip commands. Direct enumeration of disjoint exact sectors agrees with the recurrent-class test in all cases. The count concerns existence of an exact labelling with a freely chosen preparation. It does not assume a specified reader can implement it.
