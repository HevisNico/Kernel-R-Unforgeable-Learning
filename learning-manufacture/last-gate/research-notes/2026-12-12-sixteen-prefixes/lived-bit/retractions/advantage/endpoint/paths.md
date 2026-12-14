# Making every answer usable

**Author** — Nicolas Breuillaud

This is the compiler lemma used by the [inverse-linear bound](README.md).
Fix $t$ tables, their sizes at most $P=2^w$, and $\ell$ links. The
compiler sees a mask $s$ and the table data. It never needs a compatible
tuple to build the ordered supports or the answer decoder.

## 1. A common direction

Use Boolean signals, the forced unit $U$, and equalities between sums
of one or two terms. Each sum must be at most one. These are precisely
the [physical writer pairs](../README.md) with positive copies. We
write $\bar z$ for a separate signal with $z+\bar z=U$.

Give every path the same starting bit $R$ and ending bit $\bar R$.
Its slots have prescribed directions $d\in\{0,1\}$. A slot has a
common status $H$ and a guard $G$. Set $T=R$ if $d=1$ and
$T=\bar R$ if $d=0$. Require

$$
\bar T+G=H.
$$

Every ordering of those slots uses its own path of complemented bits
$z_0=R,z_1,\ldots,z_m=\bar R$. For a slot at position $a$ impose

| Direction | Equation | Only allowed change |
|---|---|---|
| $d=1$ | $z_a+\bar z_{a-1}=H$ | $1\to0$ |
| $d=0$ | $\bar z_a+z_{a-1}=H$ | $0\to1$ |

In both cases $H=1$ means no change. At $H=0$ the guard forces
$T=1$, hence $d=R$. Thus in any given repair every change goes in
the same direction. Opposite endpoints force **exactly one** change.
All orderings using the same statuses select exactly the same slot.
Conversely any one slot of direction $R$ is possible before imposing
comparisons. It determines all statuses, guards and path bits. In
particular $G=T$ except at the selected slot.

## 2. What the slots mean

For each ordinary table $i$ there are two slots $(a,0),(a,1)$ for
each current row number $a$, with the second coordinate as direction.
Use an additional table whose slots are

$$
(a,v),\qquad 0\le a<\text{size of table 0},\quad v\in\{0,1\}^t.
$$

Its direction is the parity of $v$. It uses the row number of table
zero so that a mark here also identifies an ordinary row. There are no
choices of an independent dummy index.

A comparison of two keys uses one ordering in each participating table.
Sort by the key, then by row number, then by the remaining slot data.
For each distinct key value in the union except the largest, equate
the two path bits after **all** slots up to that key. Use the start
bit if the prefix is empty. The bit after a prefix equals $R$ XOR the
indicator that the selected slot belongs to that prefix. Thus these
equalities are equivalent to equal selected keys, including with ties
and missing values.

Use the following comparisons.

* For each ordinary link use its original row keys, ignoring direction.
* Compare the additional table's row number with the row number of
  table zero.
* For every $i$ compare the bit $\langle s_i,a\rangle\bmod2$ of ordinary
  row $a$ in table $i$ with bit $v_i$ of the additional table.

All tables participate in at least one path. For any compatible tuple
$x$, these comparisons force the additional row $x_0$, every bit
$v_i=b_i$, and hence $R=\bigoplus_i b_i$. The ordinary winning slots
are now $(x_i,R)$. Conversely those choices work and uniquely determine
every signal. There are no extra repairs from the common orientation.

## 3. Decoding the blocked indices

A tag is a public name in a universe fixed before sampling the mask.
It can include the value of a one-bit key at a specified cut. A mark,
if present, is a single ordinary table and row number. Use table zero
for marks from the additional table.

For each fixed compatible tuple and tag we give a lower bound on
the writer bit outside of hits. It has the form $R\oplus h(b_i)$
where $h$ is constant or a Boolean function of one specified bit.
The function may depend on the unknown tuple. The decoder only needs
to know the tag and which bit could occur.

| Signal | Baseline writer bit | Mark |
|---|---|---|
| $U$ | $R$ | none |
| $R,\bar R$ | the signal itself | none |
| Status $H$ | $R$ | slot's row |
| Guard $G$ | $T$ | slot's row |
| Interior $z_a,\bar z_a$ | prefix rule below, complemented if needed | row of the slot just before the cut |

For $U$ and $H$ the bound can be strict. On a miss, the status is
one and the guard equals $T$. Two constant-function tags, predicting
$R$ and $\bar R$, suffice for all but the last line.

For an interior cut record the path number, the preceding slot's
row number $u$, and whether the signal is complemented. If the sort
key is a projection bit also record its value $c$ on that slot and
its bit index $i$. The bit index is fixed by the path.

* On an ordinary link or row-number comparison, the order of whole
  rows is independent of the mask. On a miss the chosen row differs
  from $u$. Membership in the prefix is fixed by the two rows,
  regardless of slot order within either row.
* On a bit comparison, the selected key is $b_i$ on either side.
  On a miss, membership is exactly
  $(b_i,x_j)<_{\rm lex}(c,u)$, using $j=i$ on the ordinary side
  and $j=0$ on the additional side. For the fixed tuple and tag this
  depends only on $b_i$. Ties on both entries are excluded by the mark.

In particular, on the additional side there can be many slots with
the same key and row. Their internal ordering may depend on all bits
of $v$. The mark removes precisely the case in which that matters.
This is also why a table of just the $2^t$ vectors without a row index
would not give the needed lemma.

There are $2(\ell+t+1)$ paths. At most $4P$ distinct interior tags
per path suffice across **all** masks. A tag irrelevant at a mask
has probability zero there. This proves the claimed bound on $N$.

## 4. Physical accounting

Use the [shared wiring routine](../../reads/wiring.py). A writer pair
carries each equality. A blocked occurrence joins an equation port
to a private pair whose other port carries a second blocked lesson.
A path of further writer pairs equates successive second lessons of
the same signal. The singleton port forces the occurrence of $U$.
The reference plays all old pairs, all blocked lessons and the last
singleton in that order. Each blocked lesson is a positive copy and
inherits its signal's tag and mark. There are no blocked targets for
the intermediate writer displacements. In particular all conflicts
are disjoint pairs of occurrence lessons of size two. Uniqueness
therefore holds down to the physical writer set.

Add $P$ copies of the equality $U=U$ on fresh pairs to bound $L$ from
below. Write $q=\ell+t+1$. The number of equalities is at most

$$
E\le P\left(2+2t+2^t+4q2^t+2q\right).
$$

This counts the unit complement equation and padding, the guards,
two equations per slot per path, and at most $2P$ thresholds per
comparison. There are at most $4E+1$ occurrences including the unit
pin. Each adds two blocked lessons, one private pair and at most one
linking pair. Hence $P\le L\le17E+5$. When $\ell$ is bounded as a
function of $t$, this supplies an explicit $C_t$ for the proof.
The usual binary encoding may take $O(L\log L)$ bits. The advantage
parameter throughout is the number of lessons.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
