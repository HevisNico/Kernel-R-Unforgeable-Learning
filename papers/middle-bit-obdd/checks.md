# Why the hypotheses matter

[Paper](main.pdf) · [Test code](audit_checks.py) · [Expected output](checks.txt)

These examples test what happens if one weakens individual hypotheses in the paper. The counterexamples concern the strengthened statements.

## Lemma 2 needs the extra bit

For $n=2m+1$ and $m\ge 1$, leave $x_m,\ldots,x_{2m}$ and $y_0,\ldots,y_{m-1}$ unread at the halfway cut. The hidden counts are $1,m$. Read $x_m$ next. At least $m+1$ positions of $y$ are now hidden and will stay hidden, while $t\le m$. Requiring the smaller hidden count to be at most $j$ would eliminate the first cut, and every later cut already fails the upper bound $t$ on the larger count. The lemma allows $j+1$.

The order search starts with every possible unread set of size $n$. A state already satisfying the cut conditions cannot lead to a counterexample. Otherwise the search tries every possible next bit. Two paths reaching the same unread set have identical remaining options. The script tests both the original condition and the stricter variant.

## Lemma 4 allows the shift to depend on the multiplier

The shift $q(Y)$ in Lemma 4 is fixed once $Y$ is given. Dependence on $A$ as well would allow the shift to cancel $YA$ and then place the target in a gap.

Take $n=24$, $k=9$ and $e=0$. Let $D$ be the set of one positions of the mask $15211\cdot 2^9$ and $B$ its complement among the 24 positions. The two sets have sizes 10 and 14. The square of the stated probability bound is

$$
2^{9-10}(1+2^{9-14})=33/64.
$$

Dividing all multiples of $2^9$ by $2^9$ leaves a circle of 32,768 points and a target of length 128. For each odd multiplier on this circle, sort the images of the 1,024 submasks of 15211 and include the gap back to zero. A gap greater than 128 leaves 128 consecutive empty points. Exactly 12,226 of the 16,384 odd multipliers have such a gap, as enumerated by the function `forbidden_shift`.

For each of these multipliers choose the translation that puts the target in that gap. Multiply the translation by $2^9$ and add $-YA$. The resulting miss probability is at least $6113/8192>\sqrt{33/64}$. This shift is excluded in Lemma 4.

## Lemma 6 needs the common label

The next example gives two good inputs with the same unread bits and the same residual function. Their labels differ and their products can be almost half a circle apart.

Set $b=560$, $t=6b$, $n=2t$, $H=2^t$ and $N=H^2$. Read all of $y$ and the low $t$ bits of $x$. Both hidden counts equal $j=t$. The only section varies the high half of $x$, written $z\in[0,H)$. Each of its six free blocks has length $b$. Define

$$
(k_1,\ldots,k_6)=(8,12,16,120,4,20),\qquad h=1+\sum_{j=1}^6 2^{jb-k_j},\qquad Y=(1-N/4)h^{-1}\pmod N.
$$

Compare $(1+Hz,Y)$ and $(1+2h+Hz,-Y\bmod N)$. Both factors are odd and $1+2h<H$. The two products satisfy

$$
P'\equiv N/2-2-P\pmod N,\qquad P\equiv 1\pmod 4.
$$

The reflection preserves the output on these residues for every $z$. The first start has increments $HY$ and $-HY$, which lie in opposite halves modulo $N$ since neither is zero nor $N/2$.

### Coarse intervals

Each product runs through a grid $\rho+Hs$ with $0\le s<H$ and fixed $0\le\rho<H$. For a constant $c$ depending on the input we have $z=c\pm hs\bmod H$. The unrestricted discrepancy is at most $1/H$. Fixing a start bit to zero adds at most the absolute sum of its signs $(-1)^{z_i}$ over a cyclic interval of $s$, divided by $H$. Here $z_i$ denotes bit $i$ of $z$. For $i=0,b,\ldots,4b$ the signs balance on every period $2^{i+1}$, giving discrepancy at most $(1+2^{4b+1})/H$.

For $i=5b$ put $J=2^{5b}$. Then $h\equiv J/16+r\bmod 2J$ with $0\le r<2^{4b-119}$. Translating $s$ by 16 changes $z$ by $\pm(J+16r)$ modulo $2J$. The sign flips except on two boundary strips of length $16r$ per period, a fraction $16r/J$ of the full grid. Shifting the interval by 16 changes its sign sum by at most 32. Adding the two sums and bounding the exceptions gives discrepancy at most $17/H+16r/J$. Both estimates are below $\varepsilon=2^{-670}$.

### Short intervals

In any run $s=s_0+u$ with $0\le u<2^{120}$ one can prescribe all twelve bits of $T$. The top two bits of block $j$ choose a quarter of the unit circle for $z/2^{jb}$ modulo one. That fraction equals a fixed offset plus $\pm u/2^{k_j}$ up to an error below $2^{-439}$. Higher terms of $h$ vanish modulo one and the lower terms sum to less than $2^{(j-1)b+1}$ before multiplication by $u$.

Choose bits $k_j-4,\ldots,k_j-1$ of $u$ to approach the quarter's centre within $1/32$, ignoring lower bits. The six groups are disjoint. Lower bits perturb the result by less than $1/16$, so the total error stays below $1/8$. Each target contains $2^{129}$ consecutive grid points. The function `reflection` constructs all $2\cdot2\cdot2^{12}=16{,}384$ witnesses for the two inputs, two targets and every prescribed pattern.

At a witness with $P\in[0,2w)$ the circular distance between the products exceeds $4w$. Their common residual therefore does not suffice for the conclusion of Lemma 6 without the label.
