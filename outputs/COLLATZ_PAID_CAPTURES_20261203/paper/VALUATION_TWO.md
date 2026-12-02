# Front4b, the valuation-2 continuation of (1,1,2)

This paper argument treats a different exit from the Lean valuation-5 certificate. Fix the original odd seed $N\ge32$. Suppose the actual history reaches $V$ with book $(j,S,B)$, and $V$ then performs the exact word $(1,1,2,2)$ to reach $R$.

The local book is $(4,6,73)$. Thus $64R=81V+73$, $R\equiv10\bmod81$, and the absolute book from $N$ is $(j+4,S+6,81B+2^S73)$. The condition $R<2N+1$ is equivalent to $81V+9<128N$. When the historical pivot $X>5N/2$ is available, this condition gives the certified A2 consumer a landing below $X$ and its book from $N$.

## At high R, a paid source needs at least five returns

Suppose $R\ge2N+1$. If a physical word $(a_1,\ldots,a_k)$ from $w$ to $R$ uses $D$ divisions, its book satisfies
$$2^D R=3^k w+C,\qquad C=\sum_{i=0}^{k-1}3^{k-1-i}2^{a_1+\cdots+a_i}.$$
Each valuation is at least one.

| Source returns | Low division counts | Remaining division counts |
|---|---|---|
| 1 | The valuation must be even since $R\equiv1\bmod3$. | For valuation at least 2, $w\ge(4R-1)/3>N$. |
| 2 | For $D=2,3$, the residues of $C$ modulo 9 are $5$ and $\{5,7\}$, respectively. Neither permits $2^D R=C\bmod9$. | For $D\ge4$, $C\le3+2^{D-1}$, so $9w\ge32N+5$. |
| 3 | For $D=3$, $C=19$ and $2^DR\equiv26\bmod27$. | For $D\ge4$, $C\le9+(5/4)2^D$, so $27w\ge32N-13>27N$. |
| 4 | For $D=4$, $C=65$ and $2^DR\equiv79\bmod81$. For $D=5$, $C\in\{65,73,85,103\}$ and $2^DR\equiv77\bmod81$. | For $D\ge6$, $C\le27+(19/8)2^D$, so $81w\ge128N-115>81N$. |

The weaker candidate obtained by replacing the last 2 by a 1 at the same endpoint would require $32R=81w+73$, which is excluded by $32R\equiv77\bmod81$. These arguments exclude sources at the specified terminal up to depth four.

## The next terminal

If the next physical valuation from $R$ is odd $e$, write $T=(3R+1)/2^e$. The one-return source $w=(2T-1)/3$ is positive and odd, and $w<N$ exactly when $3R+1<2^{e-1}(3N+1)$. The local book from $V$ to $T$ is $(5,6+e,283)$. Its absolute continuation from $N$ has book $(j+5,S+6+e,243B+2^S283)$. This price condition remains to be forced for a fixed seed, or replaced by another source or a valid lower-rank reentry.

There is also a two-return source at $T$ in a different valuation class. Let $Q$ be the state just before the second 2, so the suffix from $Q$ to $T$ is $(2,e)$ and has book $(2,2+e,7)$. Since $R\equiv1\bmod9$,
$$9\mid T+1\quad\Longleftrightarrow\quad 2^e\equiv5\bmod9
\quad\Longleftrightarrow\quad e\equiv5\bmod6.$$
In that case the Lean Cogentic consumer applies to the actual suffix and gives $w=\lfloor Q/2^e\rfloor$ with two valuation-one returns to $T$. The exact price is $Q<2^eN$. The new phase test and the price are conditional on the real continuation and do not close this branch by themselves.

## The remaining low exits

At the high cut $R\ge2N+1$, the next valuation $e=1$ gives $T_e\equiv2\bmod9$ and exact ternary reserve $\nu_3(T_e+1)=1$. For $e=2$, $T_e\equiv1\bmod9$ and the reserve is zero. In either case the minimal one-return source is the already visited $R$, above $N$. When $e=2$, the new state is below $R$ and enters the A2 window precisely when $3R<8N+3$. This window does not follow from the high-cut hypothesis. These computations locate the low exits that still need a later capture or an admissible decreasing rank.

## After a maximal bank of twos

At an admitted high cut $R\equiv10\bmod81$, suppose the initial bank of twos ends with a valuation 1. Its exact word is $(2^m,1)$ for $m\ge1$, with $R=1+2\cdot4^m q$, $q$ odd, and $\nu_3(q)=2$. The states after the twos and the first one are $X=1+2\cdot3^m q$ and $Y=2+3^{m+1}q$. If $Y$ is still at least $2N+1$, then $X>N$. A second 1 repairs the two-ones phase at the next state, but its source is the already visited $X$, above $N$.

Let $b$ be the physical valuation after that first 1 and let $U$ be the resulting endpoint. For $b\ge2$ we have $U\le(27R+29)/32$. For $b=1$ and $m\ge3$ we have $U\le(243R+653)/256$. Both bounds imply the latter contraction. Repeated readmission satisfying either condition would enter the A2 window since the affine bound has fixed point $653/13<2N+1$ for $N\ge32$. The book from $V$ is $(m+6,2m+b+7,896\cdot4^m+9\cdot3^{m+2})$ and composes with the original history. When $b=1$ and $m=1,2$ the contraction may fail, and repeated readmission is an additional obligation.
