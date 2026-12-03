# Cogentic, first readmissions with eight identical reserves

Fix $N=28615991547+103079215104t$, $t\ge0$. The exact physical word is $(1,2)^2\,1^5\,2^4\,1^3\,2^4$. Its twenty returns give the following consecutive events for the window $[N,4N)$.

| Event | Return | State | Divisions | Additive |
|---|---:|---|---:|---:|
| First exit above the window | 7 | $122232760775+440301256704t$ | 9 | 3511 |
| First readmission | 13 | $87019221295+313456656384t$ | 19 | 3125279 |
| Second exit above the window | 14 | $130528831943+470184984576t$ | 20 | 9900125 |
| Second readmission | 20 | $92925311023+334731302496t$ | 30 | 8375867605 |

Every state from return 0 to 6 is in the window. Returns 7 through 12 are above it. Returns 14 through 19 are above it. The exact height checks reduce to finitely many inequalities between affine intercepts and slopes. The physical word at $t=0$ lifts uniformly since the seed increment is a multiple of $2^{35}$ and the complete word uses 30 divisions.

Write $X$ and $Y$ for the readmissions. Both are 15 modulo 32 and 82 modulo 243. Hence the pairs $(\nu_2(x+h),\nu_3(x+h))$ for $h=-1,1,5,7$ are identical:
$$(1,4),\quad (4,0),\quad (2,1),\quad (1,0).$$
In particular $\nu_3(x-1)=4$ survives unchanged while the state strictly grows. The inter-readmission word $1^3 2^4$ has book $(7,11,2939)$ and gives $2048Y=2187X+2939$. In the absolute history the multiplier $g$ decreases and the normalized additive $c$ increases. Thus the original-seed shortfall $c-N(g-1)$ increases while the eight reserves stay fixed.

Consequently any proposed range which depends only on the current state and these eight reserves and is nondecreasing in height for a fixed profile fails to decrease strictly at every first readmission. A scheme which invokes this range only after excluding every alternative paid source requires a further hypothesis. All original valuations in the displayed prefix are 1 or 2 and $N$ is divisible by 3. Those facts rule out a source below $N$ of at most four returns: the first divergent inverse valuation is at least two above the physical one, making the new predecessor at least $4N+1$. Three inverse returns still leave the predecessor above $N$ by the bound on $T(x)+1$. A deeper source is outside this exclusion.
