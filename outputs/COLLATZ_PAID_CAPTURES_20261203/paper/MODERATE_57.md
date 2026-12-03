# Cogentic, secondary reserve from physical valuations 5 and 7

Fix the original seed $N$. After a physical run of $h\ge4$ ones from an odd state $B$, the end state $V$ satisfies $2^h(V+1)=3^h(B+1)$ and therefore $81\mid V+1$. Suppose the next two physical valuations are 5 and 7. Their terminal $Y$ satisfies $4096Y=9V+35$ and their local book is $(2,12,35)$.

Write $V+1=81d$. Then $4096Y=729d+26$. The inverse of $729$ modulo $4096$ is $3433$, so $d\equiv854\bmod4096$. With $d=4096b+854$ this gives
$$V=331776b+69173,\qquad Y=729b+152.$$
The physical terminal $Y$ is odd, so $b$ is odd. The sources
$$w=192b+39=(V-1781)/1728,\qquad z=324b+67=(V-565)/1024$$
are positive and odd. The identities $16z=27w+19$ and $4Y=9z+5$ realize the words $(1,1,2)$ and $(1,1)$, respectively. Their composition has auxiliary book $(5,6,251)$ with endpoint $Y$. The two reserves are exactly $\nu_3(Y+1)=2$ and $\nu_3(2z+1)=3$, since $Y+1=9(81b+17)$ and $2z+1=27(24b+5)$.

The strict price $w<N$ is equivalent to $V<1728N+1781$. In particular, if $h=16$ and $2N\le B\le5N/2$, the original book of the ones gives
$$65536 V=43046721 B+42981185.$$
It follows that $V>1024N+565$, $9V+35>8192N$ and $V<1728N+1781$, so $w<N<z$ and $Y>2N$. If the book from $N$ to $B$ is $(j,S,C)$, the absolute original book is $(j+18,S+28,3^{18}C+2^S389124425)$.

This implication applies to every actual occurrence of the stated word in the interval. Its occurrence for each fixed seed remains to be shown.
