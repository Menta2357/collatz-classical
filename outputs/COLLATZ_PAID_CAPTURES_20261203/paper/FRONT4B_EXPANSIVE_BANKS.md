# Front4b, first exits from the expanding short banks

The physical words $(2,1,1)$ and $(2,2,1,1)$ act on an odd cut $R$ by
$$F_1(R)=(27R+29)/16,\qquad F_2(R)=(81R+143)/64.$$
Their exact input classes are $R\equiv9\bmod32$ and $R\equiv97\bmod128$. For $R=9+32t$ and $97+128t$, respectively, the outputs are $17+54t$ and $125+162t$. In both cases the output moves with twice an odd slope. Therefore one can extend the dyadic congruence to realize any prescribed finite sequence of these two blocks. This statement varies the seed with the prescribed word.

Both maps increase the height by a factor at least $81/64$. At the endpoint of $s$ such blocks, any source $w<N$ that reaches that endpoint in $k$ odd returns must satisfy
$$(3/2)^k N\ge T^k(w)+1>(81/64)^sR.$$
This excludes a fixed upper bound on the auxiliary depth at these particular endpoints across arbitrary finite block lengths. Captures elsewhere in the history are a separate question.

An infinite periodically repeating word of these blocks is impossible for a fixed positive cut. For a nonempty periodic word with map $x\mapsto(cx+C)/2^D$, set $K(x)=(c-2^D)x+C$. Here $c$ is odd, $c>2^D$ and $C>0$. Each repeat gives $2^D K(x_{\rm next})=cK(x)$. Infinitely many repeats would force the positive integer $K(x)$ to be divisible by all powers $2^{Dn}$. This also excludes an eventually periodic infinite sequence. The boundary that remains is an aperiodic continuation or a first exit that stays outside certified landing domains.

## Two physical exits from the historical cut

Use the historical seed $N=2783363208444608881479+3\cdot2^{70}u$ and the reference $u_0=11222303146079099331884490$. Along $u=u_0+2^{52}3^{17}t$ the 79-return history into $R$ has book $(79,121,252287952890735798061324248037336279635)$. Its cut has $R>18N$ throughout. This follows by an actual word at $t=0$ and the odd-endpoint lift. Both following classes keep this original book.

- The class $t\equiv310478\bmod 2^{19}$ executes $(2,1,1)^3,7$. At the shared endpoint, $w=(4Y-5)/9<N$ makes two ones to $Y>2N+1$. The original adds the local book $(10,19,127375)$; the auxiliary book is $(2,2,5)$. The absolute original book is $(89,140,15235972162171265458345380370963087756903115)$.
- The class $t\equiv32242\bmod 2^{15}$ executes $(2,2,1,1)^2,3$. Its first exit lowers the preceding cut $P$, yet its endpoint $Y=(3P+1)/8$ remains above $8N$. The absolute original book is $(88,136,5142042067445424127819835797926184243522457)$. Every completed expanding block has output congruent to 17 modulo 27, so $Y\equiv2\bmod9$. Its only nonempty pure-ones predecessor has depth one and is $(P-1)/4>N$. This excludes that source and the simple claim that a contracting first exit automatically enters A2 or B8 by height. It leaves open other sources and later landings.

The positive class illustrates compensation after several consecutive expanding blocks. The two classes establish different possibilities for a first exit and do not exhaust them.
