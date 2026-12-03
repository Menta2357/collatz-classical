# Cogentic, the secondary source under a double ternary reserve

Fix the original seed $N$. Let a physical history from $N$ reach $A$. Suppose $A$ performs $(1^h,a)$ to reach the odd state $X$, where $a=5+3^m$, $m\ge3$, and $h\ge m+1$. The physical valuations give $A+1=2^{h+1}q$ with $q$ odd, and
$$2^{a-1} X=3^{h+1}q-1.$$
The local book is $(h+1,h+a,3^{h+1}-2^{h+1})$ and composes with the original history without resetting $N$.

Multiplying and subtracting gives
$$
2^{a-2}(2X+1)=3^{h+1}q+2^{a-2}-1,\qquad
2^{a-5}(16X-1)=3^{h+1}q-(1+2^{3^m}).
$$
The lifting-the-exponent identities give $\nu_3(2^{a-2}-1)=2$ and $\nu_3(1+2^{3^m})=m+1$. Because $h+1\ge m+2$, the two displayed expressions have exactly those respective valuations.

The primary source $z=(8X-5)/9$ is positive and odd, and the affine word $(1,2)$ with book $(2,3,5)$ is physical from $z$ to $X$. Since $2z+1=(16X-1)/9$, its reserve has valuation $m-1$. Write $v=(2z+1)/3^{m-1}$, which is positive and odd. The secondary source
$$w=2^{m-1}v-1=\frac{2^{m-1}(16X-1)}{3^{m+1}}-1$$
makes $m-2$ valuation-one returns to $U=2\cdot3^{m-2}v-1$. The equation $3U+1=4z$ certifies its next valuation 2. Completing $(1,2)$ from $z$ reaches $X$. Thus the whole auxiliary word is $(1^{m-2},2,1,2)$ and its book is $(m+1,m+3,3^{m+1}+2^{m-1})$. At every edge the odd endpoint fixes the exact valuation.

The secondary source satisfies $w<z$, since $(w+1)/(z+1)<2(2/3)^{m-1}\le8/9$. It pays against the original seed exactly when
$$2^{m-1}(16X-1)<3^{m+1}(N+1).$$
This specializes the paper construction and provides its exact payment test. It leaves open both the activation of the required physical word for a fixed seed and the payment inequality when the word occurs.

## Physical families with a genuinely new paid source

For each $m\ge4$, set $A=N$ and define $L_h=3(3/2)^h/2^a$. Take the least $h$ with $L_h\ge9/8$. As $L_m<1$, this choice has $h\ge m+1$. It also satisfies
$$9/8\le L_h<27/16<3^{m+1}/2^{m+3}.$$
There is a unique odd class of $q\bmod 2^a$ satisfying $3^{h+1}q\equiv1+2^{a-1}\bmod 2^a$. The corresponding $N=2^{h+1}q-1$ realize all valuations exactly, including the final one. On this progression $X=L_h(N+1)-2^{1-a}$. The lower bound on $L_h$ gives $z>N$. The upper bound gives $2^{m-1}(16X-1)<3^{m+1}(N+1)$, hence $w<N$.

For fixed $m$, the same physical congruence is solvable for arbitrarily large $h$, where $L_h$ is unbounded. It then also yields families failing the secondary price. The existence and failure results both vary the seed.
