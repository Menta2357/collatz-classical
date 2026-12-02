# B, a limit on reusing finitely many prime factors

Fix the original seed and physically consecutive cuts $Z_i=2^{L_i+1}q_i-1$ of the macro $(1^{L_i},2^{k_i})$, with $L_i,k_i\ge1$. The cut after the ones is $2\cdot3^{L_i}q_i-1$. During the following twos, the centered quantity $x-1$ is multiplied by $3/4$ at every return. Hence the exact transition is
$$
2^{L_{i+1}+2k_i}q_{i+1}=3^{L_i+k_i}q_i+4^{k_i}-3^{k_i}.
$$
Composing the physical transitions on an interval gives $2^{A_{ij}}q_j=3^{H_{ij}}q_i+E_{ij}$ with $E_{ij}>0$. In particular, $\gcd(q_i,q_j)\mid E_{ij}$, including when a common prime is absent from some intermediate cofactors.

Consider $s+1$ consecutive cuts, all supported on the same set of at most $s$ primes, with $s\ge1$. Put $M=\max_{i<j}E_{ij}$. If every $q_i>M^s$, each must contain a prime power exceeding $M$. Two cuts must then share such a prime, forcing $\gcd(q_i,q_j)>M$, a contradiction. Thus some $q_i\le M^s$. At this cut, $Z_i\le2^{L_i+1}M^s-1$. With the same original $N$, the strict guard $N+1>2^{1+\max L_i}M^s$ forces descent if the assumed support holds.

If every $L_i\le\ell$ and $k_i\le K$, put $B=\max(2^{\ell+2K},3^{\ell+K})$. In a window of $s$ transitions, each additive summand contains at most $s-1$ other factors bounded by $B$. Therefore $M\le s(4^K-3^K)B^{s-1}$. On an infinite sequence with pairwise distinct terminal cuts the resulting bound on $Z_i$ contradicts infinitely many disjoint windows with bounded terminals. Such a sequence of uniformly bounded macros must therefore use infinitely many distinct primes in its cofactors.

This is a scoped paper obstruction. It admits unbounded macro lengths, newly occurring primes, and repeated terminal cuts as separate cases. It supplies neither a capture from a regenerated prime nor a global descent.
