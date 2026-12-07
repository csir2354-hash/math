#set document(title:"The first discrepancy in weighted Motzkin blocks")
#set page(paper:"a4",margin:(x:24mm,y:23mm),numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:.7em)
#align(center)[#text(size:20pt,weight:"bold")[The first discrepancy in weighted Motzkin blocks] #v(5pt)
Research note · 7 December 2026]

*Abstract.* We classify the first index at which translation by a prime power changes a weighted Motzkin number modulo a prime power, after multiplication of the untranslated sequence by a central trinomial coefficient. For integral horizontal and down-step weights there are two possible finite endpoints. A nonunit down-step weight gives equality for every index. The binary case has its own parity rule.

== 1. Statement
For integers $a,b$, assign weights $1,a,b$ to an up-step, horizontal step, and down-step. Let $M_n$ be the sum of products of step weights over nonnegative walks of length $n$ returning to zero; $T_n$ is the corresponding unrestricted sum. Positive integer weights count choices of colors. Put $P=z^(-1)+a+b z$. With CT denoting the constant term,
$ T_n="CT" P^n, quad M_n="CT" (1-b z^2)P^n. $
Indeed, with $h$ pairs of vertical steps the difference of the two central-adjacent binomial counts is $binom(2h,h)-binom(2h,h-1)$, the Catalan count of nonnegative returns, multiplied by $binom(n,2h)a^(n-2h)b^h$. This convention includes zero and negative weights.

Fix a prime $p$ and $k>=s>=1$. Write $w=p^(s-1)$ and $D=p^(k-s+1)$. The discrepancy is $E_n=M_(n+p^k)-T_w M_n$. All congruences below refer to modulus $p^s$ unless indicated otherwise.

*Theorem.* If $p$ divides $b$, every $E_n$ vanishes modulo $p^s$. Otherwise the first nonzero discrepancy occurs at $D-2$, except in the following cases, where it occurs at $2D-2$.

- For odd $p$, the exception requires all three conditions: $s$ is even, $p equiv 3 mod 4$, and $a^2 equiv 2b mod p$.
- For $p=2$ and $s>=2$, the exception occurs if $a$ is even or $s$ is odd.

The valuation of the first discrepancy is $s-1$ for odd $p$ and at every ordinary endpoint. At a delayed binary endpoint it is $s-2$ for odd $a$, zero for even $a$ with $s=2$, and $s-1$ for even $a$ with $s>=3$. A valuation $v$ means divisibility by $p^v$ and failure of divisibility by $p^(v+1)$.

*Example.* Take $p=3$, $k=s=2$, $a=b=2$. Here $w=D=3$, $T_3=32$, and the first discrepancy is at $4$.
#align(center)[#table(columns:6,inset:5pt,stroke:none,table.hline(),[$n$],[0],[1],[2],[3],[4],table.hline(),
[$T_3 M_n mod 9$],[5],[1],[3],[1],[0],[$M_(9+n) mod 9$],[5],[1],[3],[1],[6],table.hline())]

#pagebreak()
== 2. Reduction to two coefficients
Frobenius gives $P(z)^D equiv P(z^D) mod p$. Taking $p$-th powers improves a polynomial congruence modulo $p^h$ to one modulo $p^(h+1)$ for $h>=1$, by the binomial theorem. Hence
$ P(z)^(p^k) equiv P(z^D)^w mod p^s. $
Write $C_j=[z^(-j)]P^w$ for $j>=1$. By symmetry of the multinomial expansion, $[z^j]P^w=b^j C_j$. After the constant coefficient $T_w$ is removed, $E_n$ is the constant term of $(1-b z^2)P^n$ times the sum of the terms at nonzero multiples of $D$ in $P(z^D)^w$.

The support of the former factor lies in $[-n,n+2]$, with coefficient $-b^(n+1)$ at $n+2$. For a unit $b$ the first possible contribution is therefore at $n=D-2$, where $E_n equiv -b^(n+1) C_1$. If $C_1$ vanishes modulo $p^s$, both terms at distance $D$ disappear. The next possible contribution is at $n=2D-2$, with the same formula using $C_2$. This reasoning also covers $D=2$.

*Nonunit case.* If $b=0$, $M_n=T_n=a^n$ and the asserted congruence follows from the same lifted Frobenius congruence on constants. For $p mid b$ one may replace $P(z^D)^w$ by $(z^(-D)+a)^w$ modulo $p^s$ by lifting from modulo $p$. Its coefficient at $-j D$ is $binom(w,j)a^(w-j)$, with $1<=j<=w$. The binomial has valuation at least $s-1-v_p(j)$ by $j binom(w,j)=w binom(w-1,j-1)$. The matching positive coefficient in $(1-b z^2)P^n$ is divisible by $b^(j D-1)$: producing positive exponent $e$ in $P^n$ costs at least $e$ factors of $b$ for $e>=0$. Since $j D-1>=1+v_p(j)$, every such product is zero modulo $p^s$.

*Unit case.* For $s=1$, $C_1=1$ gives the assertion. For $s>=2$ put $F=1+a z+b z^2$. Logarithmic differentiation in the form $z(P^w)'=w(-z^(-1)+b z)P^(w-1)$ gives the exact identity
$ j C_j=w [z^(w-j)] (1-b z^2)F^(w-1). $
For $1<=j<w$ the bracket modulo $p$ equals $[z^(w-j)](1-b z^2)/F$, since $F^w equiv F(z^w) mod p$. Factor $F=(1-r z)(1-t z)$ over a splitting field. Then $r+t=-a$, $r t=b$, and the last rational function is
$ 1/(1-r z)+1/(1-t z)-1. $
Its coefficient at every positive degree $h$ is $r^h+t^h$, including the repeated-root case.

#pagebreak()
== 3. Evaluation of the first two coefficients
*Odd primes.* For $j=1$ the residue of $C_1/w$ is $r^(w-1)+t^(w-1)$. If the $w$-power Frobenius fixes both nonzero roots, this is two. Otherwise it exchanges the roots, giving $(a^2-2b)/b$. The exchange requires nonsquare discriminant and odd $s-1$. If $a^2=2b$ in the base field, the discriminant is $-a^2$ with $a$ nonzero, so it is nonsquare precisely for $p equiv 3 mod 4$. This proves the ordinary-endpoint test.

In the exceptional case $w>=3$ and $2C_2/w$ has residue $r^(w-2)+t^(w-2)=(r^3+t^3)/b^2=a/b$. The last equality uses $r+t=-a$, $r t=b$ and $a^2=2b$. This residue is nonzero, and two is a unit. Thus $C_2$ has valuation exactly $s-1$.

*The prime two.* Assume $b$ odd and $s>=2$. If $a$ is odd then modulo two the roots of $1+z+z^2$ are the two primitive cube roots of unity. Squaring exchanges them. When $s$ is even they are exchanged by the $w$-power map, giving $C_1/w equiv 1 mod 2$. When $s$ is odd, they are fixed, giving $C_1/w equiv 0 mod 2$. In that case $w>=4$ and $2 C_2/w$ is congruent to $r^(-1)+t^(-1)=1$ modulo two. Hence $C_2$ has valuation $s-2$.

If $a$ is even, lifted Frobenius gives $P^w equiv (z^(-1)+z)^w mod 2^s$. The latter has zero coefficient at exponent $-1$. Its coefficient at $-2$ is $binom(w,w/2-1)$. For $w=2$ this is one. For $w>=4$ the lower index is odd, and the binomial has valuation $s-1$: use the binomial identity of Section 2 and the fact that every coefficient of $(1+z)^(w-1)$ is odd, since modulo two it equals $(1+z^w)/(1+z)$. This completes the classification. $square$

*Period along shift multiples.* If $p mid b$ then $T_w equiv a^w mod p^s$, by lifting $P equiv z^(-1)+a mod p$ to exponent $w$ and taking constant terms. When $p$ does not divide $a$, the least positive $h$ for which $M_(n+h p^k) equiv M_n mod p^s$ for all $n$ is the multiplicative order of $a$ modulo $p$. Indeed the global law iterates with multiplier $a^(w h)$, which must be one by taking $n=0$. Reduction modulo $p$ forces the stated order to divide $h$. Conversely $a^h equiv 1 mod p$ lifts to $a^(w h) equiv 1 mod p^s$. When $p$ also divides $a$, $a^w$ vanishes modulo $p^s$ since $w>=s$, so every term from index $p^k$ onward vanishes modulo $p^s$.

== Verification and scope
The companion program evolves path counts by height. For unrestricted returns a first-excursion decomposition gives $T(z)=1/(1-a z-2b z^2 M(z))$. For $p=2,3,5,7,11$ it checks $-1<=a<=p$, $-p<=b<=p$, and all $k>=s>=1$ with $p^k<=250$, testing endpoints and their valuations and sampling the all-index case. Four Z3 queries check the two support boundaries, a cubic identity and the modulus-nine example.

A fifth query verifies a whole family modulo four. Starting with arbitrary counts at heights zero through four, it applies four steps of the path recurrence modulo four; higher starting heights cannot return to zero in four steps. For every even $b$ it confirms that the new height-zero count equals $T_2$ times the old one and that $T_2^2=T_2$ modulo four. Taking the starting row at any time $n$ and iterating gives the theorem for every $n$, $p=s=2$, and $k>=2$ with even $b$. The full prime-power classification uses the written proof above.

Related work includes Deutsch and Sagan, #link("https://www.sciencedirect.com/science/article/pii/S0022314X05001472")[_Congruences for Catalan and Motzkin numbers and related sequences_]; the #link("https://math.colgate.edu/~integers/aa22/aa22.pdf")[study of generalized Motzkin numbers modulo primes in Integers 26, A22]; and the #link("https://github.com/csir2354-hash/math/blob/cf6b486b1d96e90df16e1bbb52d7128d6599ecf9/motzkin-blocks/paper.pdf")[companion note on the unweighted endpoints].

