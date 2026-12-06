#set document(title: "Four Motzkin congruences and the first failure of a prime-power block")
#set page(paper:"a4",margin:(x:24mm,y:23mm),numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:.72em)
#align(center)[#text(size:20pt,weight:"bold")[Four Motzkin congruences and the first\ failure of a prime-power block] #v(5pt)
Research note · 6 December 2026]

*Abstract.* Peter Bala recorded four conjectural congruences in OEIS A001006 on 10 February 2022. We derive all four from coefficient extraction. The two proposed initial intervals end exactly one index before failure. At arbitrary prime-power precision a central trinomial factor gives the corresponding sharp weighted interval.

== 1. Path counts and shifted indices
Write $M_n$ for the number of walks of length $n$ from height zero back to zero, using height increments $-1,0,1$ and staying nonnegative. Put $F(x)=1+x+x^2$, $P(x)=F(x)/x$. Write $[x^j]$ for coefficient extraction and CT for the constant term. Let $T_n="CT" P^n$ and $U_n=[x^1]P^n$. Reflection of the initial segment ending at the first visit to $-1$ bijects the forbidden returning walks with unrestricted walks ending at height two. Thus
$ M_n="CT" (1-x^2)P^n=[x^n](1-x^2)F(x)^n. $
The coefficients of $P^n$ are symmetric in their exponents. In OEIS notation $U_n$ is A005717$(n)$ with $U_0=0$, and $T_(n-1)+U_(n-1)$ is A005773$(n)$ for $n>=1$ [1,2]. For example, $U_n$ counts length-$n$ walks with one more up-step than down-steps; summing the multinomial counts gives the binomial formula in A005717.

*Theorem 1.* Let $p>=5$ be prime, $q=p^r$, $r>=1$, and $n>=1$. Modulo $p$,
$ M_(n q-2) equiv cases(-U_(n-1) & q equiv 1 mod 3, -U_(n-1)-T_(n-1) & q equiv 2 mod 3). $
This gives Bala’s first two congruences, including the extension of the second to every odd $r$ when $p equiv 5 mod 6$.

*Proof.* In formal power series define $c_j=[x^j]1/F(x)$, zero for negative indices. Since $1/F(x)=(1-x)/(1-x^3)$, its coefficients repeat $1,-1,0$. Differentiating $x/F(x)$ gives $(1-x^2)/F(x)^2$, whose coefficient of degree $j>=0$ is $(j+1)c_j$. Over the field of order $p$, $F(x)^q=F(x^q)$. Hence in the coefficient of degree $n q-2$ of $(1-x^2) F(x)^(n q-2)$, the term of degree $(n-m)q$ from $F(x^q)^n$ is multiplied by $(m q-1)c_(m q-2) equiv -c_(m q-2)$ for $1<=m<=n$.

Encode these weights before the minus sign as a series in $z$. For $q equiv 1 mod 3$, the list for $m=1,2,3,dots$ repeats $0,1,-1$, giving $z^2/F(z)$. For $q equiv 2 mod 3$ it repeats $1,0,-1$, giving $z(1+z)/F(z)$. Multiply by $F(z)^n$ and take $-[z^n]$. The first expression is $-[z^(n-2)]F(z)^(n-1)=-U_(n-1)$ by symmetry; the second adds the negative central coefficient. $square$

#pagebreak()
== 2. The exact end of the block
*Theorem 2.* Let $p>=5$ be prime and $k>=s>=1$. Put $w=p^(s-1)$ and $D=p^(k-s+1)$. Then
$ M_(n+p^k) equiv T_w M_n mod p^s quad (0<=n<=D-3). $
At $n=D-2$ the left side minus $T_w M_n$ is congruent to $-w u$ modulo $p^s$, where $u=1$ for $w=1$; otherwise $u=2$ if $w equiv 1 mod 3$ and $u=-1$ if $w equiv 2 mod 3$. The difference is always nonzero at that index. The statement for $s=1$ holds also at $p=3$.

*Proof.* Coefficientwise modulo $p$, $P(x)^D equiv P(x^D)$. If $A equiv B mod p^h$ for integer Laurent polynomials and $h>=1$, binomial expansion gives $A^p equiv B^p mod p^(h+1)$. Iterating $s-1$ times gives $P(x)^(p^k) equiv P(x^D)^w mod p^s$.

Set $H=(1-x^2)P^n$. Its exponents range from $-n$ to $n+2$. When $n<=D-3$, zero is the only multiple of $D$ in that range. Hence only the constant coefficient $T_w$ of $P(x^D)^w$ contributes to the constant term of their product. When $n=D-2$, exactly one extra exponent, $D$, can contribute. Its coefficient in $H$ is $-1$. The defect is therefore $-U_w$ modulo $p^s$.

Comparing coefficients of $x^1$ in $x (P^w)'=w (x-x^(-1))P^(w-1)$ gives $U_w=w M_(w-1)$. If $w=1$, this is one. Otherwise $w>=5$. Modulo $p$, $F(x)^w=1+x^w+x^(2w)$, whence
$ M_(w-1) equiv [x^(w-1)] (1-x^2)/F(x)=c_(w-1)-c_(w-3). $
Reading the repeating coefficients from Section 1 gives $2$ or $-1$ as asserted. Neither is divisible by $p$. $square$

*Removing the weight at precision two.* We have $T_1=1$. For $p>=5$, $T_p equiv 1 mod p^2$ (also a case of Pan and Sun [3]). Here is a direct check. Extract the coefficient of degree $p$ from $F(x)^p=(1-x^3)^p(1-x)^(-p)$. The constant choice in the first factor contributes $binom(2p-1,p)$, which is one modulo $p^2$: expand the product of $1+p/i$ for $1<=i<p$, pairing $i$ with $p-i$ in the linear term. Each remaining choice $1<=j<=floor(p/3)$ contributes a signed product of $binom(p,j)$ and $binom(p+m-1,m)$, with $m=p-3j$ strictly between zero and $p$. Both coefficients are divisible by $p$. This proves the congruence. Thus $s=1,2$ give precisely Bala’s third and fourth assertions, and the next index fails for each allowed prime and shift.

#pagebreak()
== 3. A small example and reproducibility
For $p=5$, $k=s=2$, the shift is 25 and the predicted first failure is $5-2=3$. Direct iteration gives

#align(center)[#table(columns:4,inset:7pt,stroke:none,table.hline(),
[$n$],[$M_n mod 25$],[$M_(n+25) mod 25$],[Difference modulo 25],table.hline(),
[0],[1],[1],[0],[1],[1],[1],[0],[2],[2],[2],[0],[3],[4],[9],[5],table.hline())]

The proof explains the last entry: the previously absent coefficient enters with sign minus, and $-5M_4=-45 equiv 5 mod 25$. At higher precision the multiplier matters. For example, at $p=5$, $k=s=3$, $M_125 equiv T_25 equiv 51 mod 125$, while $M_0=1$.

The accompanying checker builds both sequences over the integers with exact divisions. For $n>=2$ it uses
$ (n+2)M_n=(2n+1)M_(n-1)+3(n-1)M_(n-2), $
$ n T_n=(2n-1)T_(n-1)+3(n-1)T_(n-2), $
with the first two terms of both sequences equal to one. With indices at most 5000 and odd primes below 100, its checks comprise 5345 shifted-index evaluations, 31509 weighted-prefix evaluations, and 85 first defects. Every available first defect is checked against its signed residue. Separate Z3 checks exclude violations of the support bounds, check the numerator in the differentiation identity, and verify the displayed four-row block from a symbolic integer recurrence. The universal coefficient arguments are given in Sections 1 and 2.

== References
\[1\] OEIS Foundation, #link("https://oeis.org/A001006")[A001006, Motzkin numbers], especially the four conjectures recorded by Peter Bala on 10 February 2022. The entry separately credits earlier results on special indices.

\[2\] OEIS Foundation, #link("https://oeis.org/A005717")[A005717], #link("https://oeis.org/A005773")[A005773], and #link("https://oeis.org/A002426")[A002426].

\[3\] Hao Pan and Zhi-Wei Sun, #link("https://arxiv.org/abs/2012.05121")[_Supercongruences for central trinomial coefficients_], arXiv:2012.05121.
