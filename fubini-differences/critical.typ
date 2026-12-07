#set document(title:"Extra powers of two in critical differences of even-index Fubini numbers")
#set page(paper:"a4",margin:(x:23mm,y:21mm),numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:.68em)
#align(center)[#text(size:19pt,weight:"bold")[Extra powers of two in critical differences\ of even-index Fubini numbers] #v(4pt)
Research note · 7 December 2026]

*Abstract.* At a critical index the even and odd exponential terms in a Fubini difference have the same minimum 2-adic valuation. We identify the orders giving any prescribed amount of extra divisibility. For sufficiently large odd orders they form a single residue class, with density halving at each successive level.

== 1. Statement
Let $F_t$ count rankings with ties of $t$ labeled elements. Write $a_n=F_(2n)$ and $D_r(n)=Delta^r a_n$, where $Delta f(n)=f(n+1)-f(n)$. This sequence occurs in #link("https://oeis.org/A249938")[OEIS A249938]. Our #link("https://github.com/csir2354-hash/math/blob/95193441d118dd52fb5ac5c21323e386519036e9/fubini-differences/higher-differences.md")[previous note] found the lower bound $min(2n+1,3r+2)$ for $v_2(D_r(n))$, exact when the two arguments differ. Here $v_2$ counts factors of two and $v_2(0)=infinity$.

They coincide when $r$ is odd and $n=(3r+1)/2$. For positive odd $r$ define the extra valuation
$ E(r)=v_2(D_r((3r+1)/2))-(3r+2). $

*Theorem.* For each integer $L>=4$ there is a unique odd residue $c_L$ modulo $2^(L-3)$ such that, for every positive odd $r>=L-4$,
$ E(r)>=L quad <==> quad r equiv c_L mod 2^(L-3). $
These classes are nested. Within the odd positive integers, the natural density of $E(r)>=L$ is $2^(-(L-4))$. In particular the extra valuation is unbounded.

#align(center)[#table(columns:8,inset:4pt,stroke:none,table.hline(),
[$L$],[4],[5],[6],[7],[8],[9],[10],table.hline(),
[modulus],[2],[4],[8],[16],[32],[64],[128],
[$c_L$],[1],[3],[3],[3],[3],[35],[35],table.hline())]

For instance, $E(1)=4$, $E(3)=7$ and $E(35)=10$. At level 8, order 3 satisfies the residue test but fails the divisibility test: it lies below the theorem’s threshold.

== 2. Normalizing the difference
Set $S(r)=-D_r((3r+1)/2)/2^(3r+2)$. To compute this integer at any binary precision, use the exponential generating function $1/(2-e^x)$ for $F_t$. The finite identity
$ 1/(2-y)+sum_(j=1)^B 2^(j-1)y^(-j) = 2^B y^(-B)/(2-y) $
with $y=e^x$ gives $a_n equiv -sum_(j=1)^B 2^(j-1)j^(2n) mod 2^B$: the remaining exponential coefficients are integers times $2^B$ by the binomial convolution formula. Applying $Delta^r$ multiplies each power term by $(j^2-1)^r$. Take $B$ arbitrarily large before dividing by $2^(3r+2)$.

#pagebreak()
The normalized terms have the form $c b^r$ with the following coefficients and bases. The $j=1$ term vanishes.
#align(center)[#table(columns:3,inset:5pt,stroke:none,table.hline(),
[index],[coefficient $c$],[base $b$],table.hline(),
[$j=2u$, $u>=1$],[$2^(2u-2)u$],[$u^3(4u^2-1)$],
[odd $j>=3$],[$2^(j-3)j$],[$j^3(j^2-1)/8$],table.hline())]
All entries are integers. Modulo any fixed power of two only finitely many coefficients survive. Define $U(r)$ by retaining only odd bases, interpreting its congruences through these finite sums. For even $u$, the first row has valuation at least $3+3r$. In the second row any even base has $j>=7$, hence valuation at least $4+r$ after including its coefficient. Consequently $S(r) equiv U(r) mod 2^(r+4)$.

== 3. Why exactly one class survives
For odd $r$ and every $h>=1$, we claim
$ v_2(U(r+2^h)-U(r))=h+3. $
For any odd $b$, $b^(2^h)-1$ is divisible by $2^(h+2)$: start with $b^2 equiv 1 mod 8$ and square repeatedly. Apart from $u=1$ and $j=3$, every retained coefficient is a multiple of four, so the other terms vanish modulo $2^(h+4)$. The two surviving terms are $3^r$ and $3 dot 27^r$. With $x=3^(2^h)$ their combined difference is
$ (x-1)(3^r+3 dot 27^r (x^2+x+1)). $
Here $v_2(x-1)=h+2$: the initial difference is eight and each squaring multiplies it by a number congruent to two modulo four. Since $x equiv 1 mod 4$, the parenthesis is two modulo four. This proves the claim.

At $r=1$ the only odd-base contributions modulo 16 are $3$, $81$ and $4 dot 5 dot 375$, whose sum is zero modulo 16. The claim with $h=1$ propagates this property to all odd orders. Suppose $c_L$ is the unique class for $U(r) equiv 0 mod 2^L$. An increment of $2^(L-3)$ flips binary digit $L$ by the claim; twice this increment preserves that digit. Hence exactly one of the two lifts is zero modulo $2^(L+1)$. This proves existence, uniqueness and compatibility inductively. Substituting $S(r)$ is valid when $L<=r+4$. Finite initial exceptions do not affect density. $square$

*Verification.* The companion Python script lifts the class to 60 bits and cross-checks 43 exact differences computed by an independent first-block recurrence. At level 8, a separate Z3 bit-vector certificate verifies the initial values, update for every counter (including wraparound), and the residue test for all $r=5+2k$, $k>=0$. The proof for arbitrary precision is the algebraic argument above.
