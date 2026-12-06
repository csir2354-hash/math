#set document(title: "Simultaneous shifts in prime-square Egyptian fractions")
#set page(paper: "a4", margin: (x: 24mm, y: 23mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: .7em)
#align(center)[#text(size: 20pt, weight: "bold")[Simultaneous shifts in prime-square\ Egyptian fractions] #v(4pt)
Research note · 6 December 2026]

*Abstract.* We give a criterion for a finite set of shifts to occur simultaneously for infinitely many Tier 3 primes. The only obstruction is an odd-cardinality subset whose product is three times a square. In particular any two individually attainable shifts occur together infinitely often. Three shifts can already be incompatible. We also certify five exact minima absent from a published computational sample.

== 1. Definitions and theorem
Following [1], a Tier 3 prime is a prime $p equiv 1 mod 12$ such that $(p+3)/4$ has no divisor congruent to two modulo three. A positive integer $A equiv 3 mod 4$ _works_ for $p$ if, on fixing $x=(p^2+A)/4$, there are positive integers $y,z$ with $4/p^2=1/x+1/y+1/z$. Different shifts for the same prime use different triples.

*Theorem.* Let $S$ be a nonempty finite set of positive integers congruent to three modulo four. There exist Tier 3 primes $p>max S$ for which every shift in $S$ works if and only if no odd-cardinality subset of $S$ has product $3t^2$ for an integer $t$. In the affirmative case the number of such primes up to $X$ is at least $c_S X/(log X)^(3/2)$ for sufficiently large $X$, with $c_S>0$. Each constructed triple has distinct denominators.

*Divisor test.* Write $B=p^2 x$. Subtracting $1/x$ leaves $A/B$. A split into two positive unit fractions gives
$ (A y-B)(A z-B)=B^2. $
Both factors are positive. If $p$ is coprime to $A$, then so is $B$, since $4x=p^2+A$. A split exists precisely when some positive divisor $d$ of $B^2$ satisfies $d equiv -B mod A$. Its partner $B^2/d$ then has the same residue. Adding $B$ to each factor and dividing by $A$ gives $y,z$.

*Character obstruction.* Write $chi_(A) (n)$ for the Jacobi symbol with numerator $n$ and odd denominator $A$. When $p$ is coprime to $A$, a working shift requires $chi_(A) (p)=-1$ [3]. Indeed, if an odd prime $q$ divides $x$, reciprocity gives $chi_(A) (q)=chi_(q) (-A)=1$ because $p^2 equiv -A mod q$. If $2$ divides $x$, then $A equiv 7 mod 8$ and $chi_(A) (2)=1$. Thus if $chi_(A) (p)=1$, every divisor of $B^2$ has symbol $1$ whereas $chi_(A) (-B)=-1$. The divisor test gives a contradiction.

*Necessity.* Multiply the required signs over an odd number of working shifts. Their product must be $-1$. If their denominators multiply to $3t^2$, the product equals $chi_(3) (p)=1$ since $p equiv 1 mod 3$. This proves the necessary condition.

#pagebreak()
== 2. Forcing all the divisors on one progression
For each prime $q>=5$ dividing a member of $S$, put one column in a matrix over the two-element field. Row $A$ records the parities of the exponents of these primes in $A$. The system asking for the dot product of each row with a common vector $h$ to be $1$ is consistent: the only obstruction would be an odd number of rows summing to zero. Their product would be a square or three times a square, because only the exponent of three could still be odd. An odd number of these shifts has product three modulo four, excluding a square. The remaining possibility was excluded by hypothesis.

Let $M$ be the least common multiple of the prime-to-three parts of the shifts. Choose a unit $l$ modulo $M$ whose Legendre symbol at each prime $q$ is $(-1)^(h_q)$ and with $l$ different from $-3$ modulo $q$. For a positive sign take one. For a negative sign at least two nonsquares are available since $q>=5$. Lift to the prime powers and combine by the Chinese remainder theorem. Consequently every unit $u$ modulo $A$ agreeing with $l$ modulo the prime-to-three part of $A$, and with $u equiv 1 mod 3$ if $3 mid A$, satisfies $chi_(A) (u)=-1$.

For each such pair $(A,u)$ choose a different auxiliary prime $t>max S+9$ with
$ 4t equiv -u^3 mod A. $
Dirichlet’s theorem applies since the residue is a unit. Its Jacobi symbol is $chi_(A) (t)=chi_(A) (-1)chi_(A) (u)^3=1$. Reciprocity gives $chi_(t) (-A)=1$. Choose a square root $v$ of $-A$ modulo $t$. It is nonzero, and cannot equal $-3$ modulo $t$, since $t>A+9$.

Impose $p equiv l mod M$ and $p equiv v mod t$ for every auxiliary prime, writing the combined progression as $p equiv L mod m$. By construction $m$ is coprime to $24$, and both $L$ and $L+3$ are units modulo $m$. Apply Fuchs et al. [2, Theorem 1.1(2)] to $p=4 f(a,b)-3$ with $f=a^2+a b+b^2$ and coprime $a,b$. The form is primitive, positive definite, has discriminant $-3$ and leading coefficient one. The shift and multiplier are coprime with even product. The progression satisfies the two unit conditions above and is coprime to twice the discriminant times the multiplier. The cited theorem gives the asserted lower bound.

Discard finitely many small primes. The norm $f$ is odd by primitivity and is $0$ or $1$ modulo three; $p>3$ rules out zero. A prime $q equiv 2 mod 3$ dividing $f$ would give a root $a/b$ of $T^2+T+1$ modulo $q$ (primitivity gives $q$ coprime to $b$). This root has order three, impossible since three does not divide $q-1$. Hence all divisors of $f$ are one modulo three and $p$ is Tier 3.

For each $A$, take the auxiliary prime for the actual residue $u$ of $p$ modulo $A$. It divides $x$ since $p^2 equiv -A mod t$. Now $d=p t$ divides $B$, and $4d equiv -p^4 equiv -4B mod A$. This constructs the required split. For sufficiently large $p$ we have $d<B$ and $B/A>x$, so $x<y<z$. This proves the theorem.

#pagebreak()
== 3. Consequences and finite checks
*Single shifts.* A shift occurs at arbitrarily large Tier 3 primes exactly when it is not three times a square. The excluded shifts in fact fail also at primes dividing the shift. To see this, write $A=3s^2$ with $s$ odd. Then $x$ is odd and is one modulo three. If an odd prime $q equiv 2 mod 3$ divides $x$, it cannot divide $p$ or $s$: in the latter case it would divide $p$. Thus $-3$ is a nonzero square modulo $q$ by $4x=p^2+3s^2$, contrary to quadratic reciprocity. All prime factors of $B$ are therefore one modulo three. The positive divisor $A y-B$ would be two modulo three, impossible.

*Pairs and triples.* Any pair of individually attainable shifts passes the subset test. For the triple $7,11,231$, the product is $3 dot 77^2$. No Tier 3 prime divides that product, so the character obstruction excludes simultaneous success for every Tier 3 prime. Each pair has a small explicit witness. The two divisors in a row correspond to the two listed shifts.

#align(center)[#table(columns: 4, inset: 5pt, stroke: none,
 table.hline(), [*$p$*], [*Shifts*], [*First $d$*], [*Second $d$*], table.hline(),
 [241],[7, 11],[482],[723], [313],[7, 231],[626],[150916706],
 [673],[11, 231],[6057],[1524106085],table.hline())]

*Five least shifts.* The following exact minima occur outside the search range $p<=10^8$ of [1]. Each row includes a divisor for the successful shift. The certificate checks all smaller shifts, including composite ones. It does not assert minimality of the prime in each row.

#align(center)[#text(size: 9.4pt)[#table(columns: 3, inset: 4pt, stroke: none,
 table.hline(), [*Least shift*],[*Tier 3 prime*],[*Successful divisor*], table.hline(),
 [119],[164619285601],[12346446420075],
 [123],[312433321201],[45628950382530568651798511],
 [131],[65187072721],[20020874420192896641],
 [139],[1109576483401],[240778096898017],
 [151],[2157052211161],[856598029879313955608267],table.hline())]]

For each prime in the table, $(p+3)/4$ is itself a prime congruent to one modulo three. The attached checker recursively verifies Lucas primality certificates, multiplies out each supplied factorization, and checks the successful fractions by cross multiplication. It exhausts the positive divisors of $B^2$ at each smaller shift. A separate Boolean recurrence in Z3 computes reachability of residues after allowing each successive prime power. Both computations use the checked factorizations. Z3 excludes 162 smaller shifts and admits the five displayed minima. The general theorem in Section 2 uses a mathematical proof and the cited analytic theorem.

#pagebreak()
== 4. Classification of the eighteen reported omissions
The finite search in [1] lists eighteen shifts absent as first successes. The theorem and explicit checks give the following complete classification of that list:

#align(center)[#table(columns: (auto,auto), inset: 4pt, stroke: none,
table.hline(), [*Status on Tier 3 primes*],[*Shifts*],table.hline(),
[Never works],[3, 27, 75, 147],
[Works, never first],[35, 55, 63, 91, 99, 115, 135, 143, 155],
[Can be first],[119, 123, 131, 139, 151],table.hline())]

The first and last rows follow from Section 3. Every entry of the middle row works somewhere by the singleton theorem. Write $s_q$ for the Legendre symbol of $p$ modulo $q$. The table below certifies that $s_q=-1$ forces the smaller shift $a$ to work, under the indicated extra hypothesis. The primes indexing these symbols cannot equal a Tier 3 prime here: the only candidate congruent to one modulo twelve is 13, for which $(13+3)/4=4$.

#align(center)[#table(columns: 6, inset: 4pt, stroke: none,
table.hline(),[$a$],[$q$],[$g$],[Extra hypothesis],[Residues],[Residues covered],table.hline(),
[7],[7],[2],[—],[3],[3], [15],[5],[2],[—],[2],[2],
[11],[11],[3],[—],[5],[5], [39],[13],[10],[$s_5=1$],[6],[6],
[23],[23],[6],[—],[11],[11], [31],[31],[4],[—],[15],[15],table.hline())]

*Verification of the table.* Here $g$ always divides $x=(p^2+a)/4$. Odd squares are one modulo eight, and $p^2 equiv 1 mod 3$. For 39 the extra hypothesis gives $p^2 equiv 1 mod 5$. For 31 note that $(p+3)/4$ is odd, so $p equiv 1 mod 8$ and $p^2 equiv 1 mod 16$. For each unit residue $r=p mod a$ with $s_q=-1$, restricting to $r equiv 1 mod 3$ if $3 mid a$, put $w=r^2/(4g) mod a$. All six inverses exist. Try the following finite list:
$ d=p^i (x/g)^j k, quad 0<=i<=4, quad 0<=j<=2, quad k mid g^2, quad k>0. $
Every $d$ divides $B^2=p^4 x^2$. For each residue a choice satisfies $4r^i w^j k+r^4 equiv 0 mod a$, which is exactly the required congruence. The counts above are obtained by these three finite loops, implemented and independently checked on the selected witnesses with Z3 in `cover.py`.

*Applying the table.* A working shift requires negative Jacobi symbol. Its sign for 35, 55, 91, 115, 143, 155 is respectively $s_5 s_7$, $s_5 s_11$, $s_7 s_13$, $s_5 s_23$, $s_11 s_13$, $s_5 s_31$. For 63, 99 and 135 the signs reduce to $s_7$, $s_11$ and $s_5$. A negative factor gives a smaller working shift by the table. When applying the 39 row to 91 or 143, either its extra hypothesis holds or 15 already works. This proves the middle row.

== References
#text(size: 9.5pt)[
\[1\] #link("https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/CONJECTURE.md")[_The Factorization Separation Conjecture_], computation and skipped shifts, revision `5047aa3`.\
\[2\] E. Fuchs, C. Hsu, J. Rickards, D. Schindler and K. E. Stange, #link("https://arxiv.org/abs/2504.20289v1")[_Primes represented by shifted quadratic forms: on primitivity and congruence classes_], arXiv:2504.20289v1 (2025).\
\[3\] #link("https://github.com/csir2354-hash/math/blob/9928355659ee5793321340698d93a44749c0256c/paper.pdf")[_Prescribing the least additive shift for prime-square Egyptian fractions_], companion note (2026), Section 2.
]
