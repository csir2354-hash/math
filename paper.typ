#set document(title: "Prescribing the least additive shift for prime-square Egyptian fractions")
#set page(paper: "a4", margin: (x: 24mm, top: 22mm, bottom: 21mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: .65em)
#set heading(numbering: none)
#let source = "https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/CONJECTURE.md"
#let j(a,b) = math.lr(math.frac(a,b), size: 105%,)
#let jac(a,b) = $lr((#j(a,b)))$
#align(center)[
  #text(size: 20pt, weight: "bold")[Prescribing the least additive shift\ for prime-square Egyptian fractions]
  #v(5pt)
  Research note · 6 December 2026
]
#v(4pt)
*Abstract.* For certain primes $p$, a public computational study proposed a uniform upper bound for the least shift $A=4x-p^2$ in a three-term unit-fraction representation of $4/p^2$. We show that every prime $R>=7$ congruent to $3$ modulo $4$ occurs as the exact least shift for infinitely many primes in the proposed class. The argument combines a Jacobi-symbol obstruction with the primitive shifted-prime theorem of Fuchs, Hsu, Rickards, Schindler and Stange. An explicit instance with least shift $163$ has an independently checkable finite certificate.

== 1. The question
For an odd prime $p$, call $A$ _working_ if $x=(p^2+A)/4$ is a positive integer and $4/p^2=1/x+1/y+1/z$ for positive integers $y,z$. Positivity forces $A>0$, and integrality forces $A equiv 3 mod 4$. Write $a(p)$ for the least working shift when one exists. We use the research repository’s _Tier 3_ to mean primes $p equiv 1 mod 12$ for which $(p+3)/4$ has no positive divisor congruent to $2$ modulo $3$. The repository reported a maximum of $159$ through $p<=10^8$ and asked whether an absolute upper bound exists [1].

*Theorem 1.* Fix a prime $R>=7$ with $R equiv 3 mod 4$. For all sufficiently large $X$, at least $c_R X/(log X)^(3/2)$ Tier 3 primes $p<=X$ satisfy $a(p)=R$, for a constant $c_R>0$. The representation at $R$ can have three distinct denominators.

*Theorem 2.* The Tier 3 prime $P=8 759 182 157 881$ has $a(P)=163$.

== 2. A necessary character condition
Fix $0<A<p$ with $A equiv 3 mod 4$, and put $B=p^2 x$. Subtracting $1/x$ leaves $A/B$. A two-term representation implies
$ (A y-B)(A z-B)=B^2. $
Both factors are positive since $A/B>1/y,1/z$. Thus a positive divisor $d$ of $B^2$ must satisfy $d equiv -B mod A$. Conversely, $gcd(A,B)=1$ since $4x=p^2+A$ and $p>A$. Given such a divisor, its partner $B^2/d$ is also congruent to $-B$, so adding $B$ to each factor and dividing by $A$ recovers $y,z$.

*Lemma.* If the Jacobi symbol $#jac($p$,$A$)=1$, then $A$ cannot work.

*Proof.* For any odd prime $q$ dividing $x$, we have $p^2 equiv -A mod q$ and $q$ divides neither $p$ nor $A$. Quadratic reciprocity for the Jacobi symbol, using $A equiv 3 mod 4$, gives $#jac($q$,$A$) = #jac($-A$,$q$) = 1$. If $2$ divides $x$, the identity $4x=p^2+A$ gives $A equiv 7 mod 8$, so $#jac($2$,$A$)=1$ too. By hypothesis the remaining possible prime factor $p$ of $B$ also has symbol $1$. Every divisor of $B^2$ therefore has symbol $1$, whereas $-B$ has symbol $-1$ because $#jac($-1$,$A$)=-1$. This excludes the required divisor. $square$

#pagebreak()
== 3. Constructing primes with prescribed least shift
Fix $R$ as in Theorem 1. Let $M$ be the product of primes $q$ with $5<=q<R$ (an empty product is one). Choose a residue $l$ modulo $m=M R$ by the Chinese remainder theorem:
$ l equiv 1 mod M, quad l equiv -1 mod R. $
In particular $gcd(l,m)=1$. We construct primes in this class of the form
$ p=4 f(u,v)-3, quad f(u,v)=u^2+u v+v^2, quad gcd(u,v)=1. $

*Existence and count.* Apply [2, Theorem 1.1(2)] with form $f$, multiplier $4$, shift $-3$, and progression $l mod m$. The form is primitive and positive definite with leading coefficient $1$ and nonsquare discriminant $D=-3$. The multiplier and shift are coprime and their product is even. The modulus $m$ is coprime to $2 D dot 4=-24$. Finally $l+3$ is $4$ modulo every prime of $M$ and $2$ modulo $R$, hence coprime to $m$. These verify the local conditions of the cited theorem. It supplies the stated lower bound for primes primitively represented in the progression. Discard the finitely many $p<=R$.

*Tier 3 membership.* Write $c=f(u,v)=(p+3)/4$. It is odd since $u,v$ are coprime. Modulo $3$, $f(u,v) equiv (u-v)^2$; since $p>3$ is prime, $3$ cannot divide $c$. Hence $p equiv 1 mod 12$. Suppose a prime $q equiv 2 mod 3$ divides $c$. It cannot divide $v$, as that would force it to divide $u$. In the field modulo $q$, the element $t=u/v$ satisfies $t^2+t+1=0$. Thus $t^3=1$ and $t!=1$ (otherwise $q=3$). Its order would be three, impossible since $3$ does not divide $q-1$. Every prime factor of $c$ is consequently $1$ modulo $3$, as is every divisor.

*Excluding all smaller shifts.* For $0<A<R$ with $A equiv 3 mod 4$, every prime factor of $A$ is either $3$ or divides $M$. The constructed prime is $1$ modulo each of them. Multiplicativity in the lower argument of the Jacobi symbol gives $#jac($p$,$A$)=1$, including for nonsquarefree $A$. The lemma excludes every such shift.

*Attaining the prescribed shift.* Set $x=(p^2+R)/4$ and
$ y=(p x (p+1))/R, quad z=p y. $
These are integers since $p equiv -1 mod R$. With $p>R$ they satisfy $0<x<y<z$. Moreover $1/y+1/z=(p+1)/(p y)=R/(p^2 x)$. Adding $1/x$ gives $4/p^2$. This proves Theorem 1. There are arbitrarily large primes $3$ modulo $4$, so the least working shifts of Tier 3 primes are unbounded. $square$

The construction concerns how close a denominator can be to $p^2/4$. Each prime square constructed here has an explicit representation. The general Erdős–Straus question asks for existence of a representation for every integer denominator [3].

#pagebreak()
== 4. A finite certificate for the bound 159
For $P=8759182157881$, trial division or the supplied Lucas certificates prove that $P$ and $c=(P+3)/4=2189795539471$ are prime. Since $P equiv 1 mod 12$ and $c equiv 1 mod 3$, the Tier 3 condition holds. The entries in each row below give roots $r$ of $r^2 equiv P mod A$ in consecutive steps of four. All $A<P$. Thus the lemma applies to all forty shifts.

#align(center)[#table(
  columns: (auto, auto), inset: 6pt, stroke: none,
  table.hline(), [*Shifts*], [*Roots, in order of increasing shift*], table.hline(stroke: .4pt),
  [$3,7,dots,39$], [1, 1, 1, 1, 6, 3, 4, 13, 1, 5],
  [$43,47,dots,79$], [19, 23, 11, 1, 27, 13, 14, 2, 16, 14],
  [$83,87,dots,119$], [4, 5, 8, 6, 23, 33, 39, 10, 26, 6],
  [$123,127,dots,159$], [5, 2, 38, 4, 56, 21, 34, 25, 44, 20],
  table.hline()
)]
To exhibit the next shift, take $A=163$, $x=(P^2+163)/4$, $B=P^2 x$. One witness is
#align(center)[#text(size: 10pt)[`d = 3900951098687538215279801882844803803812861517541`]]
Integer division gives $d mid B^2$, $163 mid (B+d)$, and $163 mid (B+B^2/d)$. The formulas in Section 2 produce distinct positive $x,y,z$. This proves Theorem 2. The concrete prime was found by sieving $P=9240j+1$ for square residues and testing $P$ and $(P+3)/4$ for primality.

*Reproducibility.* The companion `certificate.json` records prime factorizations of all 41 values of $x$, recursive Lucas primality witnesses, and the three final denominators. The checker validates all factor products and Lucas conditions down to the prime 2. In particular, for a proposed prime $n$, a witness with order $n-1$ modulo every prime divisor of $n$ forces that divisor to be at least $n$.

The integer checker enumerates all 128,310 positive divisors across the first forty values of $B^2$, tests the divisor congruence, and cross-multiplies the successful identity. Its optional Z3 run encodes a second finite test: after processing each prime factor of $B^2$, a residue is reachable exactly when one of its predecessors under multiplication by an allowed prime power was reachable. Starting from residue one, the target is unreachable forty times and reachable at 163. The analytic theorem in Section 3 is proved on paper using [2]. The finite SMT checks cover the explicit instance.

== References
#text(size: 9.7pt)[
\[1\] #link(source)[_The Factorization Separation Conjecture_], public research repository, section “The Additive Shift Framework” and open question 5, revision `5047aa3`.\
\[2\] E. Fuchs, C. Hsu, J. Rickards, D. Schindler and K. E. Stange, #link("https://arxiv.org/abs/2504.20289v1")[_Primes represented by shifted quadratic forms: on primitivity and congruence classes_], arXiv:2504.20289v1 (2025), Theorem 1.1.\
\[3\] T. F. Bloom, #link("https://www.erdosproblems.com/242")[_Erdős Problem 242_], problem statement and bibliography.
]
