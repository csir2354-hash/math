#set document(title:"A common divisor of even-index Fubini differences")
#set page(paper:"a4",margin:(x:24mm,y:22mm), numbering:"1")
#set text(font:"Libertinus Serif", size:11pt)
#set par(justify:true,leading:.69em)
#align(center)[#text(size:19pt,weight:"bold")[A common divisor of even-index Fubini differences] #v(4pt)
Research note · 7 December 2026]

*Abstract.* An OEIS conjecture of Federico Provvedi singles out 288 in the differences of consecutive even-index Fubini numbers. Under the common-divisor interpretation, the conjecture holds. From the fourth index onward the differences even have the fixed residue 12384 modulo 20736. This is the largest modulus giving a constant difference from that index. An integer recurrence on partially built partitions gives a three-row certificate and a machine-checked proof.

== 1. Statement and interpretation
Let $F_t$ count ordered partitions of a set with $t$ distinct elements, including one empty partition when $t=0$. Set $a_n=F_(2n)$ and $d_n=a_(n+1)-a_n$. The entry #link("https://oeis.org/A249938")[OEIS A249938] records two observations proposed by Federico Provvedi in November 2020. We address the one about differences and the number 288.

*Theorem.* For any positive integer $m$,
$ (forall n>=2, quad m ∣ d_n) quad <==> quad m ∣ 288. $
Furthermore $d_n equiv 12384 mod 20736$ for every $n>=4$. A positive integer $m$ makes $d_n$ constant modulo $m$ on this entire tail if and only if $m$ divides 20736. The sequence $a_n$ modulo 20736 has least eventual period 72 and first becomes periodic at index 4.

The placement of the quantifier matters. At one fixed index there can be additional divisors: $d_2=4683-75=4608$ is divisible by 512, while 288 is not. The theorem determines precisely the divisors shared by *all* the differences in the stated range.

#align(center)[#table(columns:5,inset:5pt,stroke:none,table.hline(),
[$n$],[2],[3],[4],[5],table.hline(),
[$a_n mod 20736$],[75],[4683],[6699],[19083],
[$d_n mod 20736$],[4608],[2016],[12384],[12384],table.hline())]

== 2. Counting completions
Let $H(t,k)$ count ways to insert $t$ further distinct labels, in a fixed processing order, into a partition with $k$ existing blocks, and to order all blocks at the end. The next label joins one of $k$ blocks or starts a new one. Hence
$ H(0,k)=k!, quad H(t+1,k)=k H(t,k)+H(t,k+1), quad F_t=H(t,0). $
The insertion history is recovered by deleting the new labels in reverse order, with empty blocks removed. This counts each completion once.

Write $M=20736=2^8 3^4$. Since $M$ divides $10!$, induction on $t$ in the recurrence proves $H(t,k) equiv 0 mod M$ for every $k>=10$. Thus the first ten columns determine the evolution modulo $M$.

#pagebreak()
== 3. A certificate for all indices
For $n>=0$ put $v_n(k)=H(2n+2,k)-H(2n,k)$, so $v_n(0)=d_n$. Two insertions give a single update
$ v_(n+1)(k)= k^2 v_n(k)+(2k+1)v_n(k+1)+v_n(k+2). $
Here are the ten entries of three consecutive rows modulo $M$. Entries beyond column 9 are zero.

#align(center)[#set text(size:9pt)
#table(columns:11,inset:3.4pt,stroke:none,table.hline(),
[$n$],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],table.hline(),
[4],[12384],[3552],[8832],[1152],[2304],[9216],[6912],[6912],[0],[0],
[5],[12384],[10464],[1920],[14976],[2304],[2304],[6912],[6912],[0],[0],
[6],[12384],[10464],[1920],[8064],[2304],[16128],[6912],[6912],[0],[0],table.hline())]

Starting with the factorials and using the insertion recurrence gives row 4. Substitution in the displayed update takes row 4 to row 5, row 5 to row 6, and row 6 back to row 4. This verifies the first column for every $n>=4$ by induction.

Since $M=72 dot 288$ and $12384=43 dot 288$, all these differences are multiples of 288. The two earlier values are $d_2=4608$ and $d_3=541152$, also multiples of 288. Conversely $7d_3-822d_2=288$ forces every common divisor to divide 288.

For optimality of the stronger modulus, put $u=d_5-d_4=27887618304$ and $v=d_6-d_5=10585262082816$. Every modulus giving a constant difference for $n>=4$ divides both $u$ and $v$, hence also
$ -127246172u+335239v=20736. $
The three-row calculation gives the converse. Finally, summation gives
$ a_n equiv 6699+12384(n-4) mod 20736 quad (n>=4). $
Since 43 and 72 are coprime, a positive shift preserves this residue exactly when it is divisible by 72. No such shift works at index 3, because $d_3 equiv 2016 mod M$ differs from the later increment. This proves the exact onset and period. $square$

== Verification and sources
The accompanying Dafny file defines the sequence directly by the insertion recurrence. It proves the cutoff, each row transition, induction at arbitrary indices, both optimal moduli, and the least period and onset. The numerical ground equalities used to initialize the induction are proof obligations. They can also be reproduced from a separate first-block recurrence in the companion Python script.

The conjecture appears in #link("https://oeis.org/A249938")[OEIS A249938], with #link("https://oeis.org/A000670")[A000670] giving the ordered Bell numbers. A #link("https://www.trureturing.org/research/prov249938/")[separate formal proof] treats Provvedi’s prime-modulus period question. For prior work on modular periods of Fubini sequences see #link("https://cs.uwaterloo.ca/journals/JIS/VOL21/Asgari/asgari4.pdf")[Asgari and Jahangiri (2018)]. We claim no priority for the congruences reported here.
