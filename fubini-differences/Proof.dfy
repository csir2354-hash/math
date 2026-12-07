// Dafny 4.11.0. All indices and all divisibility witnesses are unbounded.
const M: int := 20736

function Fact(k: nat): int {
  if k == 0 then 1 else k * Fact(k-1)
}

// Complete a set partition by inserting t new labels into k existing
// blocks or new blocks, then order all the blocks.
function H(t: nat, k: nat): int
  decreases t
{
  if t == 0 then Fact(k) else k * H(t-1,k) + H(t-1,k+1)
}

function A(n: nat): int { H(2*n,0) }
function Diff(n: nat, k: nat): int { H(2*n+2,k) - H(2*n,k) }

lemma TwoSteps(t: nat, k: nat)
  ensures H(t+2,k) == k*k*H(t,k) + (2*k+1)*H(t,k+1) + H(t,k+2)
{
  assert H(t+2,k) == k*H(t+1,k) + H(t+1,k+1);
  assert H(t+1,k) == k*H(t,k) + H(t,k+1);
  assert H(t+1,k+1) == (k+1)*H(t,k+1) + H(t,k+2);
}

lemma SubtractRows(a:int,b:int,x:int,y:int,z:int,u:int,v:int,w:int)
  ensures (a*x+b*y+z)-(a*u+b*v+w) == a*(x-u)+b*(y-v)+(z-w)
{}

lemma DifferenceStep(n: nat, k: nat)
  ensures Diff(n+1,k) == k*k*Diff(n,k) + (2*k+1)*Diff(n,k+1) + Diff(n,k+2)
{
  TwoSteps(2*n,k);
  TwoSteps(2*n+2,k);
  SubtractRows(k*k,2*k+1,H(2*n+2,k),H(2*n+2,k+1),H(2*n+2,k+2),
               H(2*n,k),H(2*n,k+1),H(2*n,k+2));
}

lemma FactorialTail(k: nat)
  requires k >= 10
  ensures Fact(k) % M == 0
{
  if k == 10 {
    assert Fact(2) == 2;
    assert Fact(4) == 24;
    assert Fact(6) == 720;
    assert Fact(8) == 40320;
    assert Fact(10) == 3628800;
  } else {
    FactorialTail(k-1);
    assert Fact(k) == M * (k*(Fact(k-1)/M));
  }
}

lemma Tail(t: nat, k: nat)
  requires k >= 10
  ensures H(t,k) % M == 0
  decreases t
{
  if t == 0 { FactorialTail(k); }
  else {
    Tail(t-1,k);
    Tail(t-1,k+1);
    assert H(t,k) == M * (k*(H(t-1,k)/M) + H(t-1,k+1)/M);
  }
}

function Row(phase: nat): seq<int> {
  if phase == 0 then [12384,3552,8832,1152,2304,9216,6912,6912,0,0]
  else if phase == 1 then [12384,10464,1920,14976,2304,2304,6912,6912,0,0]
  else [12384,10464,1920,8064,2304,16128,6912,6912,0,0]
}

function Entry(phase: nat, k: nat): int {
  if k < 10 then Row(phase)[k] else 0
}

lemma RowStep(phase: nat, k: nat)
  requires phase < 3 && k < 10
  ensures (k*k*Entry(phase,k) + (2*k+1)*Entry(phase,k+1) + Entry(phase,k+2)) % M
          == Entry((phase+1)%3,k)
{
  if phase == 0 { RowCase0(k); } else if phase == 1 { RowCase1(k); } else { RowCase2(k); }
}

lemma LinearResidues(u:int,v:int,a:int,b:int,c:int)
  ensures (u*a+v*b+c)%M == (u*(a%M)+v*(b%M)+c%M)%M
{
  var q := u*(a/M)+v*(b/M)+c/M;
  var r := u*(a%M)+v*(b%M)+c%M;
  assert u*a+v*b+c == M*q+r;
}

lemma {:isolate_assertions} StartingRow(k: nat)
  requires k<10
  ensures Diff(4,k)%M == Entry(0,k)
{
  SmallValues();
  if k==0 {} else if k==1 {} else if k==2 {} else if k==3 {}
  else if k==4 {} else if k==5 {} else if k==6 {} else if k==7 {}
  else if k==8 {} else {}
}

lemma {:isolate_assertions} Invariant(n: nat, k: nat)
  requires n >= 4
  ensures Diff(n,k) % M == Entry((n-4)%3,k)
  decreases n
{
  if k >= 10 {
    Tail(2*n,k); Tail(2*n+2,k);
    assert Diff(n,k)%M == 0;
    assert Entry((n-4)%3,k)==0;
  } else if n == 4 {
    StartingRow(k);
  } else {
    var p := (n-5)%3;
    Invariant(n-1,k); Invariant(n-1,k+1); Invariant(n-1,k+2);
    var a,b,c := Diff(n-1,k), Diff(n-1,k+1), Diff(n-1,k+2);
    assert a%M == Entry(p,k) && b%M == Entry(p,k+1) && c%M == Entry(p,k+2);
    calc {
      Diff(n,k)%M;
      == { DifferenceStep(n-1,k); } (k*k*a+(2*k+1)*b+c)%M;
      == { LinearResidues(k*k,2*k+1,a,b,c); } (k*k*(a%M)+(2*k+1)*(b%M)+c%M)%M;
      == (k*k*Entry(p,k)+(2*k+1)*Entry(p,k+1)+Entry(p,k+2))%M;
      == { RowStep(p,k); } Entry((p+1)%3,k);
      == { assert (p+1)%3 == (n-4)%3; } Entry((n-4)%3,k);
    }
  }
}

lemma Residue(n: nat)
  requires n >= 4
  ensures (A(n+1)-A(n)) % M == 12384
{
  Invariant(n,0);
}

function Delta(n: nat): int { A(n+1)-A(n) }
ghost predicate Div(m: int, x: int) { exists t: int :: x == m*t }

lemma CommonMultiple(n: nat, m: int)
  requires n >= 2 && Div(m,288)
  ensures Div(m,Delta(n))
{
  var t :| 288 == m*t;
  if n < 4 { SmallValues(); } else { Residue(n); }
  if n == 2 { assert Delta(n) == m*(16*t); }
  else if n == 3 { assert Delta(n) == m*(1879*t); }
  else {
    var q := Delta(n)/M;
    assert Delta(n) == M*q+12384;
    LiftDivisor(m,t,q);
    assert Delta(n) == m*(t*(72*q+43));
  }
}

lemma LiftDivisor(m:int,t:int,q:int)
  requires 288 == m*t
  ensures M*q+12384 == m*(t*(72*q+43))
{
  assert m*(t*(72*q+43)) == (m*t)*(72*q+43);
}

lemma SharpCommonDivisor(m: int)
  requires m > 0
  ensures (forall n: nat :: n >= 2 ==> Div(m,Delta(n))) <==> Div(m,288)
{
  if (forall n: nat :: n >= 2 ==> Div(m,Delta(n))) {
    SmallValues();
    assert Div(m,Delta(2)) && Div(m,Delta(3));
    var u :| 4608 == m*u;
    var v :| 541152 == m*v;
    assert 288 == m*(7*v-822*u);
  }
  if Div(m,288) {
    forall n: nat | n >= 2 ensures Div(m,Delta(n)) { CommonMultiple(n,m); }
  }
}

lemma SharpConstantModulus(m: int)
  requires m > 0
  ensures (forall n: nat :: n >= 4 ==> Div(m,Delta(n)-Delta(4))) <==> Div(m,M)
{
  if (forall n: nat :: n >= 4 ==> Div(m,Delta(n)-Delta(4))) {
    SmallValues();
    assert Div(m,Delta(5)-Delta(4)) && Div(m,Delta(6)-Delta(4));
    var u :| Delta(5)-Delta(4) == m*u;
    var v :| Delta(6)-Delta(4) == m*v;
    assert M == m*(-127246172*u+335239*(v-u));
  }
  if Div(m,M) {
    var t :| M == m*t;
    forall n: nat | n >= 4 ensures Div(m,Delta(n)-Delta(4)) {
      Residue(n); Residue(4);
      assert Delta(n)-Delta(4) == m*(t*(Delta(n)/M-Delta(4)/M));
    }
  }
}

lemma Affine(n: nat)
  requires n >= 4
  ensures (A(n) - 6699 - 12384*(n-4)) % M == 0
  decreases n
{
  if n == 4 { SmallValues(); }
  else { Affine(n-1); Residue(n-1); }
}

lemma {:isolate_assertions} PeriodTest(n: nat, h: nat)
  requires n >= 4
  ensures ((A(n+h)-A(n))%M == 0) <==> h%72 == 0
{
  Affine(n); Affine(n+h);
  assert (A(n+h)-A(n))%M == (12384*h)%M;
  if (12384*h)%M == 0 {
    var q := (12384*h)/M;
    assert 12384*h == M*q; assert 43*h == 72*q;
    assert h == 72*(3*h-5*q);
  } else if h%72==0 { assert 12384*h == M*(43*(h/72)); }
}

lemma OnsetIsSharp(h: nat)
  requires h > 0 && h%72 == 0
  ensures (A(3+h)-A(3))%M != 0
{
  SmallValues(); Affine(3+h);
}

lemma PointwiseCounterexample()
  ensures Delta(2)%512 == 0 && 288%512 != 0
{
  SmallValues();
}

lemma RowCase0(k: nat)
  requires k < 10
  ensures (k*k*Entry(0,k)+(2*k+1)*Entry(0,k+1)+Entry(0,k+2))%M == Entry(1,k)
{
  if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else if k == 4 {} else if k == 5 {} else if k == 6 {} else if k == 7 {} else if k == 8 {} else {}
}

lemma RowCase1(k: nat)
  requires k < 10
  ensures (k*k*Entry(1,k)+(2*k+1)*Entry(1,k+1)+Entry(1,k+2))%M == Entry(2,k)
{
  if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else if k == 4 {} else if k == 5 {} else if k == 6 {} else if k == 7 {} else if k == 8 {} else {}
}

lemma RowCase2(k: nat)
  requires k < 10
  ensures (k*k*Entry(2,k)+(2*k+1)*Entry(2,k+1)+Entry(2,k+2))%M == Entry(0,k)
{
  if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else if k == 4 {} else if k == 5 {} else if k == 6 {} else if k == 7 {} else if k == 8 {} else {}
}

lemma SmallValues()
  ensures A(4) == 545835 && A(3) == 4683
  ensures Diff(4,0) == 101701728
  ensures Diff(4,1) == 1615545312
  ensures Diff(4,2) == 26373774720
  ensures Diff(4,3) == 444498846336
  ensures Diff(4,4) == 7760026356480
  ensures Diff(4,5) == 140646375740160
  ensures Diff(4,6) == 2650091891005440
  ensures Diff(4,7) == 51946594982553600
  ensures Diff(4,8) == 1059478669725880320
  ensures Diff(4,9) == 22479234718129459200
  ensures Delta(2) == 4608
  ensures Delta(3) == 541152
  ensures Delta(4) == 101701728
  ensures Delta(5) == 27989320032
  ensures Delta(6) == 10613251402848
{
  assert Fact(0) == 1;
  assert Fact(1) == 1;
  assert Fact(2) == 2;
  assert Fact(3) == 6;
  assert Fact(4) == 24;
  assert Fact(5) == 120;
  assert Fact(6) == 720;
  assert Fact(7) == 5040;
  assert Fact(8) == 40320;
  assert Fact(9) == 362880;
  assert Fact(10) == 3628800;
  assert Fact(11) == 39916800;
  assert Fact(12) == 479001600;
  assert Fact(13) == 6227020800;
  assert Fact(14) == 87178291200;
  assert Fact(15) == 1307674368000;
  assert Fact(16) == 20922789888000;
  assert Fact(17) == 355687428096000;
  assert Fact(18) == 6402373705728000;
  assert Fact(19) == 121645100408832000;
  assert H(1,0) == 1;
  assert H(1,1) == 3;
  assert H(1,2) == 10;
  assert H(1,3) == 42;
  assert H(1,4) == 216;
  assert H(1,5) == 1320;
  assert H(1,6) == 9360;
  assert H(1,7) == 75600;
  assert H(1,8) == 685440;
  assert H(1,9) == 6894720;
  assert H(1,10) == 76204800;
  assert H(1,11) == 918086400;
  assert H(1,12) == 11975040000;
  assert H(1,13) == 168129561600;
  assert H(1,14) == 2528170444800;
  assert H(1,15) == 40537905408000;
  assert H(1,16) == 690452066304000;
  assert H(1,17) == 12449059983360000;
  assert H(1,18) == 236887827111936000;
  assert H(2,0) == 3;
  assert H(2,1) == 13;
  assert H(2,2) == 62;
  assert H(2,3) == 342;
  assert H(2,4) == 2184;
  assert H(2,5) == 15960;
  assert H(2,6) == 131760;
  assert H(2,7) == 1214640;
  assert H(2,8) == 12378240;
  assert H(2,9) == 138257280;
  assert H(2,10) == 1680134400;
  assert H(2,11) == 22073990400;
  assert H(2,12) == 311830041600;
  assert H(2,13) == 4713854745600;
  assert H(2,14) == 75932291635200;
  assert H(2,15) == 1298520647424000;
  assert H(2,16) == 23496293044224000;
  assert H(2,17) == 448521846829056000;
  assert H(3,0) == 13;
  assert H(3,1) == 75;
  assert H(3,2) == 466;
  assert H(3,3) == 3210;
  assert H(3,4) == 24696;
  assert H(3,5) == 211560;
  assert H(3,6) == 2005200;
  assert H(3,7) == 20880720;
  assert H(3,8) == 237283200;
  assert H(3,9) == 2924449920;
  assert H(3,10) == 38875334400;
  assert H(3,11) == 554643936000;
  assert H(3,12) == 8455815244800;
  assert H(3,13) == 137212403328000;
  assert H(3,14) == 2361572730316800;
  assert H(3,15) == 42974102755584000;
  assert H(3,16) == 824462535536640000;
  assert H(4,0) == 75;
  assert H(4,1) == 541;
  assert H(4,2) == 4142;
  assert H(4,3) == 34326;
  assert H(4,4) == 310344;
  assert H(4,5) == 3063000;
  assert H(4,6) == 32911920;
  assert H(4,7) == 383448240;
  assert H(4,8) == 4822715520;
  assert H(4,9) == 65195383680;
  assert H(4,10) == 943397280000;
  assert H(4,11) == 14556898540800;
  assert H(4,12) == 238682186265600;
  assert H(4,13) == 4145333973580800;
  assert H(4,14) == 76036120980019200;
  assert H(4,15) == 1469074076870400000;
  assert H(5,0) == 541;
  assert H(5,1) == 4683;
  assert H(5,2) == 42610;
  assert H(5,3) == 413322;
  assert H(5,4) == 4304376;
  assert H(5,5) == 48226920;
  assert H(5,6) == 580919760;
  assert H(5,7) == 7506853200;
  assert H(5,8) == 103777107840;
  assert H(5,9) == 1530155733120;
  assert H(5,10) == 23990871340800;
  assert H(5,11) == 398808070214400;
  assert H(5,12) == 7009520208768000;
  assert H(5,13) == 129925462636569600;
  assert H(5,14) == 2533579770590668800;
  assert H(6,0) == 4683;
  assert H(6,1) == 47293;
  assert H(6,2) == 498542;
  assert H(6,3) == 5544342;
  assert H(6,4) == 65444424;
  assert H(6,5) == 822054360;
  assert H(6,6) == 10992371760;
  assert H(6,7) == 156325080240;
  assert H(6,8) == 2360372595840;
  assert H(6,9) == 37762272938880;
  assert H(6,10) == 638716783622400;
  assert H(6,11) == 11396408981126400;
  assert H(6,12) == 214039705141785600;
  assert H(6,13) == 4222610784866073600;
  assert H(7,0) == 47293;
  assert H(7,1) == 545835;
  assert H(7,2) == 6541426;
  assert H(7,3) == 82077450;
  assert H(7,4) == 1083832056;
  assert H(7,5) == 15102643560;
  assert H(7,6) == 222279310800;
  assert H(7,7) == 3454648157520;
  assert H(7,8) == 56645253705600;
  assert H(7,9) == 978577240072320;
  assert H(7,10) == 17783576817350400;
  assert H(7,11) == 339400203934176000;
  assert H(7,12) == 6791087246567500800;
  assert H(8,0) == 545835;
  assert H(8,1) == 7087261;
  assert H(8,2) == 95160302;
  assert H(8,3) == 1330064406;
  assert H(8,4) == 19437971784;
  assert H(8,5) == 297792528600;
  assert H(8,6) == 4788324022320;
  assert H(8,7) == 80827790808240;
  assert H(8,8) == 1431739269717120;
  assert H(8,9) == 26590771978001280;
  assert H(8,10) == 517235972107680000;
  assert H(8,11) == 10524489489843436800;
  assert H(9,0) == 7087261;
  assert H(9,1) == 102247563;
  assert H(9,2) == 1520385010;
  assert H(9,3) == 23428165002;
  assert H(9,4) == 375544415736;
  assert H(9,5) == 6277286665320;
  assert H(9,6) == 109557734942160;
  assert H(9,7) == 1997533805374800;
  assert H(9,8) == 38044686135738240;
  assert H(9,9) == 756552919909691520;
  assert H(9,10) == 15696849210920236800;
  assert H(10,0) == 102247563;
  assert H(10,1) == 1622632573;
  assert H(10,2) == 26468935022;
  assert H(10,3) == 445828910742;
  assert H(10,4) == 7779464328264;
  assert H(10,5) == 140944168268760;
  assert H(10,6) == 2654880215027760;
  assert H(10,7) == 52027422773361840;
  assert H(10,8) == 1060910408995597440;
  assert H(10,9) == 22505825490107460480;
  assert H(11,0) == 1622632573;
  assert H(11,1) == 28091567595;
  assert H(11,2) == 498766780786;
  assert H(11,3) == 9116951060490;
  assert H(11,4) == 172062025581816;
  assert H(11,5) == 3359601056371560;
  assert H(11,6) == 67956704063528400;
  assert H(11,7) == 1425102368409130320;
  assert H(11,8) == 30993108762072240000;
  assert H(12,0) == 28091567595;
  assert H(12,1) == 526858348381;
  assert H(12,2) == 10114484622062;
  assert H(12,3) == 199412878763286;
  assert H(12,4) == 4047849158698824;
  assert H(12,5) == 84754709345386200;
  assert H(12,6) == 1832842592790300720;
  assert H(12,7) == 40968825340936152240;
  assert H(13,0) == 526858348381;
  assert H(13,1) == 10641342970443;
  assert H(13,2) == 219641848007410;
  assert H(13,3) == 4646087794988682;
  assert H(13,4) == 100946105980181496;
  assert H(13,5) == 2256616139517231720;
  assert H(13,6) == 51965880897677956560;
  assert H(14,0) == 10641342970443;
  assert H(14,1) == 230283190977853;
  assert H(14,2) == 5085371491003502;
  assert H(14,3) == 114884369365147542;
  assert H(14,4) == 2660400563437957704;
  assert H(14,5) == 63248961595264115160;
}
