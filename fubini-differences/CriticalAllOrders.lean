import Lean

namespace Fubini

-- k existing blocks, t remaining labels; order the finished blocks.
def fact : Nat → Int
  | 0 => 1
  | k+1 => (k+1 : Int) * fact k

def completions : Nat → Nat → Int → Int
  | 0, k, _ => fact k
  | t+1, k, x => (x+k) * completions t k x + completions t (k+1) x

def orderedBell (t : Nat) : Int := completions t 0 0

def difference (f : Nat → Int) : Nat → Nat → Int
  | 0, n => f n
  | r+1, n => difference f r (n+1) - difference f r n

def shifted (r n : Nat) (x : Int) : Int :=
  difference (fun j => completions (2*j) 0 x) r n

def evenDiff (r n : Nat) : Int :=
  difference (fun j => orderedBell (2*j)) r n

-- The two cases are proved together. The second is needed even for k=0.
private theorem translation (t : Nat) (x : Int) :
    (completions t 0 (x+1) = 2*completions t 0 x - x^t) ∧
    (∀ k : Nat, completions t (k+1) (x+1) =
      2*completions t (k+1) x - (k+1 : Int)*completions t k (x+1)) := by
  induction t with
  | zero =>
    constructor
    · rfl
    · intro k
      simp only [completions, fact]
      omega
  | succ t ih =>
    constructor
    · simp only [completions, Int.ofNat_zero, Int.add_zero, Nat.zero_add, ih.2 0,
        Int.zero_add, Int.one_mul, Int.pow_succ]
      rw [Int.add_mul, Int.one_mul, ih.1, Int.mul_sub, Int.mul_comm x (x^t)]
      simp only [Int.mul_left_comm x 2]
      omega
    · intro k
      simp only [completions, Int.ofNat_succ]
      rw [ih.2 (k+1), ih.2 k]
      simp only [Int.ofNat_succ, Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul,
        Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega

private theorem shifted_translation (r n : Nat) (x : Int) :
    shifted r n (x+1) = 2*shifted r n x - x^(2*n)*(x^2-1)^r := by
  induction r generalizing n with
  | zero => simpa [shifted, difference, Int.pow_zero, Int.mul_one] using (translation (2*n) x).1
  | succ r ih =>
    change shifted r (n+1) (x+1) - shifted r n (x+1) =
      2*(shifted r (n+1) x - shifted r n x) - _
    have he : x^(2*n+2) = x^(2*n)*x^2 := by
      rw [Int.pow_succ x (2*n+1), Int.pow_succ x (2*n), Int.pow_succ x 1, Int.pow_succ x 0, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [ih, ih, Nat.mul_succ, he, Int.pow_succ (x^2-1)]
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

-- The first B terms of the signed negative-exponential expansion.
def testSum (r n : Nat) : Nat → Int
  | 0 => 0
  | b+1 =>
    let j : Int := -((b : Int)+1)
    testSum r n b + 2^b * (j^(2*n)*(j^2-1)^r)

theorem finite_identity (r n b : Nat) :
    evenDiff r n + testSum r n b = 2^b * shifted r n (-(b : Int)) := by
  induction b with
  | zero => simp [testSum, evenDiff, shifted, orderedBell]
  | succ b ih =>
    let j : Int := -((b : Int)+1)
    have hj : j+1 = -(b : Int) := by dsimp [j]; omega
    have h := shifted_translation r n j
    rw [hj] at h
    calc
      _ = (evenDiff r n + testSum r n b) + 2^b*(j^(2*n)*(j^2-1)^r) := by
        simp only [testSum, j, Int.add_assoc]
      _ = 2^b*(shifted r n (-(b : Int)) + j^(2*n)*(j^2-1)^r) := by
        rw [ih, Int.mul_add]
      _ = 2^b*(2*shifted r n j) := by rw [h]; congr 1; omega
      _ = _ := by simp [j, Int.pow_succ, Int.mul_assoc]

theorem exact_test (r n b : Nat) :
    (2^b : Int) ∣ evenDiff r n ↔ (2^b : Int) ∣ testSum r n b := by
  have h := finite_identity r n b
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨shifted r n (-(b : Int))-k, ?_⟩
    rw [Int.mul_sub, ← hk]; omega
  · rintro ⟨k,hk⟩
    refine ⟨shifted r n (-(b : Int))-k, ?_⟩
    rw [Int.mul_sub, ← hk]; omega

theorem critical_all_orders (r L : Nat) :
    (2^(3*r+2+L) : Int) ∣ evenDiff r ((3*r+1)/2) ↔
    (2^(3*r+2+L) : Int) ∣ testSum r ((3*r+1)/2) (3*r+2+L) :=
  exact_test _ _ _

theorem third_order_exception :
    (2^18 : Int) ∣ evenDiff 3 5 ∧ ¬ (2^19 : Int) ∣ evenDiff 3 5 := by
  rw [exact_test 3 5 18, exact_test 3 5 19]
  decide

private theorem pow_add (a : Int) (m n : Nat) : a^(m+n) = a^m*a^n := by
  induction n with
  | zero => simp [Int.pow_zero, Int.mul_one]
  | succ n ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ a n, Int.mul_assoc]

private theorem pow_prod (a b : Int) (r : Nat) : (a*b)^r = a^r*b^r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Int.pow_succ, ih, Int.pow_succ a r, Int.pow_succ b r]; ac_rfl

private theorem triple_pow (a : Int) (r : Nat) : a^(3*r) = (a^3)^r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.mul_succ, pow_add, ih, Int.pow_succ (a^3)]

private def raw (x : Int) := x^3*(x^2-1)

private theorem eight_factor (x : Int) : raw x = 8*(raw x/8) := by
  have h (a : Int) : raw a = a*a*a*(a*a-1) := by
    simp only [raw, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have red : raw x % 8 = raw (x%8) % 8 := by
    simp only [h]
    conv =>
      lhs
      rw [Int.mul_emod, Int.mul_emod (x*x), Int.mul_emod x x, Int.sub_emod, Int.mul_emod x x]
    conv =>
      rhs
      rw [Int.mul_emod, Int.mul_emod ((x%8)*(x%8)), Int.mul_emod (x%8) (x%8),
        Int.sub_emod, Int.mul_emod (x%8) (x%8)]
    simp only [Int.emod_emod]
  have hz : raw (x%8) % 8 = 0 := by
    have : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  omega

-- Only b summands, irrespective of the difference order.
def compactSum (r : Nat) : Nat → Int
  | 0 => 0
  | b+1 =>
    let x : Int := -((b : Int)+1)
    compactSum r b + 2^b * (x*(raw x/8)^r)

private theorem scale_sum (r n k : Nat) (h : 2*n = 3*r+1) :
    testSum r n k = 8^r*compactSum r k := by
  induction k with
  | zero => simp [testSum, compactSum]
  | succ k ih =>
    let x : Int := -((k : Int)+1)
    have term : x^(2*n)*(x^2-1)^r = 8^r*(x*(raw x/8)^r) := by
      calc
        _ = x*((x^3)^r*(x^2-1)^r) := by rw [h, Int.pow_succ, triple_pow]; ac_rfl
        _ = x*(raw x)^r := by rw [raw, pow_prod]
        _ = _ := by
          conv =>
            lhs
            rw [eight_factor x, pow_prod]
          ac_rfl
    change testSum r n k + 2^k*(x^(2*n)*(x^2-1)^r) = 8^r*(_ + 2^k*(x*(raw x/8)^r))
    rw [ih, term, Int.mul_add]; ac_rfl

private theorem drop_tail (r b h : Nat) :
    ∃ q : Int, compactSum r (b+h) = compactSum r b + 2^b*q := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | succ h ih =>
    obtain ⟨q,hq⟩ := ih
    let x : Int := -(((b+h : Nat) : Int)+1)
    refine ⟨q+2^h*(x*(raw x/8)^r), ?_⟩
    rw [Nat.add_succ, compactSum, hq, pow_add, Int.mul_add]
    simp only [x, Int.mul_assoc, Int.add_assoc]

theorem critical_short_test (r L : Nat) (odd : r%2=1) :
    (2^(3*r+2+L) : Int) ∣ evenDiff r ((3*r+1)/2) ↔
    (2^(L+2) : Int) ∣ compactSum r (L+2) := by
  let b := L+2
  have hn : 2*((3*r+1)/2) = 3*r+1 := by omega
  have hs : (2 : Int)^(3*r+b) = 8^r*2^b := by
    rw [pow_add, triple_pow]; rfl
  have hp0 : ∀ s : Nat, (8 : Int)^s ≠ 0 := by
    intro s
    induction s with
    | zero => decide
    | succ s ih => rw [Int.pow_succ]; omega
  have hp := hp0 r
  rw [critical_all_orders, show 3*r+2+L=3*r+b by dsimp [b]; omega,
      scale_sum _ _ _ hn, hs]
  obtain ⟨q,hq⟩ := drop_tail r b (3*r)
  rw [Nat.add_comm b (3*r)] at hq
  change 8^r*2^b ∣ 8^r*compactSum r (3*r+b) ↔ 2^b ∣ compactSum r b
  rw [hq]
  constructor
  · rintro ⟨k,hk⟩
    rw [Int.mul_assoc] at hk
    have hc := Int.eq_of_mul_eq_mul_left hp hk
    exact ⟨k-q, by rw [Int.mul_sub]; omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+q, by simp only [hk, Int.mul_add, Int.mul_assoc]⟩

theorem order_35 :
    (2^117 : Int) ∣ evenDiff 35 53 ∧ ¬ (2^118 : Int) ∣ evenDiff 35 53 := by
  constructor
  · exact (critical_short_test 35 10 (by decide)).2 (by decide)
  · intro h
    have hh := (critical_short_test 35 11 (by decide)).1 h
    exact (by decide : ¬ (2^(11+2) : Int) ∣ compactSum 35 (11+2)) hh

private def weight (k : Nat) : Int := 2^k * (-((k : Int)+1))
private def base (k : Nat) : Int := raw (-((k : Int)+1))/8
private def component (r k : Nat) : Int := weight k * (base k)^r

private theorem comp_add (r h k : Nat) :
    component (r+h) k = component r k * (base k)^h := by
  simp only [component, pow_add, Int.mul_assoc]

private theorem comp_seed (k : Nat) (hk : k < 10) :
    component (5+64) k % 1024 = component 5 k % 1024 := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h <;> subst k <;> decide

private theorem comp_period (r k : Nat) (hr : 5 ≤ r) (hk : k < 10) :
    component (r+64) k % 1024 = component r k % 1024 := by
  have e : r+64 = (5+64)+(r-5) := by omega
  rw [e, comp_add (5+64)]
  conv =>
    rhs
    rw [show r = 5+(r-5) by omega, comp_add 5]
  rw [Int.mul_emod, comp_seed k hk, ← Int.mul_emod]

private theorem sum_succ (r k : Nat) :
    compactSum r (k+1) = compactSum r k + component r k := by
  simp only [compactSum, component, weight, base, Int.mul_assoc]

private theorem sum_period (r k : Nat) (hr : 5 ≤ r) (hk : k ≤ 10) :
    compactSum (r+64) k % 1024 = compactSum r k % 1024 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sum_succ]
    rw [Int.add_emod, ih (by omega), comp_period r k hr (by omega), ← Int.add_emod]

private theorem sample (i : Fin 32) :
    (compactSum (5+2*i.val) 10 % 1024 = 0) ↔ (5+2*i.val)%32=3 := by
  have all : ∀ j : Fin 32, (compactSum (5+2*j.val) 10 % 1024 = 0) ↔
      (5+2*j.val)%32=3 := by decide
  exact all i

private theorem mod_eight (r : Nat) (odd : r%2=1) (hr : 5 ≤ r) :
    compactSum r 10 % 1024 = 0 ↔ r%32=3 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    if hsmall : r < 69 then
      let i : Fin 32 := ⟨(r-5)/2, by omega⟩
      have he : 5+2*i.val = r := by dsimp [i]; omega
      simpa only [he] using sample i
    else
      have he : r-64+64=r := by omega
      have hp := sum_period (r-64) 10 (by omega) (by decide)
      rw [he] at hp
      rw [hp, ih (r-64) (by omega) (by omega) (by omega)]
      omega

-- Complete classification at eight extra bits; the small exception is explicit.
theorem eight_extra_iff (r : Nat) (odd : r%2=1) :
    (2^(3*r+2+8) : Int) ∣ evenDiff r ((3*r+1)/2) ↔ r%32=3 ∧ r≠3 := by
  rw [critical_short_test r 8 odd]
  change 1024 ∣ compactSum r 10 ↔ _
  if hr : 5 ≤ r then
    have hm : 1024 ∣ compactSum r 10 ↔ compactSum r 10 % 1024 = 0 :=
      ⟨Int.emod_eq_zero_of_dvd, Int.dvd_of_emod_eq_zero⟩
    rw [hm, mod_eight r odd hr]
    omega
  else
    have cases : r=1 ∨ r=3 := by omega
    rcases cases with h|h <;> subst r <;> decide

end Fubini

#print axioms Fubini.critical_all_orders
#print axioms Fubini.third_order_exception
#print axioms Fubini.critical_short_test
#print axioms Fubini.order_35
#print axioms Fubini.eight_extra_iff
