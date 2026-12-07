import Lean

/-! Factorial subtraction with an arbitrary set of allowed indices.
OEIS A014587 is the instance where every index is allowed.
We study the binary normal-play outcome, including arbitrary finite preperiods. -/
namespace FactorialGame

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

private theorem positive (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by omega) ih

private theorem step (k : Nat) : fac k ≤ fac (k+1) := by
  simp [fac, Nat.succ_mul]

private theorem mono {i j : Nat} (h : i ≤ j) : fac i ≤ fac j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    rw [e]; exact Nat.le_refl _
  | succ j ih =>
    if e : i=j+1 then subst i; exact Nat.le_refl _
    else exact Nat.le_trans (ih (by omega)) (step j)

private theorem index_le (k : Nat) : k ≤ fac k := by
  cases k with
  | zero => omega
  | succ k =>
    have h := Nat.mul_le_mul_left (k+1) (positive k)
    simpa [fac] using h

private theorem separation {i j : Nat} (hi : 2 ≤ fac i) (hij : fac i < fac j) :
    3*fac i ≤ fac j := by
  have h : i < j := by
    apply Classical.byContradiction; intro hn; have := mono (i:=j) (j:=i) (by omega); omega
  have h2 : 2 ≤ i := by
    by_cases a : i=0
    · subst i; contradiction
    · by_cases b : i=1
      · subst i; contradiction
      · omega
  exact Nat.le_trans (Nat.mul_le_mul_right (fac i) (show 3 ≤ i+1 by omega))
    (mono (i:=i+1) (j:=j) (by omega))

private theorem period_divides_move {p k : Nat} (hp : 0<p) (hk : p≤k) : p ∣ fac k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : p=k+1
    · subst p; exact ⟨fac k,rfl⟩
    · obtain ⟨q,hq⟩ := ih (by omega)
      exact ⟨(k+1)*q, by rw [fac,hq]; ac_rfl⟩

-- Zero is losing; otherwise every legal move must lead to a winning position.
def Losing (A : Nat → Prop) (n : Nat) : Prop :=
  ∀ k, A k → (h : fac k ≤ n) → ¬ Losing A (n-fac k)
termination_by n
decreasing_by have := positive k; omega

private theorem rule (A : Nat → Prop) (n : Nat) :
    Losing A n ↔ ∀ k, A k → fac k ≤ n → ¬ Losing A (n-fac k) := by
  rw [Losing]

def Bounded (A : Nat → Prop) := ∃ B : Nat, ∀ k, A k → fac k ≤ B
def PeriodicTail (P : Nat → Prop) :=
  ∃ N p : Nat, 0<p ∧ ∀ n, N≤n → (P n ↔ P (n+p))

private theorem gap (N : Nat) (hn : 0<N) :
    ∃ x, N≤x ∧ x≤3*N ∧ ∀ k, fac k≤x → N≤x-fac k := by
  by_cases h : ∃ k, N<fac k ∧ fac k≤2*N
  · obtain ⟨i,hi,hi'⟩ := h
    refine ⟨3*N,by omega,by omega,?_⟩
    intro j hj
    by_cases u : fac j≤2*N
    · omega
    · have := separation (i:=i) (j:=j) (by omega) (by omega)
      omega
  · refine ⟨2*N,by omega,by omega,?_⟩
    intro k hk
    have : ¬ N < fac k := fun hn' => h ⟨k,hn',hk⟩
    omega

theorem losing_in_triple_interval (A : Nat → Prop) (N : Nat) (hn : 0<N) :
    ∃ l, N≤l ∧ l≤3*N ∧ Losing A l := by
  obtain ⟨x,hx,hx',all⟩ := gap N hn
  by_cases hl : Losing A x
  · exact ⟨x,hx,hx',hl⟩
  · apply Classical.byContradiction
    intro no
    apply hl
    apply (rule A x).2
    intro k _ hk bad
    exact no ⟨x-fac k,all k hk,by omega,bad⟩

private theorem blocked {A : Nat → Prop} {l k : Nat} (hl : Losing A l) (hk : A k) :
    ¬ Losing A (l+fac k) := by
  intro h
  have u := (rule A _).1 h k hk (by omega)
  exact u (by simpa using hl)

-- A bounded interval containing an actual failed shift, for every allowed
-- factorial divisible by the proposed period.
theorem interruption {A : Nat → Prop} {N p k : Nat}
    (hn : 0<N) (ha : A k) (hd : p ∣ fac k) :
    ∃ n, N≤n ∧ n+p≤3*N+fac k ∧ ¬ (Losing A n ↔ Losing A (n+p)) := by
  obtain ⟨l,hlo,hhi,hl⟩ := losing_in_triple_interval A N hn
  obtain ⟨q,hq⟩ := hd
  apply Classical.byContradiction
  intro no
  have chain (t : Nat) (ht : t≤q) : Losing A (l+p*t) := by
    induction t with
    | zero => simpa using hl
    | succ t ih =>
      have prev := ih (by omega)
      have bound := Nat.mul_le_mul_left p ht
      rw [Nat.mul_succ] at bound
      have e : Losing A (l+p*t) ↔ Losing A (l+p*t+p) := by
        apply Classical.byContradiction; intro ne
        exact no ⟨l+p*t,by omega,by omega,ne⟩
      simpa only [Nat.mul_succ,Nat.add_assoc] using e.mp prev
  have last := chain q (Nat.le_refl _)
  rw [← hq] at last
  exact blocked hl ha last

private theorem periodic_implies_bounded (A : Nat → Prop) (per : PeriodicTail (Losing A)) :
    Bounded A := by
  obtain ⟨N,p,hp,h⟩ := per
  refine ⟨fac p,?_⟩
  intro k ha
  by_cases hk : k≤p
  · exact mono hk
  · obtain ⟨n,hn,_,bad⟩ := interruption (N:=N+1) (p:=p)
        (by omega) ha (period_divides_move hp (by omega))
    exact False.elim (bad (h n (by omega)))

private def Cofinal (S : Nat → Prop) := ∀ N, ∃ i, N≤i ∧ S i

private theorem homogeneous (P : Nat → Nat → Prop) (b : Nat) :
    ∃ S : Nat → Prop, Cofinal S ∧ ∀ i j, S i → S j →
      ∀ k, k<b → (P i k ↔ P j k) := by
  induction b with
  | zero => exact ⟨fun _ => True,fun n => ⟨n,by omega, trivial⟩,by intros; omega⟩
  | succ b ih =>
    obtain ⟨S,co,agree⟩ := ih
    by_cases yes : Cofinal (fun i => S i ∧ P i b)
    · refine ⟨_,yes,?_⟩
      intro i j hi hj k hk
      by_cases e : k=b
      · subst k; exact ⟨fun _ => hj.2,fun _ => hi.2⟩
      · exact agree i j hi.1 hj.1 k (by omega)
    · have tail : ∃ N, ∀ i, N≤i → S i → ¬ P i b := by
        apply Classical.byContradiction
        intro no
        apply yes
        intro N
        apply Classical.byContradiction; intro noHit
        exact no ⟨N,fun i hi si pi => noHit ⟨i,hi,si,pi⟩⟩
      obtain ⟨N,nt⟩ := tail
      refine ⟨fun i => S i ∧ ¬P i b,?_,?_⟩
      · intro x
        obtain ⟨i,hi,si⟩ := co (N+x)
        exact ⟨i,by omega,si,nt i (by omega) si⟩
      · intro i j hi hj k hk
        by_cases e : k=b
        · subst k; exact ⟨fun p => False.elim (hi.2 p),fun p => False.elim (hj.2 p)⟩
        · exact agree i j hi.1 hj.1 k (by omega)

private theorem bounded_implies_periodic (A : Nat → Prop) (bd : Bounded A) :
    PeriodicTail (Losing A) := by
  obtain ⟨B,hB⟩ := bd
  obtain ⟨S,co,agree⟩ := homogeneous (fun i k => Losing A (i+k)) B
  obtain ⟨i,_,hi⟩ := co 0
  obtain ⟨j,hj,sj⟩ := co (i+1)
  have eqall (t : Nat) : Losing A (i+t) ↔ Losing A (j+t) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases h : t<B
      · exact agree i j hi sj t h
      · rw [rule A (i+t), rule A (j+t)]
        constructor <;> intro H k ak _ opt
        · have m := hB k ak
          have e := ih (t-fac k) (by have := positive k; omega)
          rw [← show i+t-fac k=i+(t-fac k) by omega,
              ← show j+t-fac k=j+(t-fac k) by omega] at e
          exact H k ak (by omega) (e.mpr opt)
        · have m := hB k ak
          have e := ih (t-fac k) (by have := positive k; omega)
          rw [← show i+t-fac k=i+(t-fac k) by omega,
              ← show j+t-fac k=j+(t-fac k) by omega] at e
          exact H k ak (by omega) (e.mp opt)
  refine ⟨i,j-i,by omega,?_⟩
  intro n hn
  have h := eqall (n-i)
  rwa [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega] at h

theorem outcome_periodic_iff (A : Nat → Prop) :
    PeriodicTail (Losing A) ↔ Bounded A :=
  ⟨periodic_implies_bounded A,bounded_implies_periodic A⟩

theorem factorial_game_aperiodic : ¬ PeriodicTail (Losing (fun _ => True)) := by
  intro h
  obtain ⟨B,hB⟩ := (outcome_periodic_iff _).mp h
  have := hB (B+1) trivial
  have := index_le (B+1)
  omega

-- Sprague-Grundy values via the minimum excluded option value.
private def gapFrom (xs : List Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | h+1 => if a ∈ xs then gapFrom xs (a+1) h else a

private def total : List Nat → Nat
  | [] => 0
  | b::xs => b+total xs

private theorem mem_le_sum {xs : List Nat} {a : Nat} (ha : a ∈ xs) : a≤(total xs) := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with h|h
    · subst b; simp [total]
    · have := ih h; simp only [total]; omega

private theorem gap_absent (xs : List Nat) (a h : Nat) (top : (total xs)<a+h) :
    gapFrom xs a h ∉ xs := by
  induction h generalizing a with
  | zero => intro hit; have := mem_le_sum hit; simp [gapFrom] at this; omega
  | succ h ih =>
    simp only [gapFrom]
    split
    · exact ih _ (by omega)
    · assumption

private theorem gap_covers (xs : List Nat) (a h b : Nat)
    (lo : a≤b) (hi : b<gapFrom xs a h) : b ∈ xs := by
  induction h generalizing a with
  | zero => change b<a at hi; omega
  | succ h ih =>
    simp only [gapFrom] at hi
    split at hi
    next hit =>
      by_cases e : b=a
      · simpa only [e] using hit
      · exact ih (a+1) (by omega) hi
    next => omega

def mex (xs : List Nat) : Nat := gapFrom xs 0 ((total xs)+1)

theorem mex_spec (xs : List Nat) : mex xs ∉ xs ∧ ∀ j, j<mex xs → j∈xs :=
  ⟨gap_absent xs 0 _ (by omega),fun j h => gap_covers xs 0 _ j (by omega) h⟩

def grundy (A : Nat → Bool) (n : Nat) : Nat :=
  mex ((List.range (n+1)).filterMap (fun k =>
    if A k then
      if _h : fac k ≤ n then some (grundy A (n-fac k)) else none
    else none))
termination_by n
decreasing_by have := positive k; omega

private def options (A : Nat → Bool) (n : Nat) : List Nat :=
  (List.range (n+1)).filterMap (fun k =>
    if A k then if fac k≤n then some (grundy A (n-fac k)) else none else none)

private theorem grundy_eq (A : Nat → Bool) (n : Nat) :
    grundy A n = mex (options A n) := by rw [grundy]; rfl

private theorem option_iff (A : Nat → Bool) (n v : Nat) :
    v∈options A n ↔ ∃ k, A k=true ∧ fac k≤n ∧ grundy A (n-fac k)=v := by
  simp only [options,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨k,_,h⟩
    by_cases ha : A k=true <;> by_cases hf : fac k≤n <;> simp [ha,hf] at h
    exact ⟨k,ha,hf,h⟩
  · rintro ⟨k,ha,hf,h⟩
    exact ⟨k,by have := index_le k; omega,by simp [ha,hf,h]⟩

theorem zero_iff_losing (A : Nat → Bool) (n : Nat) :
    grundy A n = 0 ↔ Losing (fun k => A k=true) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [grundy_eq,rule]
    have spec := mex_spec (options A n)
    constructor
    · intro hz k hk hf lose
      have hg := (ih (n-fac k) (by have := positive k; omega)).mpr lose
      exact spec.1 ((option_iff A n _).mpr ⟨k,hk,hf,hg.trans hz.symm⟩)
    · intro H
      apply Classical.byContradiction; intro hn
      obtain ⟨k,hk,hf,hg⟩ := (option_iff A n 0).mp (spec.2 0 (by omega))
      exact H k hk hf ((ih _ (by have := positive k; omega)).mp hg)

-- For any length-p proposed repeat, a mismatch already occurs among
-- the first k! - p + 1 comparison indices after *any* starting index.
theorem grundy_interruption (A : Nat → Bool) (n p k : Nat)
    (ha : A k=true) (hd : p ∣ fac k) :
    ∃ i, n≤i ∧ i+p≤n+fac k ∧ grundy A i ≠ grundy A (i+p) := by
  obtain ⟨q,hq⟩ := hd
  apply Classical.byContradiction
  intro no
  have chain (t : Nat) (ht : t≤q) : grundy A n = grundy A (n+p*t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a := ih (by omega)
      have b := Nat.mul_le_mul_left p ht
      rw [Nat.mul_succ] at b
      have e : grundy A (n+p*t) = grundy A (n+p*t+p) := by
        apply Classical.byContradiction; intro ne
        exact no ⟨_,by omega,by omega,ne⟩
      simpa only [Nat.mul_succ,Nat.add_assoc] using a.trans e
  have same := chain q (Nat.le_refl _)
  rw [←hq] at same
  have hmem : grundy A n ∈ options A (n+fac k) :=
    (option_iff _ _ _).mpr ⟨k,ha,by omega,by simp⟩
  rw [same,grundy_eq A (n+fac k)] at hmem
  exact (mex_spec _).1 hmem

theorem all_moves_grundy_witness (n p : Nat) (hp : 0<p) :
    ∃ i, n≤i ∧ i+p≤n+fac p ∧
      grundy (fun _ => true) i ≠ grundy (fun _ => true) (i+p) :=
  grundy_interruption _ n p p rfl (period_divides_move hp (Nat.le_refl _))

private theorem cover_length (xs : List Nat) (m : Nat)
    (all : ∀ j, j<m → j∈xs) : m≤xs.length := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    have hm := all m (by omega)
    have h := ih (xs.erase m) (fun j hj => (List.mem_erase_of_ne (by omega)).2 (all j (by omega)))
    rw [List.length_erase_of_mem hm] at h
    cases xs with
    | nil => simp at hm
    | cons x xs => simp at h ⊢; omega

private theorem nim_bound (A : Nat → Bool) (n B : Nat)
    (hb : ∀ k, A k=true → fac k≤B) : grundy A n≤B+1 := by
  let xs := (List.range (B+1)).map (fun k => grundy A (n-fac k))
  have e : xs.length = B+1 := by simp [xs]
  rw [←e]
  apply cover_length
  intro j hj
  rw [grundy_eq] at hj
  obtain ⟨k,hk,_,eq⟩ := (option_iff _ _ _).mp ((mex_spec _).2 j hj)
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by have := index_le k; have := hb k hk; omega),eq⟩

private theorem mex_ext (xs ys : List Nat) (eq : ∀ v, v∈xs ↔ v∈ys) : mex xs=mex ys := by
  have nx := mex_spec xs
  have ny := mex_spec ys
  if lt : mex xs < mex ys then exact False.elim (nx.1 ((eq _).mpr (ny.2 _ lt)))
  else if gt : mex ys < mex xs then exact False.elim (ny.1 ((eq _).mp (nx.2 _ gt)))
  else omega

def NimPeriodic (A : Nat → Bool) :=
  ∃ N p : Nat, 0<p ∧ ∀ n, N≤n → grundy A n = grundy A (n+p)

theorem nim_periodic_iff (A : Nat → Bool) :
    NimPeriodic A ↔ Bounded (fun k => A k=true) := by
  constructor
  · rintro ⟨N,p,hp,period⟩
    apply (outcome_periodic_iff _).mp
    refine ⟨N,p,hp,?_⟩
    intro n hn
    rw [←zero_iff_losing,←zero_iff_losing,period n hn]
  · rintro ⟨B,hB⟩
    let C := B+2
    let F := fun i s => grundy A (i+s/C) = s%C
    obtain ⟨S,co,matchBits⟩ := homogeneous F (C*B)
    obtain ⟨i,_,hi⟩ := co 0
    obtain ⟨j,hj,sj⟩ := co (i+1)
    have window (k : Nat) (hk : k<B) : grundy A (i+k) = grundy A (j+k) := by
      let v := grundy A (i+k)
      have hv : v<C := by have := nim_bound A (i+k) B hB; dsimp [v,C]; omega
      have lim := Nat.mul_le_mul_left C (show k+1≤B by omega)
      rw [Nat.mul_succ] at lim
      have e := matchBits i j hi sj (C*k+v) (by omega)
      dsimp only [F] at e
      rw [Nat.mul_add_div (by dsimp [C]; omega),Nat.mul_add_mod,Nat.div_eq_of_lt hv,
          Nat.mod_eq_of_lt hv,Nat.add_zero] at e
      exact (e.mp rfl).symm
    have eqall (t : Nat) : grundy A (i+t) = grundy A (j+t) := by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        if ht : t<B then exact window t ht
        else
          rw [grundy_eq A (i+t),grundy_eq A (j+t)]
          apply mex_ext
          intro v
          rw [option_iff,option_iff]
          constructor <;> rintro ⟨k,ak,_,val⟩ <;> have m := hB k ak <;>
            have e := ih (t-fac k) (by have := positive k; omega) <;>
            rw [←show i+t-fac k=i+(t-fac k) by omega,
                ←show j+t-fac k=j+(t-fac k) by omega] at e
          · exact ⟨k,ak,by omega,e.symm.trans val⟩
          · exact ⟨k,ak,by omega,e.trans val⟩
    refine ⟨i,j-i,by omega,?_⟩
    intro n hn
    have he := eqall (n-i)
    rwa [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega] at he

end FactorialGame
#print axioms FactorialGame.losing_in_triple_interval
#print axioms FactorialGame.interruption
#print axioms FactorialGame.outcome_periodic_iff
#print axioms FactorialGame.factorial_game_aperiodic
#print axioms FactorialGame.zero_iff_losing
#print axioms FactorialGame.all_moves_grundy_witness
#print axioms FactorialGame.nim_periodic_iff
