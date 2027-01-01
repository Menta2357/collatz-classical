import MersenneNonminimal

namespace MersenneSecondGate
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add oddCount oddCount_add shortcut shortcut_odd shortcut_even)
open MersenneFirstGate (Source)
open MersenneOddBudget (anchor bounds source_bound)
open MersenneProjection (obstruction project)
open MersenneNonminimal (Domain NexoResidue outside_shared)
open MersenneDigits (period)
set_option maxHeartbeats 1500000

private theorem peak {p k n : Nat} (last : orbit p k+1=3^(n+1))
    (small : p+1 < 3*2^n) : n+1 ≤ oddCount p k := by
  obtain ⟨e,ke,_,hi⟩ := bounds p k
  rw [last] at hi
  by_contra ht
  let h := oddCount p k
  have hn : h ≤ n := by dsimp [h]; omega
  have factor : 3^(n+1)=3^h*(3*3^(n-h)) := by
    rw [←pow_succ',←pow_add,show h+(n-h+1)=n+1 by omega]
  have pay : p+2^e < 3*2^n*2^e := by
    have cheap := Nat.mul_le_mul_left p (Nat.one_le_pow e 2 (by decide))
    have cheap' := Nat.mul_lt_mul_of_pos_right small (show 0<(2:Nat)^e by positivity)
    nlinarith only [cheap,cheap']
  apply (Nat.not_lt_of_ge hi)
  calc
    _ < 3^h*(3*2^n*2^e) := Nat.mul_lt_mul_of_pos_left pay (by positivity)
    _ = 2^k*(3^h*(3*2^(n-h))) := by
      have pow : (2:Nat)^n=2^h*2^(n-h) := by rw [←pow_add,Nat.add_sub_of_le hn]
      rw [pow,ke,pow_add]
      dsimp [h]
      ring
    _ ≤ 2^k * 3^(n+1) := by
      rw [factor]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by decide) _)))

/-- The extra root at the two-step cut has the same source price measured at i,
    while the translated endpoint is twice as high. -/
theorem extra_root {m i k p b s q : Nat} (entry : 9*i+7=2^m)
    (phase : s=7 ∨ s=16) (digits : 2^m=s+3^(b+3)*q)
    (src : Source i p) (last : orbit p k+1=3^(m+2)) :
    m+2+b < oddCount p k := by
  have small := (source_bound entry src).2
  have floor := peak (n:=m+1) last (by rw [pow_succ]; omega)
  by_contra ht
  let r := oddCount p k-(m+2)
  have count : oddCount p k=r+(m+1+1) := by dsimp [r]; omega
  have le : r ≤ b := by omega
  have dg : 2^(m+1)=2*s+3^r*(27*(2*3^(b-r)*q)) := by
    have ex : b+3=r+(b-r)+3 := by omega
    rw [pow_succ,digits,ex,pow_add,pow_add]
    ring
  obtain ⟨x,l,_,modulo,cost,reach⟩ := project (by omega) dg count last
  rw [pow_succ] at cost
  have scale : (x+1)*2^m ≤ (p+1)*s := by nlinarith only [cost]
  have sx : x+1 < 3*s := by
    refine Nat.lt_of_mul_lt_mul_right (show (x+1)*2^m < 3*s*2^m from ?_)
    have h := Nat.mul_lt_mul_of_pos_right small (show 0<s by omega)
    nlinarith only [scale,h]
  have low : 3*(p+1)<2^m ∨ p%27=20 := by
    rcases src with ⟨_,price⟩ | ⟨j,lt,rfl | rfl⟩
    · exact .inl (by omega)
    · exact .inl (by unfold X; omega)
    · exact .inr (by unfold Y; omega)
  have initial : x ≤ 5 ∨ x=20 := by
    rcases low with low | hy
    · have h := Nat.mul_lt_mul_of_pos_right low (show 0<s by omega)
      have bound : 3*(x+1)<s := by
        refine Nat.lt_of_mul_lt_mul_right (show 3*(x+1)*2^m < s*2^m from ?_)
        nlinarith only [h,scale]
      omega
    · omega
  have inv : ∀ t, orbit x t ≤ 5 ∨ orbit x t=8 ∨ orbit x t=10 ∨ orbit x t=20 := by
    intro t
    induction t with
    | zero => simp only [orbit]; omega
    | succ t ih =>
      rw [TerrasClock.orbit_succ]
      unfold shortcut
      split <;> omega
  have bound := inv l
  omega

/-- All two-step inverse words of W, by parity and exact integrality. -/
theorem two_preimages {x w a : Nat} (cw : 4*w+1=9*a) (hit : orbit x 2=w) :
    (x+1=3*a ∧ oddCount x 2=1) ∨ (x+1=9*a ∧ oddCount x 2=0) := by
  change shortcut (shortcut x)=w at hit
  have first : 2*shortcut x=x ∨ 2*shortcut x=3*x+1 := by
    rcases Nat.mod_two_eq_zero_or_one x with ev | od
    · exact Or.inl (shortcut_even ev)
    · exact Or.inr (shortcut_odd od)
  have second : 2*w=shortcut x ∨ 2*w=3*shortcut x+1 := by
    rw [←hit]
    rcases Nat.mod_two_eq_zero_or_one (shortcut x) with ev | od
    · exact Or.inl (shortcut_even ev)
    · exact Or.inr (shortcut_odd od)
  change (x+1=3*a ∧ 0+(if x%2=1 then 1 else 0)+(if shortcut x%2=1 then 1 else 0)=1) ∨
    (x+1=9*a ∧ 0+(if x%2=1 then 1 else 0)+(if shortcut x%2=1 then 1 else 0)=0)
  split_ifs <;> omega

theorem second_value {i m : Nat} (entry : 9*i+7=2^m) (even : m%2=0) :
    4*orbit (Y i) (m+2)+1=9*3^m := by
  have parity : (3:Nat)^m%4=1 := by
    conv in (3:Nat)^m => rw [show m=2*(m/2) by omega,pow_mul]
    rw [Nat.pow_mod,show (3:Nat)^2%4=1 by decide,one_pow]
    decide
  have h := anchor entry
  rw [pow_succ] at h
  have e := shortcut_even (x:=orbit (Y i) m) (by omega)
  have o := shortcut_odd (x:=shortcut (orbit (Y i) m)) (by omega)
  change 4*shortcut (shortcut (orbit (Y i) m))+1=9*3^m
  omega

/-- At W the required odd budget increases by one on either inverse branch. -/
theorem second_barrier {i m p k b s q : Nat} (hm : 4 ≤ m) (even : m%2=0)
    (entry : 9*i+7=2^m) (phase : s=7 ∨ s=16) (digits : 2^m=s+3^(b+3)*q)
    (src : Source i p) (meet : orbit p k=orbit (Y i) (m+2)) :
    m+2+b < oddCount p k := by
  have cw := second_value entry even
  have big : 4*2^m ≤ 3^m := by
    clear meet cw entry even digits
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ,pow_succ]; omega
  have small := (source_bound entry src).2
  match k with
  | 0 => change p=_ at meet; omega
  | 1 =>
    change shortcut p=_ at meet
    have hp : shortcut p ≤ 2*p := by unfold shortcut; split <;> omega
    omega
  | k+2 =>
    rw [orbit_add] at meet
    rw [oddCount_add]
    rcases two_preimages cw meet with ⟨z,c⟩ | ⟨z,c⟩
    · have eq : orbit p k=orbit (Y i) m := by
        have h := anchor entry
        rw [pow_succ] at h
        omega
      have low := obstruction entry phase digits src eq
      omega
    · have last : orbit p k+1=3^(m+2) := by rw [pow_succ,pow_succ]; omega
      have low := extra_root entry phase digits src last
      omega


/-- The anchor may be selected anywhere up to and including W.
    The excess is measured relative to the actual odd count of the Y arm. -/
def Blocked (i m b : Nat) : Prop :=
  ∀ p k d, Source i p → d ≤ m+2 → orbit p k=orbit (Y i) d →
    oddCount (Y i) d+1+b < oddCount p k

theorem adaptive {i m b s q : Nat} (hm : 4 ≤ m) (even : m%2=0)
    (entry : 9*i+7=2^m) (phase : s=7 ∨ s=16) (digits : 2^m=s+3^(b+3)*q) :
    Blocked i m b := by
  intro p k d src le meet
  let t := m+2-d
  have split : d+t=m+2 := by dsimp [t]; omega
  have second : orbit p (k+t)=orbit (Y i) (m+2) := by
    rw [orbit_add,meet,←orbit_add,split]
  have low := second_barrier hm even entry phase digits src second
  rw [oddCount_add,meet] at low
  obtain ⟨e,he,_,_⟩ := bounds (Y i) m
  have root := anchor entry
  have parity : (3:Nat)^(m+1)%2=1 := by
    rw [Nat.pow_mod,show (3:Nat)%2=1 by decide,one_pow]
    decide
  have ev : orbit (Y i) m%2≠1 := by omega
  have cnt : oddCount (Y i) (m+2) ≤ m+1 := by
    rw [show m+2=m+1+1 by omega,oddCount,oddCount,if_neg ev]
    split <;> omega
  have add := oddCount_add (Y i) d t
  rw [split] at add
  omega

theorem both_classes {corridor : Nat → Prop} (subset : ∀ m, corridor m → m%162=4)
    (nexo : NexoResidue corridor) {b : Nat} (hb : 4 ≤ b) :
    (∃ i m, Domain corridor i m ∧ m%18=16 ∧ period b ≤ m ∧ m < period (b+1) ∧ Blocked i m b) ∧
    (∃ i m, Domain corridor i m ∧ m%162=4 ∧ period b ≤ m ∧ m < period (b+1) ∧ Blocked i m b) := by
  constructor
  · obtain ⟨m,i,q,phase,lo,hi,entry,dg⟩ := MersenneDigits.disjoint b
    have out : ¬corridor m := by
      intro mem
      have := subset m mem
      omega
    exact ⟨i,m,⟨by omega,by omega,out,entry⟩,phase,lo,hi,
      adaptive (by omega) (by omega) entry (.inl rfl) dg⟩
  · obtain ⟨i,q,phase,lo,hi,entry,dg⟩ := MersenneDigits.shared (show 2 ≤ b by omega)
    have he : 3^(b+3)*q=2187*(3^(b-4)*q) := by
      rw [show b+3=7+(b-4) by omega,pow_add,mul_assoc]
      rfl
    have out : ¬corridor (4+period b) := outside_shared nexo (by omega)
    exact ⟨i,4+period b,⟨by omega,by omega,out,entry⟩,phase,lo,hi,
      adaptive (by omega) (by omega) entry (.inr rfl) dg⟩

end MersenneSecondGate
