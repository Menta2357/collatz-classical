import TerminalK16
import Rest28Triple

namespace RecursiveK16
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def E (x : Nat) := Converges (3*x-1) ↔ Converges x
def Q (s : Nat) := E (4*s)

theorem base (w : Nat) : Q (1243+2048*w) :=
  ⟨TerminalK16.terminal w, Rest28Triple.terminal w⟩

private theorem minus (u : Nat) (g : ForwardQ64.MinusGuard u) : E u :=
  ⟨ShadowMacroSymm.minus u g, ForwardQ64.minus u g⟩

theorem middle (k : Nat) (prev : Q (178+243*k)) : E (6746+9216*k) := by
  unfold Q E at prev
  unfold E
  rw [show 4*(178+243*k)=712+972*k by omega,
      show 3*(712+972*k)-1=2135+2916*k by omega] at prev
  rw [show 3*(6746+9216*k)-1=20237+27648*k by omega]
  have f0 : Converges (20237+27648*k) ↔ Converges (15178+20736*k) :=
    ⟨shift_meet ⟨20237,27648⟩ 2 ⟨15178,20736⟩ 0 (by decide +kernel) k,
     shift_meet ⟨15178,20736⟩ 0 ⟨20237,27648⟩ 2 (by decide +kernel) k⟩
  have f1 : Converges (15178+20736*k) ↔ Converges (7589+10368*k) :=
    ⟨shift_meet ⟨15178,20736⟩ 1 ⟨7589,10368⟩ 0 (by decide +kernel) k,
     shift_meet ⟨7589,10368⟩ 0 ⟨15178,20736⟩ 1 (by decide +kernel) k⟩
  have f2 : Converges (7589+10368*k) ↔ Converges (5692+7776*k) :=
    ⟨shift_meet ⟨7589,10368⟩ 2 ⟨5692,7776⟩ 0 (by decide +kernel) k,
     shift_meet ⟨5692,7776⟩ 0 ⟨7589,10368⟩ 2 (by decide +kernel) k⟩
  have f3 : Converges (5692+7776*k) ↔ Converges (2846+3888*k) :=
    ⟨shift_meet ⟨5692,7776⟩ 1 ⟨2846,3888⟩ 0 (by decide +kernel) k,
     shift_meet ⟨2846,3888⟩ 0 ⟨5692,7776⟩ 1 (by decide +kernel) k⟩
  have f4 : Converges (2846+3888*k) ↔ Converges (2135+2916*k) :=
    ⟨shift_meet ⟨2846,3888⟩ 2 ⟨2135,2916⟩ 0 (by decide +kernel) k,
     shift_meet ⟨2135,2916⟩ 0 ⟨2846,3888⟩ 2 (by decide +kernel) k⟩
  have f5 : Converges (2135+2916*k) ↔ Converges (712+972*k) :=
    prev
  have f6 : Converges (712+972*k) ↔ Converges (949+1296*k) :=
    ⟨shift_meet ⟨712,972⟩ 0 ⟨949,1296⟩ 2 (by decide +kernel) k,
     shift_meet ⟨949,1296⟩ 2 ⟨712,972⟩ 0 (by decide +kernel) k⟩
  have f7 : Converges (949+1296*k) ↔ Converges (1898+2592*k) :=
    ⟨shift_meet ⟨949,1296⟩ 0 ⟨1898,2592⟩ 1 (by decide +kernel) k,
     shift_meet ⟨1898,2592⟩ 1 ⟨949,1296⟩ 0 (by decide +kernel) k⟩
  have f8 : Converges (1898+2592*k) ↔ Converges (2530+3456*k) :=
    ⟨shift_meet ⟨1898,2592⟩ 0 ⟨2530,3456⟩ 2 (by decide +kernel) k,
     shift_meet ⟨2530,3456⟩ 2 ⟨1898,2592⟩ 0 (by decide +kernel) k⟩
  have f9 : Converges (2530+3456*k) ↔ Converges (5060+6912*k) :=
    ⟨shift_meet ⟨2530,3456⟩ 0 ⟨5060,6912⟩ 1 (by decide +kernel) k,
     shift_meet ⟨5060,6912⟩ 1 ⟨2530,3456⟩ 0 (by decide +kernel) k⟩
  have f10 : Converges (5060+6912*k) ↔ Converges (6746+9216*k) :=
    ⟨shift_meet ⟨5060,6912⟩ 0 ⟨6746,9216⟩ 2 (by decide +kernel) k,
     shift_meet ⟨6746,9216⟩ 2 ⟨5060,6912⟩ 0 (by decide +kernel) k⟩
  exact f0.trans (f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans (f9.trans (f10))))))))))

theorem step (k : Nat) (prev : Q (178+243*k)) : Q (1499+2048*k) := by
  have p1 : E (13491+18432*k) := by
    apply minus
    refine ⟨0,13490+18432*k,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; unfold ReverseQ64.Terminal; omega
  have p3 : E (2249+3072*k) := by
    apply minus
    refine ⟨1,562+768*k,?_,?_⟩
    · simp only [Nat.pow_one]; omega
    · simp only [Nat.pow_one]; unfold ReverseQ64.Terminal; omega
  have p2 := middle k prev
  unfold E at p1 p2 p3
  rw [show 3*(13491+18432*k)-1=40472+55296*k by omega] at p1
  rw [show 3*(6746+9216*k)-1=20237+27648*k by omega] at p2
  rw [show 3*(2249+3072*k)-1=6746+9216*k by omega] at p3
  unfold Q E
  rw [show 4*(1499+2048*k)=5996+8192*k by omega,
      show 3*(5996+8192*k)-1=17987+24576*k by omega]
  have f0 : Converges (17987+24576*k) ↔ Converges (40472+55296*k) :=
    ⟨shift_meet ⟨17987,24576⟩ 2 ⟨40472,55296⟩ 0 (by decide +kernel) k,
     shift_meet ⟨40472,55296⟩ 0 ⟨17987,24576⟩ 2 (by decide +kernel) k⟩
  have f1 : Converges (40472+55296*k) ↔ Converges (13491+18432*k) :=
    p1
  have f2 : Converges (13491+18432*k) ↔ Converges (20237+27648*k) :=
    ⟨shift_meet ⟨13491,18432⟩ 1 ⟨20237,27648⟩ 0 (by decide +kernel) k,
     shift_meet ⟨20237,27648⟩ 0 ⟨13491,18432⟩ 1 (by decide +kernel) k⟩
  have f3 : Converges (20237+27648*k) ↔ Converges (6746+9216*k) :=
    p2
  have f4 : Converges (6746+9216*k) ↔ Converges (4497+6144*k) :=
    ⟨shift_meet ⟨6746,9216⟩ 0 ⟨4497,6144⟩ 1 (by decide +kernel) k,
     shift_meet ⟨4497,6144⟩ 1 ⟨6746,9216⟩ 0 (by decide +kernel) k⟩
  have f5 : Converges (4497+6144*k) ↔ Converges (6746+9216*k) :=
    ⟨shift_meet ⟨4497,6144⟩ 1 ⟨6746,9216⟩ 0 (by decide +kernel) k,
     shift_meet ⟨6746,9216⟩ 0 ⟨4497,6144⟩ 1 (by decide +kernel) k⟩
  have f6 : Converges (6746+9216*k) ↔ Converges (2249+3072*k) :=
    p3
  have f7 : Converges (2249+3072*k) ↔ Converges (1499+2048*k) :=
    ⟨shift_meet ⟨2249,3072⟩ 0 ⟨1499,2048⟩ 1 (by decide +kernel) k,
     shift_meet ⟨1499,2048⟩ 1 ⟨2249,3072⟩ 0 (by decide +kernel) k⟩
  have f8 : Converges (1499+2048*k) ↔ Converges (5996+8192*k) :=
    ⟨shift_meet ⟨1499,2048⟩ 0 ⟨5996,8192⟩ 2 (by decide +kernel) k,
     shift_meet ⟨5996,8192⟩ 2 ⟨1499,2048⟩ 0 (by decide +kernel) k⟩
  exact f0.trans (f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8))))))))

theorem descent (k : Nat) : 0 < 178+243*k ∧ 178+243*k < 1499+2048*k ∧
    2048*(178+243*k) = 243*(1499+2048*k)+287 := by omega

inductive Derives : Nat → Nat → Prop where
  | start (w : Nat) : Derives 0 (1243+2048*w)
  | next {n : Nat} (k : Nat) (d : Derives n (178+243*k)) : Derives (n+1) (1499+2048*k)

theorem sound {n s : Nat} (d : Derives n s) : Q s := by
  induction d with
  | start w => exact base w
  | next k _ ih => exact step k ih

theorem uniqueDepth {n s : Nat} (d : Derives n s) :
    ∀ {m t : Nat}, Derives m t → s=t → n=m := by
  induction d with
  | start w =>
    intro m t e eq
    cases e with
    | start => rfl
    | next => omega
  | next k _ ih =>
    intro m t e eq
    cases e with
    | start => omega
    | next j dj => exact congrArg Nat.succ (ih dj (by omega))

private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]


private theorem bounded (P r : Nat) (hr : r<P) (x q : Nat)
    (e : 178+243*x=r+P*q) : ∃ k v, k<P ∧ 178+243*k=r+P*v := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases small : x<P
    · exact ⟨x,q,small,e⟩
    have big : 243 ≤ q := by
      apply Classical.byContradiction; intro neg
      have := Nat.mul_le_mul_left P (show q ≤ 242 by omega)
      omega
    apply ih (x-P) (by omega) (q-243)
    have low := Nat.mul_le_mul_left P big
    rw [Nat.mul_sub,Nat.mul_sub]
    omega

def period (n : Nat) := 2^(11*(n+1))

theorem progression (n : Nat) :
    ∃ r : Nat, r < period n ∧ ∀ w : Nat, Derives n (r+period n*w) := by
  induction n with
  | zero => exact ⟨1243,by decide,Derives.start⟩
  | succ n ih =>
    obtain ⟨r,hr,d⟩ := ih
    obtain ⟨x,q,e⟩ := solve 178 243 r (11*(n+1)) (by decide)
    obtain ⟨k,v,hk,eq⟩ := bounded (period n) r hr x q e
    have hp : period (n+1)=2048*period n := by
      unfold period
      rw [show 11*(n+1+1)=11+11*(n+1) by omega,Nat.pow_add]
    refine ⟨1499+2048*k,by rw [hp]; omega,?_⟩
    intro w
    rw [hp,Nat.mul_assoc 2048,show 1499+2048*k+2048*(period n*w)=1499+2048*(k+period n*w) by omega]
    apply Derives.next
    have ev := d (v+243*w)
    rw [Nat.mul_add (period n),← Nat.add_assoc,← eq,
        show period n*(243*w)=243*(period n*w) by ac_rfl] at ev
    rw [Nat.mul_add 243,← Nat.add_assoc]
    exact ev

theorem allDepths (n : Nat) :
    ∃ r : Nat, r < period n ∧ ∀ w : Nat, Q (r+period n*w) := by
  obtain ⟨r,hr,d⟩ := progression n
  exact ⟨r,hr,fun w => sound (d w)⟩

end RecursiveK16
