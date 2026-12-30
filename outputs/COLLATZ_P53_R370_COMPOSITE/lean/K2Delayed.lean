import R370Async360
namespace K2Delayed
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount)
open P53Balance (newRank weights522 NewDown)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def A := 134207651250809339781
def D := 17360640130447723964298169415822047686181257216
def I (v : Nat) := A+D*v
inductive Row where | nine | fiftyOne | eightyThree
def b : Row → Nat
 | .nine => 63696209480364588998
 | .fiftyOne => 36813439299345290879
 | .eightyThree => 89658791592426735270
def d : Row → Nat
 | .nine => 8239522561911712740868076500087417163558682624
 | .fiftyOne => 4762059880219840099888127998248738065139892224
 | .eightyThree => 11597952880183095283110770314967996815776940032
def t : Row → Nat | .nine => 9 | .fiftyOne => 51 | .eightyThree => 83
def s : Row → Nat | .nine => 94 | .fiftyOne => 78 | .eightyThree => 31
def K (r : Row) (v : Nat) := b r+d r*v
def Link (i k u z : Nat) :=
  orbit (X i) u = X k ∧ orbit (Y i) (u+z) = orbit (Y k) z

theorem origin (v : Nat) : I v = R370Cut149.origin v := by
  unfold I A D R370Cut149.origin K2LocalHistory.J
  ring

def slope (x a n : Nat) := 3^oddCount x n*(a/2^n)
theorem affine (n x a v : Nat) (dvd : a%2^n=0) :
    orbit (x+a*v) n = orbit x n + slope x a n*v := by
  have e : a*v=2^n*((a/2^n)*v) := by
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dvd)]
  rw [e,(R370Cut149.liftOrbit n x _).2]
  unfold slope
  rw [Nat.mul_assoc]

theorem physical (r : Row) (v : Nat) : Link (I v) (K r v) (t r) (s r) := by
  have cert : (3*D)%2^(t r)=0 ∧ (27*D)%2^(t r+s r)=0 ∧ (27*d r)%2^(s r)=0 ∧
      orbit (X A) (t r)=X (b r) ∧ slope (X A) (3*D) (t r)=3*d r ∧
      orbit (Y A) (t r+s r)=orbit (Y (b r)) (s r) ∧
      slope (Y A) (27*D) (t r+s r)=slope (Y (b r)) (27*d r) (s r) := by
    cases r <;> decide +kernel
  obtain ⟨p,q,u,f,g,h,j⟩ := cert
  have ax (x a : Nat) : X (x+a*v)=X x+3*a*v := by unfold X; ring
  have ay (x a : Nat) : Y (x+a*v)=Y x+27*a*v := by unfold Y; ring
  unfold Link I K
  rw [ax,ax,ay,ay,affine _ _ _ _ p,affine _ _ _ _ q,affine _ _ _ _ u,f,g,h,j]
  exact ⟨rfl,rfl⟩

theorem rankOne (x a v : Nat) (hi : AutoRank.high weights522 x a=1) :
    newRank (x+a*v)=2*(x+a*v)+1 := by
  have h := AutoRank.upper weights522 x a v
  rw [hi] at h
  have l : 1 ≤ AutoRank.wt weights522 (x+a*v) := AutoRank.baseBound _ _
  unfold newRank AutoRank.rank
  rw [show AutoRank.wt weights522 (x+a*v)=1 by omega,one_mul]

theorem prices (r : Row) (v : Nat) :
    newRank (K r v)<newRank (I v) ∧ ¬NewDown (I v) (K r v) := by
  have hi : AutoRank.high weights522 A D=1 := by decide +kernel
  have hk : AutoRank.high weights522 (b r) (d r)=1 := by cases r <;> decide +kernel
  unfold NewDown I K
  rw [rankOne _ _ v hi,rankOne _ _ v hk]
  cases r <;> simp only [A,D,b,d] <;> omega

theorem veto (r : Row) (v : Nat) : ¬ LiveNow (K r v) := by
  intro l
  obtain ⟨odd,trit,_⟩ := ShadowOrientedGetAdmissionWallV2.liveNecessary l
  cases r <;> simp only [K,b,d] at odd trit <;> omega

theorem via (i k u z : Nat) (link : Link i k u z) (hk : Transfer k) : Transfer i := by
  intro hx
  have a := (converges_shift (X i) u).mpr hx
  rw [link.1] at a
  have c := (converges_shift (Y k) z).mpr (hk a)
  rw [← link.2] at c
  exact (converges_shift (Y i) (u+z)).mp c

theorem uniform (r : Row) (v : Nat) : Transfer (K r v) → Transfer (I v) :=
  via _ _ _ _ (physical r v)

abbrev Prior := R370Async360.Updated
def Eligible (i k u z : Nat) := LiveNow k ∧ ¬Prior k ∧ newRank k<newRank i ∧ Link i k u z
def Cut (i : Nat) := LiveNow i ∧ ¬Prior i ∧ ∃ k u z, Eligible i k u z
def Updated (i : Nat) := Prior i ∨ Cut i
def Remaining := Rest Updated

theorem restore (rem : Remaining) : R370Async360.Remaining := by
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → ¬Prior i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro m ih i e l o
    by_cases h : Cut i
    · obtain ⟨_,_,k,u,z,lk,ok,lt,link⟩ := h
      rw [e] at lt
      exact via i k u z link (ih _ lt k rfl lk ok)
    · exact rem i l (fun a => a.elim o h)
  exact fun i l o => aux _ i rfl l o

theorem remaining_iff : R370Async360.Remaining ↔ Remaining :=
  ⟨fun rem i l o => rem i l (fun a=>o (.inl a)),restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Async360.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,o,old|hit⟩
    · exact (o old).elim
    · exact hit
  · exact fun h => ⟨h.1,h.2.1,.inr h⟩

def Three (i : Nat) := LiveNow i ∧ ¬Prior i ∧
  ∃ r v, i=I v ∧ Eligible i (K r v) (t r) (s r)
theorem emptyThree (i : Nat) : ¬Three i := by
  rintro ⟨_,_,r,v,_,h⟩
  exact veto r v h.1
end K2Delayed
