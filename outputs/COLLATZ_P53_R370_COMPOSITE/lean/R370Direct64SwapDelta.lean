import R370Direct64Tower
import R370Direct64Guards

namespace R370Direct64SwapDelta
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open R370Direct64Tower (H Q F D)
open R370Direct64Guards (B N1 N2 fresh1 fresh2)
open R370ReserveXVetoAP62 (modulus)
open R370Direct64Classes (Exact)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Prior := R370ApJDirect64Cylinder.Updated
def Cut (i : Nat) : Prop := ∃ k, 2≤k ∧ D k i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Remaining : Prop := Rest Updated

theorem sameFirst (i : Nat) : D 1 i ↔ R370ApJDirect64Cylinder.Cut i :=
  R370Direct64Tower.firstClass i

theorem outsideFirst (i : Nat) (hit : Cut i) : ¬R370ApJDirect64Cylinder.Cut i := by
  obtain ⟨k,hk,h⟩ := hit
  intro first
  have E := R370Direct64Tower.disjoint h ((sameFirst i).mpr first)
  omega

theorem cutTransfer (i : Nat) (hit : Cut i) : Transfer i := by
  obtain ⟨k,_,h⟩ := hit
  exact R370Direct64Tower.transfer k i h

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,outside,old|hit⟩
    · exact (outside old).elim
    · exact ⟨live,outside,hit⟩
  · exact fun ⟨live,outside,hit⟩ => ⟨live,outside,.inr hit⟩

theorem remaining_iff : R370ApJDirect64Cylinder.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun old => outside (.inl old))
  · intro rem i live outside
    by_cases hit : Cut i
    · exact cutTransfer i hit
    · exact rem i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370ApJDirect64Cylinder.convergence_iff_remaining.trans remaining_iff

theorem second (v : Nat) : D 2 (B N1 v) := by
  have h : Exact 127 (Q+H*N1) := by unfold Exact; decide +kernel
  refine ⟨by decide,(R370Direct64Classes.exactClass Q H 127 N1 _ (by decide) h).mpr ?_⟩
  have dv : 2^(127+1) ∣ modulus := by decide +kernel
  obtain ⟨q,hq⟩ := dv
  unfold B
  rw [hq,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private def C : Nat := 11839045502502629108096589

theorem higherForm (v : Nat) : F (B N2 v) = 2^155*(C+(H*3^134)*v) := by
  have c : Q+H*N2=2^155*C := by decide +kernel
  unfold F B
  rw [Nat.mul_add,←Nat.add_assoc,c,Nat.mul_add (2^155)]
  unfold modulus
  ac_rfl

-- At each height the admissible parameters in the second seed form one whole class.
theorem higherClass (k : Nat) (hk : 3≤k) :
    ∃ r, r<2^(64*k-155) ∧ ∀ v, D k (B N2 v) ↔ v%2^(64*k-155)=r := by
  let e := 64*k-1-155
  obtain ⟨r,lt,hit⟩ := R370Direct64Classes.oneClass C (H*3^134) e (by decide +kernel)
  have he : e+1=64*k-155 := by unfold e; omega
  rw [he] at lt hit
  refine ⟨r,lt,fun v => ?_⟩
  unfold D
  rw [and_iff_right (by omega : 1≤k),show 64*k-1=155+e by unfold e; omega,
    higherForm,R370Direct64Classes.shift]
  exact hit v

theorem netSecond (v : Nat) : Added (B N1 v) :=
  ⟨(fresh1 v).1,(fresh1 v).2,2,by decide,second v⟩

theorem netHigher (k : Nat) (hk : 3≤k) :
    ∃ r, r<2^(64*k-155) ∧ ∀ u,
      D k (B N2 (r+2^(64*k-155)*u)) ∧ Added (B N2 (r+2^(64*k-155)*u)) := by
  obtain ⟨r,lt,hit⟩ := higherClass k hk
  refine ⟨r,lt,fun u => ?_⟩
  have h := (hit (r+2^(64*k-155)*u)).mpr (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt])
  exact ⟨h,(fresh2 _).1,(fresh2 _).2,k,by omega,h⟩

/-- An infinite arithmetic progression of genuinely new indices at every k ≥ 2. -/
theorem everyHeight (k : Nat) (hk : 2≤k) :
    ∃ a d : Nat, 0<d ∧ ∀ u, D k (a+d*u) ∧ Added (a+d*u) := by
  have pos : 0<modulus := by decide +kernel
  by_cases eq : k=2
  · subst k
    exact ⟨N1,modulus,pos,fun u => ⟨second u,netSecond u⟩⟩
  · obtain ⟨r,_,hit⟩ := netHigher k (by omega)
    refine ⟨B N2 r,modulus*2^(64*k-155),Nat.mul_pos pos (Nat.pow_pos (by decide)),fun u => ?_⟩
    have form : B N2 r+modulus*2^(64*k-155)*u=B N2 (r+2^(64*k-155)*u) := by
      unfold B
      rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc modulus]
    rw [form]
    exact hit u

theorem witness :
    LiveNow 308237849058228247697886174543796046590377861 ∧
    ¬Prior 308237849058228247697886174543796046590377861 ∧
    Updated 308237849058228247697886174543796046590377861 := by
  have h := (exact_delta _).mpr (netSecond 0)
  simpa only [B,Nat.mul_zero,Nat.add_zero,N1] using h

end R370Direct64SwapDelta
