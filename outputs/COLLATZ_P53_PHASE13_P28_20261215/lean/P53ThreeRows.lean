import P53ThreeSafePay

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)

set_option maxHeartbeats 3000000

theorem weightOne {i : Nat} (h : Safe i) : weight i=1 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n683,n1365,nD⟩
  simp [weight,n683,n1365,nD]

private theorem downLine (a da b db w t : Nat)
    (ha : weight (a+da*t)=w) (hb : weight (b+db*t)=1)
    (h0 : 4096*(2*b+1)<729*w*(2*a+1))
    (h1 : 4096*db≤729*w*da) :
    Down (a+da*t) (b+db*t) := by
  unfold Down rank
  rw [ha,hb]
  simp only [Nat.one_mul]
  have hs := Nat.mul_le_mul_right (2*t) h1
  rw [show 4096*(2*(b+db*t)+1) =
        4096*(2*b+1)+4096*db*(2*t) by
          simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
            Nat.mul_left_comm,Nat.mul_comm]; omega,
      show 729*(w*(2*(a+da*t)+1)) =
        729*(w*(2*a+1))+729*w*da*(2*t) by
          simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
            Nat.mul_left_comm,Nat.mul_comm]; omega]
  have h0' : 4096*(2*b+1)<729*(w*(2*a+1)) := by
    simpa only [Nat.mul_assoc] using h0
  exact Nat.add_lt_add_of_lt_of_le h0' hs

structure Row where
  a : Nat
  da : Nat
  b : Nat
  db : Nat
  w : Nat

def Orig (w a da : Nat) : Prop :=
  (w=1048576 ∧ a%2048=683 ∧ da%2048=0) ∨
  (w=4096 ∧ a%2048=1365 ∧ da%2048=0) ∨
  (w=20 ∧ a%1179648=771 ∧ da%1179648=0)

instance (w a da : Nat) : Decidable (Orig w a da) := by
  unfold Orig
  infer_instance

instance (b slope : Nat) : Decidable (AffineSafe b slope) := by
  unfold AffineSafe
  infer_instance

def checked (r : Row) : Bool :=
  decide (Orig r.w r.a r.da ∧ AffineSafe r.b r.db ∧
    4096*(2*r.b+1)<729*r.w*(2*r.a+1) ∧
    4096*r.db≤729*r.w*r.da)

/-- A finite certificate pays an ordinary leaf from the same original. -/
theorem row (r : Row) (h : checked r=true) (t : Nat) :
    Safe (r.b+r.db*t) ∧ Down (r.a+r.da*t) (r.b+r.db*t) := by
  have hh : Orig r.w r.a r.da ∧ AffineSafe r.b r.db ∧
      4096*(2*r.b+1)<729*r.w*(2*r.a+1) ∧
      4096*r.db≤729*r.w*r.da := of_decide_eq_true h
  obtain ⟨ho,hs,h0,h1⟩ := hh
  have safe := affineSafe r.b r.db t hs
  have wb := weightOne safe
  have wa : weight (r.a+r.da*t)=r.w := by
    rcases ho with ⟨hw,ha,hd⟩ | ⟨hw,ha,hd⟩ | ⟨hw,ha,hd⟩
    · have phase : (r.a+r.da*t)%2048=683 := by
        simp [Nat.add_mod,Nat.mul_mod,ha,hd]
      rw [hw]
      simp [weight,phase]
    · have phase : (r.a+r.da*t)%2048=1365 := by
        simp [Nat.add_mod,Nat.mul_mod,ha,hd]
      have notA : (r.a+r.da*t)%2048≠683 := by omega
      rw [hw]
      simp [weight,notA,phase]
    · have phaseD : (r.a+r.da*t)%1179648=771 := by
        simp [Nat.add_mod,Nat.mul_mod,ha,hd]
      have phase2048 : (r.a+r.da*t)%2048=771 := by
        calc
          (r.a+r.da*t)%2048 = ((r.a+r.da*t)%1179648)%2048 :=
            (Nat.mod_mod_of_dvd _ (by decide)).symm
          _=771 := by rw [phaseD]
      have notA : (r.a+r.da*t)%2048≠683 := by omega
      have notG : (r.a+r.da*t)%2048≠1365 := by omega
      rw [hw]
      simp [weight,notA,notG,phaseD]
  exact ⟨safe,downLine r.a r.da r.b r.db r.w t wa wb h0 h1⟩

theorem payRow {r : Row} (t : Nat) (ih : IH (r.a+r.da*t))
    (h : checked r=true) : Transfer (r.b+r.db*t) := by
  obtain ⟨safe,down⟩ := row r h t
  exact pay ih safe down

theorem pathConv {x y k o cost : Nat} {word : String}
    (p : Path x k y o cost word) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

theorem meeting {x y z k l o p b e : Nat} {w v : String}
    (left : Path x k z o b w) (right : Path y l z p e v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

end P53Three
