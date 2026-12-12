import Std

namespace Front4bNR65R1Entry

set_option maxHeartbeats 400000

def xAt (t : Nat) : Nat := 1067513564274790357520316259323+2^100*t
def uAt (t : Nat) : Nat := 72453313200290947116857402368+(139*2^89)*t
def vAt (t : Nat) : Nat := 628639+746496*t
def mAt (t : Nat) : Nat := 35698430195170019612995298291+3^60*t

private theorem affineForm (a b c t : Nat) : a*(b+c*t)=a*b+(a*c)*t := by
  rw [Nat.mul_add,Nat.mul_assoc]

theorem reserveEquation (t : Nat) : 139*xAt t+3767=2048*uAt t := by
  have base : 139*1067513564274790357520316259323+3767=2048*72453313200290947116857402368 := by decide
  have slope : (139:Nat)*2^100=2048*(139*2^89) := by decide
  simp only [xAt,uAt,affineForm]
  rw [←base,←slope]
  ac_rfl

theorem gateEquation (t : Nat) : 2187*uAt t=3072+834*8^26*vAt t := by
  have base : 2187*72453313200290947116857402368=3072+834*8^26*628639 := by decide
  have slope : (2187:Nat)*(139*2^89)=(834*8^26)*746496 := by decide
  simp only [uAt,vAt,affineForm]
  rw [base,slope]
  exact Nat.add_assoc _ _ _

theorem quotientEquation (t : Nat) : 18*9^26*vAt t=14+2^11*mAt t := by
  have base : (18:Nat)*9^26*628639=14+2^11*35698430195170019612995298291 := by decide
  have slope : (18:Nat)*9^26*746496=2^11*3^60 := by decide
  simp only [vAt,mAt,affineForm]
  rw [base,slope]
  exact Nat.add_assoc _ _ _

/-- Exact arithmetic book for the threshold quotient, with the same
    initial value xAt t used by the reserve and gate equations. -/
theorem priceBook (t : Nat) :
    2^100*mAt t=3^60*xAt t+262835541792196376770137829493 := by
  have base : (2:Nat)^100*35698430195170019612995298291=
      3^60*1067513564274790357520316259323+262835541792196376770137829493 := by decide
  simp only [mAt,xAt,affineForm]
  rw [base,Nat.mul_comm ((2:Nat)^100) (3^60)]
  ac_rfl

theorem numericalMargins :
    (2:Nat)^100<32*3^60 ∧ 34*3^60+262835541792196376770137829493<2^101 :=
  ⟨by decide,by decide⟩

/-- The original height band prices the quotient before any remaining
    factors of two are removed. -/
theorem quotientBand {N t : Nat} (positive : 1≤N)
    (lower : 32*N≤xAt t) (upper : xAt t<34*N) : N≤mAt t ∧ mAt t<2*N := by
  have lo : 2^100*N≤2^100*mAt t := calc
    _ ≤ (32*3^60)*N := Nat.mul_le_mul_right N (Nat.le_of_lt numericalMargins.1)
    _ = 3^60*(32*N) := by ac_rfl
    _ ≤ 3^60*xAt t := Nat.mul_le_mul_left _ lower
    _ ≤ 3^60*xAt t+262835541792196376770137829493 := Nat.le_add_right _ _
    _ = _ := (priceBook t).symm
  have hi : 2^100*mAt t<2^100*(2*N) := calc
    _ = 3^60*xAt t+262835541792196376770137829493 := priceBook t
    _ < 3^60*(34*N)+262835541792196376770137829493 :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left upper (Nat.pow_pos (by decide))) _
    _ ≤ 3^60*(34*N)+262835541792196376770137829493*N := by
      apply Nat.add_le_add_left
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 262835541792196376770137829493 positive
    _ = (34*3^60+262835541792196376770137829493)*N := by
      rw [Nat.add_mul]
      ac_rfl
    _ ≤ 2^101*N := Nat.mul_le_mul_right N (Nat.le_of_lt numericalMargins.2)
    _ = _ := by rw [Nat.pow_succ 2 100,Nat.mul_assoc]
  exact ⟨Nat.le_of_mul_le_mul_left lo (Nat.pow_pos (by decide)),
    Nat.lt_of_mul_lt_mul_left hi⟩

private theorem oddEntry (t : Nat) : (xAt t)%2=1 := by
  unfold xAt
  rw [Nat.add_mod,Nat.mul_mod ((2:Nat)^100) t 2]
  simp only [show (1067513564274790357520316259323:Nat)%2=1 by decide,
    show ((2:Nat)^100)%2=0 by decide,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.reduceMod]

/-- Arithmetic guards for R=1, L=26 and k=5. An incoming physical
    history at xAt t can be attached independently. -/
theorem entryGuards {N t : Nat} (large : 4831≤N)
    (lower : 32*N≤xAt t) (upper : xAt t<34*N) :
    (xAt t)%2=1 ∧ (4:Nat)≤26 ∧ 0<vAt t ∧ (4:Nat)^5%9=7 ∧
      139*xAt t+3767=2048*uAt t ∧
      2187*uAt t=3072+834*8^26*vAt t ∧
      18*9^26*vAt t=14+2^11*mAt t ∧
      N≤mAt t ∧ mAt t<2*N := by
  have vp : 0<vAt t := Nat.lt_of_lt_of_le (by decide : 0<628639) (Nat.le_add_right _ _)
  exact ⟨oddEntry t,by decide,vp,by decide,reserveEquation t,gateEquation t,quotientEquation t,
    quotientBand (Nat.le_trans (by decide : 1≤4831) large) lower upper⟩

end Front4bNR65R1Entry

#print axioms Front4bNR65R1Entry.reserveEquation
#print axioms Front4bNR65R1Entry.gateEquation
#print axioms Front4bNR65R1Entry.quotientEquation
#print axioms Front4bNR65R1Entry.priceBook
#print axioms Front4bNR65R1Entry.numericalMargins
#print axioms Front4bNR65R1Entry.quotientBand
#print axioms Front4bNR65R1Entry.entryGuards
