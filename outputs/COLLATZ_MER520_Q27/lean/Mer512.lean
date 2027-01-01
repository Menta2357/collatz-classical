import Mer510

namespace Mer512
open TerrasClock (orbit orbit_add oddCount)
set_option maxHeartbeats 1500000

theorem close11 (s : Nat) :
    orbit (1+(390+2048*s)) 11=47+243*s ∧
    orbit (2+3*(390+2048*s)) 11=47+243*s := by
  have seeds : orbit 391 11=47 ∧ orbit 1172 11=47 ∧
      oddCount 391 11=5 ∧ oddCount 1172 11=4 := by decide +kernel
  obtain ⟨hl,hr,pl,pr⟩ := seeds
  rw [show 1+(390+2048*s)=391+2^11*s by omega,
      show 2+3*(390+2048*s)=1172+2^11*(3*s) by omega,
      Power261.liftOrbit,Power261.liftOrbit,hl,hr,pl,pr]
  constructor <;> omega

theorem return13 (s : Nat) :
    orbit (1+(5510+8192*s)) 13=1+(163+243*s) ∧
    orbit (2+3*(5510+8192*s)) 13=2+3*(163+243*s) := by
  have seeds : orbit 5511 13=164 ∧ orbit 16532 13=491 ∧
      oddCount 5511 13=5 ∧ oddCount 16532 13=5 := by decide +kernel
  obtain ⟨hl,hr,pl,pr⟩ := seeds
  rw [show 1+(5510+8192*s)=5511+2^13*s by omega,
      show 2+3*(5510+8192*s)=16532+2^13*(3*s) by omega,
      Power261.liftOrbit,Power261.liftOrbit,hl,hr,pl,pr]
  constructor <;> omega

theorem return14 (s : Nat) :
    orbit (1+(7558+16384*s)) 14=1+(336+729*s) ∧
    orbit (2+3*(7558+16384*s)) 14=2+3*(336+729*s) := by
  have seeds : orbit 7559 14=337 ∧ orbit 22676 14=1010 ∧
      oddCount 7559 14=6 ∧ oddCount 22676 14=6 := by decide +kernel
  obtain ⟨hl,hr,pl,pr⟩ := seeds
  rw [show 1+(7558+16384*s)=7559+2^14*s by omega,
      show 2+3*(7558+16384*s)=22676+2^14*(3*s) by omega,
      Power261.liftOrbit,Power261.liftOrbit,hl,hr,pl,pr]
  constructor <;> omega

inductive Accept : Nat → Nat → Prop where
  | leaf5 (v : Nat) : Accept (22+32*v) 5
  | leaf11 (v : Nat) : Accept (390+2048*v) 11
  | step2 (s l : Nat) : Accept (3*s) l → Accept (4*s) (2+l)
  | step13 (s l : Nat) : Accept (163+243*s) l → Accept (5510+8192*s) (13+l)
  | step14 (s l : Nat) : Accept (336+729*s) l → Accept (7558+16384*s) (14+l)

theorem sound {r l : Nat} (a : Accept r l) :
    orbit (1+r) l=orbit (2+3*r) l := by
  induction a with
  | leaf5 v => exact (Mer510.close5 v).1.trans (Mer510.close5 v).2.symm
  | leaf11 v => exact (close11 v).1.trans (close11 v).2.symm
  | step2 s l _ ih =>
    rw [orbit_add _ 2,orbit_add _ 2,(Mer399Renew.block s).1,(Mer399Renew.block s).2]
    exact ih
  | step13 s l _ ih =>
    rw [orbit_add _ 13,orbit_add _ 13,(return13 s).1,(return13 s).2]
    exact ih
  | step14 s l _ ih =>
    rw [orbit_add _ 14,orbit_add _ 14,(return14 s).1,(return14 s).2]
    exact ih

theorem descent (s : Nat) :
    (0<4*s → 3*s<4*s) ∧ 163+243*s<5510+8192*s ∧
    336+729*s<7558+16384*s := by omega

theorem positive {r l : Nat} (a : Accept r l) : 0<r := by
  induction a <;> omega

theorem phase {r l : Nat} (a : Accept r l) (h : r%4=2) : r%16=6 := by
  cases a <;> omega

end Mer512
