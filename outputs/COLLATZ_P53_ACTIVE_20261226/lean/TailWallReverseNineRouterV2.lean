import TailWallReverseNineFlipV2
import TailTerminalReverseTwoResidue
import TailTerminalReverseTwoRouter
namespace TailWallReverseNineRouterV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Port (a b : Nat) := Converges a→Converges b
def Reverse9 (q : Nat) := Port (9*q+2) q

theorem shiftPort (a b c d k : Nat) (L : orbit a k=c) (R : orbit b k=d) :
    Port a b ↔ Port c d := by
  constructor
  · intro H hc
    have Hc : Converges a := (converges_shift a k).mp (by rwa [L])
    have Hd := (converges_shift b k).mpr (H Hc)
    rwa [R] at Hd
  · intro H ha
    have hc := (converges_shift a k).mpr ha
    rw [L] at hc
    exact (converges_shift b k).mp (by rw [R]; exact H hc)
theorem row6 (v : Nat) :
    Reverse9 (6+64*v) ↔ Port (26+243*v) (1+9*v) := by
  have L := meet_sound ⟨56,576⟩ 6 ⟨26,243⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨6,64⟩ 6 ⟨1,9⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(6+64*v)+2) (6+64*v) ↔ _
  rw [show 9*(6+64*v)+2=56+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row14 (v : Nat) :
    Reverse9 (14+64*v) ↔ Port (2+9*v) (20+81*v) := by
  have L := meet_sound ⟨128,576⟩ 6 ⟨2,9⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨14,64⟩ 6 ⟨20,81⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(14+64*v)+2) (14+64*v) ↔ _
  rw [show 9*(14+64*v)+2=128+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row22 (v : Nat) :
    Reverse9 (22+64*v) ↔ Port (29+81*v) (10+27*v) := by
  have L := meet_sound ⟨200,576⟩ 6 ⟨29,81⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨22,64⟩ 6 ⟨10,27⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(22+64*v)+2) (22+64*v) ↔ _
  rw [show 9*(22+64*v)+2=200+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row30 (v : Nat) :
    Reverse9 (30+64*v) ↔ Port (13+27*v) (40+81*v) := by
  have L := meet_sound ⟨272,576⟩ 6 ⟨13,27⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨30,64⟩ 6 ⟨40,81⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(30+64*v)+2) (30+64*v) ↔ _
  rw [show 9*(30+64*v)+2=272+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row38 (v : Nat) :
    Reverse9 (38+64*v) ↔ Port (49+81*v) (17+27*v) := by
  have L := meet_sound ⟨344,576⟩ 6 ⟨49,81⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨38,64⟩ 6 ⟨17,27⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(38+64*v)+2) (38+64*v) ↔ _
  rw [show 9*(38+64*v)+2=344+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row46 (v : Nat) :
    Reverse9 (46+64*v) ↔ Port (20+27*v) (20+27*v) := by
  have L := meet_sound ⟨416,576⟩ 6 ⟨20,27⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨46,64⟩ 6 ⟨20,27⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(46+64*v)+2) (46+64*v) ↔ _
  rw [show 9*(46+64*v)+2=416+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row54 (v : Nat) :
    Reverse9 (54+64*v) ↔ Port (23+27*v) (71+81*v) := by
  have L := meet_sound ⟨488,576⟩ 6 ⟨23,27⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨54,64⟩ 6 ⟨71,81⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(54+64*v)+2) (54+64*v) ↔ _
  rw [show 9*(54+64*v)+2=488+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem row62 (v : Nat) :
    Reverse9 (62+64*v) ↔ Port (80+81*v) (242+243*v) := by
  have L := meet_sound ⟨560,576⟩ 6 ⟨80,81⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨62,64⟩ 6 ⟨242,243⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  change Port (9*(62+64*v)+2) (62+64*v) ↔ _
  rw [show 9*(62+64*v)+2=560+576*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem direct46 (v : Nat) : Reverse9 (46+64*v) :=
  (row46 v).mpr (fun h => h)
theorem flip14 (v : Nat) : Reverse9 (14+64*v) ↔ Transfer (3*v) :=
  TailWallReverseNineFlipV2.flip v

theorem direct30 (v : Nat) : Reverse9 (30+64*(2*v)) := by
  apply (row30 (2*v)).mpr
  have L := meet_sound ⟨13,54⟩ 1 ⟨20,81⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨40,162⟩ 1 ⟨20,81⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  rw [show 13+27*(2*v)=13+54*v by omega,show 40+81*(2*v)=40+162*v by omega]
  exact (shiftPort _ _ _ _ _ L R).mpr (fun h => h)

theorem flip30 (v : Nat) : Reverse9 (30+64*(1+2*v)) ↔ Transfer (6+9*v) := by
  rw [row30]
  have L := meet_sound ⟨40,54⟩ 1 ⟨20,27⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨121,162⟩ 1 ⟨182,243⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  rw [show 13+27*(1+2*v)=40+54*v by omega,show 40+81*(1+2*v)=121+162*v by omega]
  change Port (40+54*v) (121+162*v) ↔ Port (3*(6+9*v)+2) (27*(6+9*v)+20)
  rw [show 3*(6+9*v)+2=20+27*v by omega,show 27*(6+9*v)+20=182+243*v by omega]
  exact shiftPort _ _ _ _ _ L R

theorem forwardPlusTwo (u : Nat) (hu : u%3=2) :
    Port u (3*u+2) ∨
    ∃ k d j, 0<d ∧ d%2=1 ∧ u+1=2^k*d ∧ 3^k*d=12*j+9 ∧
      (Port u (3*u+2) ↔ Transfer j) := by
  obtain ⟨k,d,hd,od,e⟩ := TailTerminalReverseTwoRouter.factor2 (u+1) (by omega)
  have eu : u=2^k*d-1 := by omega
  have odd : (3^k*d)%2=1 := by rw [Nat.mul_mod,od,Nat.pow_mod];simp
  let q := (3^k*d)/4
  have cases : 3^k*d%4=3 ∨ 3^k*d%4=1 := by omega
  rcases cases with H|H
  · have eq : 3^k*d=4*q+3 := by unfold q;omega
    obtain ⟨L,R⟩ := TailTerminalPlusTwo.direct k d q hd eq
    rw [←eu] at L R
    exact Or.inl ((shiftPort _ _ _ _ _ L R).mpr (fun h => h))
  · have eq : 3^k*d=4*q+1 := by unfold q;omega
    have res := TailTerminalReverseTwoResidue.returnResidue u k d q hu e eq
    let j := q/3
    have qeq : q=3*j+2 := by unfold j;omega
    obtain ⟨L,R⟩ := TailTerminalPlusTwo.ret k d q hd eq
    rw [←eu,qeq] at L R
    refine Or.inr ⟨k,d,j,hd,od,e,by omega,?_⟩
    change Port u (3*u+2) ↔ Port (3*j+2) (27*j+20)
    rw [show 27*j+20=9*(3*j+2)+2 by omega]
    exact shiftPort _ _ _ _ _ L R

theorem lowRank (u outer k d j : Nat) (hk : k≤7) (e : u+1=2^k*d)
    (eq : 3^k*d=12*j+9) (he : j%2=0) (ho : 2*u+2≤outer) :
    newRank j<newRank outer := by
  have H : 3^k≤18*2^k := by
    have E : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7 := by omega
    rcases E with H|H|H|H|H|H|H|H <;> subst k <;> decide
  have LE := Nat.mul_le_mul_right d H
  rw [Nat.mul_assoc,←e,eq] at LE
  have h := TailWallMod3GapR0.rawEven j he
  have b := Nat.mul_le_mul_right (2*outer+1)
    (AutoRank.baseBound (fun g => decide (outer%g.m=g.r)) weights522)
  have raw : 2*outer+1≤newRank outer := by
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using b
  exact Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (by omega) raw)
end TailWallReverseNineRouterV2
