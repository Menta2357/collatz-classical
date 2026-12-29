import ShadowBurdaRational13StrictNetV2
namespace ShadowBurdaRational13StrictLow
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13 ShadowBurdaRational13Strict
open P53Balance (newRank)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def start (q : Nat) (e : Row) : Nat :=
  (16^q+4-13*e.base.a+13*e.base.d-1)/(13*e.base.d)
def good (q : Nat) (e : Row) : Prop :=
  let B:=16^q
  let N:=3^(q-5)
  let m:=start q e
  (m=0 ∨ 13*e.base.at (m-1)<B+4) ∧
  ((2*3268581+1)*13*B+2*42467328*13*N*e.base.at m) <
    13*B*(2*e.root.at m+1)+2*42467328*(4*N+B) ∧
  2*42467328*13*N*e.base.d≤13*B*2*e.root.d
instance (q : Nat) (e : Row) : Decidable (good q e) := by unfold good; infer_instance

theorem minT (q : Nat) (e : Row) (t : Nat) (ok : good q e)
    (E : 16^q+4≤13*e.base.at t) : start q e≤t := by
  by_cases h : start q e≤t
  · exact h
  · have H := ok.1
    rcases H with h0|h1
    · omega
    · have h2 : t≤start q e-1 := by omega
      have m := Nat.mul_le_mul_left e.base.d h2
      have mb := Nat.add_le_add_left m e.base.a
      change e.base.at t≤e.base.at (start q e-1) at mb
      omega



theorem maximum7 (e : Row) (t u w l : Nat) (ok : good 7 e)
    (E : 13*e.base.at t=4+16^7*u) (R : 13*w=4+3^7*u)
    (W : w=19+243*l) :
    2*(3268581+42467328*l)+1<newRank (e.root.at t) := by
  have up : 0<u := by omega
  have base : 16^7+4≤13*e.base.at t := by omega
  have mt := minT 7 e t ok base
  let m:=start 7 e
  let n:=t-m
  have T : t=m+n := by unfold n m; omega
  have H0 := ok.2.1
  have H1 := Nat.mul_le_mul_right n ok.2.2
  change (9937354752*e.base.d)*n≤(6979321856*e.root.d)*n at H1
  rw [Nat.mul_assoc,Nat.mul_assoc] at H1
  have L : e.base.at t=e.base.at m+e.base.d*n := by rw [T]; simp [Prog.at,Nat.mul_add,Nat.add_assoc]
  have A : e.root.at t=e.root.at m+e.root.d*n := by rw [T]; simp [Prog.at,Nat.mul_add,Nat.add_assoc]
  have H0' : 22812482301067264+9937354752*e.base.at m <
      6979321856*e.root.at m+22799479660871680 := by
    change ((2*3268581+1)*13*16^7+2*42467328*13*3^(7-5)*e.base.at m) <
      13*16^7*(2*e.root.at m+1)+2*42467328*(4*3^(7-5)+16^7) at H0
    omega
  have Z : 13*268435456*(2*(3268581+42467328*l)+1) <
    13*268435456*(2*e.root.at t+1) := by
    rw [L] at E
    rw [A]
    omega
  have lo := ShadowBurdaRational13Low.raw (e.root.at t)
  omega

theorem maximum6 (e : Row) (t u w l : Nat) (ok : good 6 e)
    (E : 13*e.base.at t=4+16^6*u) (R : 13*w=4+3^6*u)
    (W : w=19+243*l) :
    2*(3268581+42467328*l)+1<newRank (e.root.at t) := by
  have up : 0<u := by omega
  have base : 16^6+4≤13*e.base.at t := by omega
  have mt := minT 6 e t ok base
  let m:=start 6 e
  let n:=t-m
  have T : t=m+n := by unfold n m; omega
  have H0 := ok.2.1
  have H1 := Nat.mul_le_mul_right n ok.2.2
  change (3312451584*e.base.d)*n≤(436207616*e.root.d)*n at H1
  rw [Nat.mul_assoc,Nat.mul_assoc] at H1
  have L : e.base.at t=e.base.at m+e.base.d*n := by rw [T]; simp [Prog.at,Nat.mul_add,Nat.add_assoc]
  have A : e.root.at t=e.root.at m+e.root.d*n := by rw [T]; simp [Prog.at,Nat.mul_add,Nat.add_assoc]
  have H0' : 1425780143816704+3312451584*e.base.at m <
      436207616*e.root.at m+1424968306917376 := by
    change ((2*3268581+1)*13*16^6+2*42467328*13*3^(6-5)*e.base.at m) <
      13*16^6*(2*e.root.at m+1)+2*42467328*(4*3^(6-5)+16^6) at H0
    omega
  have Z : 13*16777216*(2*(3268581+42467328*l)+1) <
    13*16777216*(2*e.root.at t+1) := by
    rw [L] at E
    rw [A]
    omega
  have lo := ShadowBurdaRational13Low.raw (e.root.at t)
  omega

theorem allPaid (e : Row) (em : e∈entries) (t q u w : Nat)
    (hq : q=6 ∨ q=7) (ok : good q e)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u)
    (get : StrictGet (e.root.at t)) : Transfer (e.root.at t) := by
  obtain ⟨l,L3,W,pay⟩ := ShadowBurdaRational13Low.lower e em t q u w (by omega) E R
  apply pay
  apply allEight _ l L3 _ get
  rcases hq with h|h
  · subst q; exact maximum6 e t u w l ok E R W
  · subst q; exact maximum7 e t u w l ok E R W
theorem census : ((entries.filter (fun e => decide (good 7 e))).length=45) ∧
    ((entries.filter (fun e => decide (good 6 e))).length=28) := by decide +kernel
theorem netCensus : ((entries.filter (fun e => decide (good 7 e ∧ ¬ShadowBurdaRational13Low.good 7 e))).length=17) ∧
    ((entries.filter (fun e => decide (good 6 e ∧ ¬ShadowBurdaRational13Low.good 6 e))).length=25) := by decide +kernel
end ShadowBurdaRational13StrictLow
