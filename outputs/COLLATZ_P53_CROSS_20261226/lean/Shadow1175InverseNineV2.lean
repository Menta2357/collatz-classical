import Shadow1175DifferenceFourMinus

namespace Shadow1175InverseNineV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175DifferenceFourSelectorV2 (param index)
open Shadow1175Cut19BarrierV2 (root)
open Shadow1175Inverse1607 (z)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def w (k : Nat) : Nat := 6+16*k
def q (k : Nat) : Nat := 506569406531497952+1350851717672992089*k

theorem shape (k : Nat) : 27*param (w k)+26=16*q k := by
  dsimp [param,w,q]
  omega

theorem inverseOfTerminal (n : Nat) (hn : 0<n)
    (terminal : Converges (9*n-1) → Converges n) :
    Converges (16*n-4) → Converges (16*n) := by
  have l := shift_meet ⟨12,16⟩ 4 ⟨8,9⟩ 0 (by decide +kernel) (n-1)
  have r := shift_meet ⟨0,1⟩ 0 ⟨0,16⟩ 4 (by decide +kernel) n
  dsimp [Prog.at] at l r
  rw [show 12+16*(n-1)=16*n-4 by omega,show 8+9*(n-1)=9*n-1 by omega] at l
  simp only [Nat.zero_add,Nat.one_mul] at r
  exact fun H => r (terminal (l H))

theorem transferOfTerminal (k : Nat)
    (terminal : Converges (9*q k-1) → Converges (q k)) : Transfer (index (w k)) := by
  have e := shape k
  have L : 27*param (w k)+22=16*q k-4 := by omega
  have eq : z.at (8*w k)=8*param (w k)+7 := by
    dsimp [z,Prog.at,param]
    omega
  obtain ⟨hl,hr⟩ := Shadow1175DifferenceFour.differenceFour (param (w k))
  have bridge : Converges (3*z.at (8*w k)-2) → Converges (z.at (8*w k)) := by
    rw [eq]
    intro H
    have H' := (converges_shift _ 3).mpr H
    rw [hl,L] at H'
    apply (converges_shift _ 3).mp
    rw [hr,e]
    exact inverseOfTerminal (q k) (by unfold q; omega) terminal H'
  have I : root.at (65536*(8*w k))=index (w k) := by
    dsimp [root,Prog.at,index]
    omega
  rw [←I]
  exact Shadow1175DifferenceFourProgression.bridge _ bridge

private def leftClass (r : Nat) : Prog :=
  ⟨9*q r-1,9*1350851717672992089*65536⟩
private def rightClass (r : Nat) : Prog :=
  ⟨q r,1350851717672992089*65536⟩

def Guard (k : Nat) : Prop :=
  meet (leftClass (k%65536)) 16 (rightClass (k%65536)) 16=true

private theorem leftAt (r t : Nat) :
    (leftClass r).at t=9*q (r+65536*t)-1 := by
  dsimp [leftClass,Prog.at,q]
  omega
private theorem rightAt (r t : Nat) :
    (rightClass r).at t=q (r+65536*t) := by
  dsimp [rightClass,Prog.at,q]
  omega

theorem transfer (k : Nat) (g : Guard k) : Transfer (index (w k)) := by
  have H := meet_sound (leftClass _) 16 (rightClass _) 16 g (k/65536)
  rw [leftAt,rightAt,Nat.mod_add_div] at H
  apply transferOfTerminal k
  intro l
  have t := (converges_shift _ 16).mpr l
  rw [H] at t
  exact (converges_shift _ 16).mp t

theorem pointMeet :
    orbit (9*q 0-1) 207=425 ∧ orbit (q 0) 299=425 := by
  exact ⟨meet_sound ⟨4559124658783481567,0⟩ 207 ⟨425,0⟩ 0 (by decide +kernel) 0,
    meet_sound ⟨506569406531497952,0⟩ 299 ⟨425,0⟩ 0 (by decide +kernel) 0⟩

theorem point : Transfer (index 6) := by
  change Transfer (index (w 0))
  apply transferOfTerminal 0
  intro H
  have H' := (converges_shift (9*q 0-1) 207).mpr H
  rw [pointMeet.1] at H'
  apply (converges_shift (q 0) 299).mp
  rwa [pointMeet.2]

theorem outside80 (k : Nat) : w k%16384≠10 := by
  unfold w
  omega

theorem outsideAdaptive (k : Nat) : ¬Shadow1175DifferenceFourAdaptiveV3.Guard (w k) := by
  rintro ⟨h,b,_,e,_⟩
  have e' : 16*q k+4=2^(h+3)*b := by have H := shape k; omega
  rw [Nat.pow_add] at e'
  have E : 16*q k+4=8*(2^h*b) := by
    rw [e']
    change 2^h*8*b=8*(2^h*b)
    ac_rfl
  omega

theorem outsideMinus (k : Nat) : ¬Shadow1175DifferenceFourMinus.Guard (w k) := by
  rintro ⟨h,b,e,H⟩
  rw [shape] at e
  cases h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e H
    unfold ReverseQ64.Terminal at H
    omega
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 b,←Nat.mul_assoc] at e
    omega

theorem pointOutsideFixed : ¬Shadow1175DifferenceFourSelectorV2.Guard 6 := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  decide +kernel

theorem sample (t : Nat) : Guard (129+65536*t) := by
  unfold Guard
  rw [show (129+65536*t)%65536=129 by omega]
  decide +kernel

theorem sampleOutsideFixed : ¬Shadow1175DifferenceFourSelectorV2.Guard (w 129) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  decide +kernel

end Shadow1175InverseNineV2
