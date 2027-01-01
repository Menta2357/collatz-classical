import ShadowBurdaRational13CRTV2
namespace ShadowBurdaRational13LowerV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaRational13
open P53Balance (newRank weights522 NewDown)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem boundRows : entries.all (fun e => decide (e.base.a≤e.root.a ∧ e.base.d≤e.root.d))=true := by decide +kernel
theorem weight472 : AutoRank.high weights522 472 2048=1 := by decide +kernel
theorem rank472 (s : Nat) : newRank (472+2048*s)≤2*(472+2048*s)+1 := by
  have H := AutoRank.upper weights522 472 2048 s
  rw [weight472] at H
  unfold newRank AutoRank.rank
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*(472+2048*s)+1) H
theorem raw (a : Nat) : 2*a+1≤newRank a := by
  have H := Nat.mul_le_mul_right (2*a+1)
    (AutoRank.baseBound (fun g => decide (a%g.m=g.r)) weights522)
  simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H

theorem lower (e : Row) (em : e∈entries) (t q u w : Nat) (hq : 6≤q)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u) :
    ∃ j : Nat, j%2048=472 ∧ j%3=1 ∧ NewDown (e.root.at t) j ∧
      (Transfer j → Transfer (e.root.at t)) := by
  let z := e.base.at t
  let i := e.root.at t
  have b := of_decide_eq_true (List.all_eq_true.mp boundRows e em)
  have zi : z≤i := Nat.add_le_add b.1 (Nat.mul_le_mul_right t b.2)
  have P : 4096*3^q≤16^q := by
    have H := Nat.pow_le_pow_right (by decide : 0<4) hq
    have B := Nat.mul_le_mul_right (3^q) H
    exact Nat.le_trans B (by rw [←Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide : 12≤16) q)
  have H := Nat.mul_le_mul_right u P
  rw [Nat.mul_assoc] at H
  change 13*z=4+16^q*u at E
  have wp : 0<w := by omega
  have small : 2048*w<z := by omega
  -- q≥6 imposes w≡19 mod81, equivalently 13w≡4 mod81.
  have q4 : 3^q=81*3^(q-4) := by
    rw [show (81:Nat)=3^4 by decide,←Nat.pow_add]; congr 1; omega
  have wr : w%81=19 := by
    rw [q4,Nat.mul_assoc] at R
    omega
  let s := w/81
  have W : w=19+81*s := by unfold s; omega
  let j := 472+2048*s
  have jr : j%2048=472 := by unfold j; omega
  have q5 : 3^q=243*3^(q-5) := by
    rw [show (243:Nat)=3^5 by decide,←Nat.pow_add]; congr 1; omega
  have j3 : j%3=1 := by
    rw [q5,Nat.mul_assoc,W] at R
    unfold j
    omega
  have eq : 81*j+680=2048*w := by rw [W]; unfold j; omega
  have rk := rank472 s
  have rw0 := raw i
  have down : NewDown i j := by
    unfold NewDown
    change newRank j≤2*j+1 at rk
    omega
  have L := eqConv ⟨1418,6144⟩ ⟨19,81⟩ 11 0 (by decide +kernel) s
  have rr := eqConv ⟨12764,55296⟩ ⟨505,2187⟩ 11 0 (by decide +kernel) s
  dsimp only [Prog.at] at L rr
  have LL : Converges (3*j+2) ↔ Converges w := by
    rw [W]
    rw [show 3*j+2=1418+6144*s by unfold j; omega]
    exact L
  have RR : Converges (27*j+20) ↔ Converges (27*w-8) := by
    rw [W]
    have a1 : 27*j+20=12764+55296*s := by unfold j; omega
    have a2 : 27*(19+81*s)-8=505+2187*s := by omega
    rw [a1,a2]
    exact rr
  have check := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at check
  have XL := eqConv (xp e.root) e.base e.k 0 check.1.1.1 t
  have YL := eqConv (yp e.root) (large e.base) e.k 0 check.1.1.2 t
  rw [xp_at] at XL
  rw [yp_at] at YL
  have pos := (of_decide_eq_true check.1.2).1
  have lg : (large e.base).at t=27*(e.base.at t)-8 := by
    simp only [large,Prog.at]; rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [lg] at YL
  obtain ⟨nx,ny⟩ := normalize q z u w E R
  refine ⟨j,jr,j3,down,?_⟩
  intro pay hx
  exact YL.mpr (ny.mpr (RR.mp (pay (LL.mpr (nx.mp (XL.mp hx))))))

theorem conditional (e : Row) (em : e∈entries) (t q u w : Nat) (hq : 6≤q)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u)
    (all : ∀ j, newRank j<newRank (e.root.at t) → Transfer j) : Transfer (e.root.at t) := by
  obtain ⟨j,_,_,down,pay⟩ := lower e em t q u w hq E R
  apply pay
  apply all
  unfold NewDown at down
  omega
end ShadowBurdaRational13LowerV2
