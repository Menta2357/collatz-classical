import R370BurdaStrictJoint
namespace NexoBurdaQ5
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaRational13
open P53Balance (newRank)
open ShadowBurdaRational13Strict (StrictGet allEight)
open ShadowBurdaRational13StrictLow (good start minT)
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem lower (e : Row) (em : e∈entries) (t u w l : Nat)
    (E : 13*e.base.at t=4+16^5*u) (R : 13*w=4+3^5*u)
    (Wl : w=19+243*l) :
    (Transfer (472+6144*l) → Transfer (e.root.at t)) := by
  let z := e.base.at t
  let i := e.root.at t
  let s := 3*l
  let j := 472+2048*s
  have W : w=19+81*s := by rw [Wl]; dsimp [s]; omega
  have J : j=472+6144*l := by dsimp [j,s]; omega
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
  obtain ⟨nx,ny⟩ := normalize 5 z u w E R
  intro pay hx
  rw [←J] at pay
  exact YL.mpr (ny.mpr (RR.mp (pay (LL.mpr (nx.mp (XL.mp hx))))))

theorem maximum5 (e : Row) (t u w l : Nat) (ok : good 5 e)
    (E : 13*e.base.at t=4+16^5*u) (R : 13*w=4+3^5*u)
    (W : w=19+243*l) :
    2*(3268581+42467328*l)+1<newRank (e.root.at t) := by
  have up : 0<u := by omega
  have base : 16^5+4≤13*e.base.at t := by omega
  have mt := minT 5 e t ok base
  let m:=start 5 e
  let n:=t-m
  have T : t=m+n := by unfold n m; omega
  have H0 := ok.2.1
  have H1 := Nat.mul_le_mul_right n ok.2.2
  change (1104150528*e.base.d)*n≤(27262976*e.root.d)*n at H1
  rw [Nat.mul_assoc,Nat.mul_assoc] at H1
  have L : e.base.at t=e.base.at m+e.base.d*n := by rw [T]; simp [Prog.at,Nat.mul_add,Nat.add_assoc]
  have A : e.root.at t=e.root.at m+e.root.d*n := by rw [T]; simp [Prog.at,Nat.mul_add,Nat.add_assoc]
  have H0' : 89111258988544+1104150528*e.base.at m <
      27262976*e.root.at m+89060795219968 := by
    change ((2*3268581+1)*13*16^5+2*42467328*13*3^(5-5)*e.base.at m) <
      13*16^5*(2*e.root.at m+1)+2*42467328*(4*3^(5-5)+16^5) at H0
    clear E R W up base mt T H1 L A
    omega
  have Z : 13*1048576*(2*(3268581+42467328*l)+1) <
    13*1048576*(2*e.root.at t+1) := by
    rw [L] at E
    rw [A]
    clear up base mt T H0 L A
    omega
  have lo := ShadowBurdaRational13Low.raw (e.root.at t)
  omega


theorem paid (e : Row) (em : e∈entries) (t u w l : Nat) (ok : good 5 e)
    (E : 13*e.base.at t=4+16^5*u) (R : 13*w=4+3^5*u)
    (W : w=19+243*l) (L3 : l%3=2) (get : StrictGet (e.root.at t)) : Transfer (e.root.at t) :=
  lower e em t u w l E R W (allEight _ l L3 (maximum5 e t u w l ok E R W) get)
theorem census : (entries.filter (fun e => decide (good 5 e))).length=3 := by decide +kernel
def Guard (i : Nat) : Prop := ∃ e : Row, e∈entries ∧ ∃ t u w l : Nat, i=e.root.at t ∧
  good 5 e ∧ 13*e.base.at t=4+16^5*u ∧ 13*w=4+3^5*u ∧ w=19+243*l ∧ l%3=2
theorem transfer (i : Nat) (g : Guard i) (get : StrictGet i) : Transfer i := by
  obtain ⟨e,em,t,u,w,l,rfl,ok,E,R,W,L3⟩ := g
  exact paid e em t u w l ok E R W L3 get
end NexoBurdaQ5
#print axioms NexoBurdaQ5.transfer
#print axioms NexoBurdaQ5.census
