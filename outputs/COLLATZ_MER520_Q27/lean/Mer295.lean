import Core295
import K2Mer291

namespace Mer295
open TerrasClock (orbit orbit_add oddCount oddCount_add)
open Mer273 (I J high q highHit highBook yContact)
open Mer273.Rest (F row win)
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (X Y Converges Transfer converges_shift)
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1500

def i (n : Nat) := I (high (t n))
def j (n : Nat) := J (high (t n))
def Retained (w : Nat) := LiveNow w ∧ ¬K2Mer291.Updated w

theorem seed : q t0=Q s0 := by decide +kernel

theorem line (n : Nat) : q (t n)=Q (s n) := by
  have e : Mer273.q0+3^292*t0=212302+2^18*s0 := seed
  unfold t q Q s
  rw [Nat.mul_add (3^292),←Nat.add_assoc,e,
    Nat.mul_left_comm (3^292) (2^198),Nat.mul_add (2^18),←Nat.add_assoc,
    ←Nat.mul_assoc (2^18) (2^180),←Nat.pow_add]

theorem line197 (k : Nat) : q (t197 k)=Q (s197 k) := by
  have e : Mer273.q0+3^292*t0=212302+2^18*s0 := seed
  unfold t197 q Q s197
  rw [Nat.mul_add (3^292),←Nat.add_assoc,e,
    Nat.mul_left_comm (3^292) (2^197),Nat.mul_add (2^18),←Nat.add_assoc,
    ←Nat.mul_assoc (2^18) (2^179),←Nat.pow_add]

theorem oddMutant (k : Nat) :
    Height267.Exact 179 (9*b197 (2*k+1)+7) := by
  rw [Height267.exactMod,mutantMod,show (2*k+1)%2=1 by omega,Nat.mul_one]

/-- La clase de 198 bits es necesaria para esta hipótesis de altura
    entre todos los parámetros que producen la rama Q. -/
theorem selector {w z : Nat} (e : q w=Q z) :
    2^180 ∣ 9*aux z+7 ↔ w%2^198=t0 := by
  constructor
  · intro dv
    have d0 : 2^180 ∣ 9*aux s0+7 := Nat.dvd_of_mod_eq_zero base.2.2.2.2.1
    have E := dv.modEq_zero_nat.trans d0.modEq_zero_nat.symm
    have H := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^180) 9)
      (Nat.ModEq.add_right_cancel' 7 E)
    unfold aux at H
    have Z := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^180) 6561)
      (Nat.ModEq.add_left_cancel' 5313 H)
    have M : Nat.ModEq (2^198) (q w) (q t0) := by
      rw [e,seed,show (2:Nat)^198=2^18*2^180 by decide +kernel]
      exact (Z.mul_left' (2^18)).add_left 212302
    unfold q at M
    have W := Nat.ModEq.cancel_left_of_coprime
      (by decide +kernel : Nat.Coprime (2^198) (3^292))
      (Nat.ModEq.add_left_cancel' Mer273.q0 M)
    exact (show w%2^198=t0%2^198 from W).trans (Nat.mod_eq_of_lt base.1)
  · intro ph
    let n := w/2^198
    have form : t n=w := by
      unfold t n
      rw [←ph,Nat.mod_add_div]
    have same : Q z=Q (s n) := by rw [←e,←line,form]
    have zz : z=s n := Nat.eq_of_mul_eq_mul_left (by decide : 0<2^18)
      (Nat.add_left_cancel same)
    rw [zz]
    exact (facts n).2.1

theorem origins : Function.Injective i := by
  intro m n e
  have same : t m=t n := Mer272R.distinct (show Mer272R.A (t m)=Mer272R.A (t n) from e)
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2^198) (Nat.add_left_cancel same)

theorem book (n : Nat) : 9*i n+7=2^399*Q (s n) := by
  unfold i
  rw [highBook,line]

theorem xBook (n : Nat) : 3*X (i n)+1=2^399*Q (s n) ∧ oddCount (X (i n)) 399=1 := by
  refine ⟨?_,(Mer273.countsHigh (t n)).1⟩
  rw [←book]
  unfold X
  omega

theorem cut (n : Nat) :
    orbit (X (i n)) 399=Q (s n) ∧ orbit (X (j n)) 849=F (Q (s n)) := by
  unfold i j F
  rw [(highHit _).1,(highHit _).2,line]
  exact ⟨rfl,rfl⟩

theorem hit (n : Nat) :
    orbit (X (i n)) 417=X (b n) ∧ orbit (X (j n)) 867=Y (b n) ∧
    orbit (Y (j n)) 450=Y (i n) := by
  have h := returns Power261.liftOrbit (s n)
  rw [show 417=399+18 by decide,show 867=849+18 by decide,
      orbit_add _ 399,orbit_add _ 849,(cut n).1,(cut n).2]
  exact ⟨h.1.trans (target _).1,h.2.trans (target _).2,yContact _⟩

theorem counts (n : Nat) :
    oddCount (X (i n)) 417=10 ∧ oddCount (X (j n)) 867=298 := by
  have c := Mer273.countsHigh (t n)
  have cq : oddCount (Q (s n)) 18=9 :=
    (R370Cut149.liftOrbit 18 212302 (s n)).1.trans trace18.2.1
  have cf : oddCount (F (Q (s n))) 18=9 := by
    unfold Q
    rw [Mer273.Rest.Fshift,(R370Cut149.liftOrbit _ _ _).1,trace18.2.2.2]
  rw [show 417=399+18 by decide,show 867=849+18 by decide,
      oddCount_add _ 399,oddCount_add _ 849,(cut n).1,(cut n).2,cq,cf]
  unfold i j
  rw [c.1,c.2]
  exact ⟨rfl,rfl⟩

theorem height (n : Nat) : Height267.Exact (399+1) (9*i n+7) := by
  have m : Q (s n)%4=2 := by unfold Q; omega
  rw [Height267.exactMod,book,Nat.add_assoc 399 1 1,Nat.pow_add 2 399 (1+1),
      Nat.mul_mod_mul_left,show (2:Nat)^(1+1)=4 by decide,m]
  decide +kernel

theorem noPower (n m : Nat) : orbit (F (q (t n))) (1+1)≠2^m := by
  rw [line]
  exact guardOff Power261.liftOrbit _ m

theorem noGuard (n : Nat) : ¬K2Mer276.G (high (t n)) := by
  intro g
  obtain ⟨m,e⟩ := Mer273.Rest.guardClock (t:=t n) (e:=1) (height n) g
  exact noPower n m e

theorem win63 (u : Nat) : win 63 u=3135+4096*u := by
  unfold win Mer273.Rest.atStep
  rw [show Mer273.Rest.start (row 63).good (row 63).k=3135 by decide +kernel,
      show (row 63).k=12 by decide +kernel]
  rfl

theorem off288 (n : Nat) : ¬Mer288.Selected (t n) := by
  unfold Mer288.Selected
  rw [(phases n).2.1]
  decide +kernel

theorem origin (n : Nat) : Retained (i n) := by
  have ph := (phases n).2.1
  have old := Mer273.Rest.fresh (t:=t n) (e:=1) (by omega) (height n) (noPower n)
  refine ⟨old.1.1,?_⟩
  rintro ((prior | ⟨u,h,eq⟩ | ⟨r,v,hr,ne,eq⟩) | ⟨u,sel,eq⟩)
  · exact old.1.2 prior
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A u from eq)
    have p := Mer272R.phase h
    rw [←same] at p
    omega
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A (win r v) from eq)
    have p := (K2Mer285.gainWin hr ne v).1
    rw [←same] at p
    have rr : r=63 := by omega
    rw [rr,win63] at same
    omega
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A u from eq)
    exact off288 n (same.symm ▸ sel)

theorem late {w : Nat} (up : K2Mer291.Updated w) :
    GGComp2957.Updated w ∨ ∃ k, w=I k := by
  rcases up with ((((h|⟨u,e⟩)|⟨k,_,e⟩)|a)|⟨z,_,e⟩)
  · exact Or.inl h
  · exact Or.inr ⟨Power263.r u,e⟩
  · exact Or.inr ⟨k,e⟩
  · obtain ⟨z,e⟩ := K2Mer285.image a
    exact Or.inr ⟨high z,e⟩
  · exact Or.inr ⟨high z,e⟩

theorem separate (n k : Nat) : b n≠I k := by
  intro eq
  have tr := (phases n).2.2.2.2.1
  rw [eq,show I k%81=15 from (Power263.indexAP k).1] at tr
  contradiction

theorem retainedB (n : Nat) : Retained (b n) := by
  obtain ⟨size,dv,mod27⟩ := facts n
  have h := Mer272Mask.residual (b n) size dv mod27
  refine ⟨h.1,fun u => ?_⟩
  rcases late u with prior|⟨k,eq⟩
  · exact h.2 prior
  · exact separate n k eq

theorem retainedJ (n : Nat) : Retained (j n) := K2Mer291.retained (high (t n))

theorem weights (n : Nat) :
    AutoRank.wt weights522 (i n)=1 ∧ AutoRank.wt weights522 (j n)=1 ∧
    AutoRank.wt weights522 (b n)=1 := by
  have w := K2Mer276.weights (high (t n))
  exact ⟨w.1,w.2,Mer265.weight1137 (phases n).2.2.2.1⟩

theorem prices (n : Nat) : NewDown (i n) (b n) ∧ NewDown (i n) (j n) := by
  refine ⟨?_,Mer265.down (Power263.ap (high (t n)))⟩
  unfold NewDown newRank AutoRank.rank
  rw [(weights n).1,(weights n).2.2,Nat.one_mul,Nat.one_mul]
  exact small _ _ (book n)

theorem route (n : Nat) (hb : Transfer (b n)) (hj : Transfer (j n)) :
    Transfer (i n) := by
  intro hx
  have h := hit n
  have cx := (converges_shift (X (i n)) 417).mpr hx
  rw [h.1] at cx
  have cy : Converges (Y (b n)) := hb cx
  rw [←h.2.1] at cy
  have jx := (converges_shift (X (j n)) 867).mp cy
  have out := (converges_shift (Y (j n)) 450).mpr (hj jx)
  rw [h.2.2] at out
  exact out

theorem ready (n : Nat) :
    Retained (i n) ∧ Retained (b n) ∧ Retained (j n) ∧
    NewDown (i n) (b n) ∧ NewDown (i n) (j n) ∧
    (Transfer (b n) → Transfer (j n) → Transfer (i n)) :=
  ⟨origin n,retainedB n,retainedJ n,(prices n).1,(prices n).2,route n⟩

end Mer295
