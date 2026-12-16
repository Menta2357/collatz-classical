import Base0Immediate46
import Base65FiveResidual
namespace Base0RouteResidual
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620 Base0Immediate46 TerrasClock VecinosResiduals

def pivot (j : Nat) := 218496062+688747536*j
theorem pivotValue (j : Nat) : Base0Early620.J (G 11 (d j))=pivot j ∧ pivot j%16=14 := by
  unfold Base0Early620.J G d pivot; split <;> omega

theorem row823 (s : Nat) :
    Path (823+1024*s) 10 (587+729*s) 6 1121 "OOOEEOOOEE" ∧
    Path (9*(823+1024*s)+2) 10 (587+729*s) 4 959 "OEOEEEEOEO" := by
  constructor
  · exact liftPath (show Path 823 10 587 6 1121 "OOOEEOOOEE" by unfold Path; decide) s
  · have h := liftPath (show Path 7409 10 587 4 959 "OEOEEEEOEO" by unfold Path; decide) (9*s)
    rw [show 9*(823+1024*s)+2=7409+2^10*(9*s) by omega,show 587+729*s=587+3^4*(9*s) by omega]
    exact h

inductive ExitRow : Nat → Nat → Nat → Prop
  | old {x n z} : MixedPairDR.Exit x n z → ExitRow x n z
  | extra (s) : ExitRow (823+1024*s) 10 (587+729*s)

def Accepted (j clock z : Nat) : Prop :=
  ∃ x nd nr n, MixedPairDR.Route (pivot j) x nd nr ∧ ExitRow x n z ∧ clock=6*nd+7*nr+n

theorem meeting {j clock z} (p : Accepted j clock z) :
    orbit (X (w (aux j))) (26+clock)=z ∧ orbit (Y (w (aux j))) (26+clock)=z := by
  obtain ⟨x,nd,nr,n,route,row,rfl⟩ := p
  have bound : 6≤n := by cases row with
                          | extra => decide
                          | old e => cases e <;> decide
  have meet : MixedPairDR.Meet (pivot j) (6*nd+7*nr+n) z := by
    cases row with
    | old e => exact MixedPairDR.consume route e
    | extra s => exact MixedPairDR.transport route ⟨(row823 s).1.1,(row823 s).2.1⟩
  let L := 6*nd+7*nr+n
  change orbit (X (w (aux j))) (26+L)=z ∧ orbit (Y (w (aux j))) (26+L)=z
  have cuts := Base0Early620.cut (aux j) 11 (d j) (by decide) (exactOrder j).1 (exactOrder j).2
  rw [(pivotValue j).1] at cuts
  have right : orbit (X (a (aux j))) (13+L)=z := by
    rw [orbit_add,cuts.2]; exact meet.2
  have split : 13+L=17+(L-4) := by dsimp [L]; omega
  have eq : orbit (Y (a (aux j))) (13+L)=orbit (X (a (aux j))) (13+L) := by
    rw [split,orbit_add (Y _) 17,orbit_add (X _) 17,(auxX j).1,(auxY j).1]
  constructor
  · rw [orbit_add,cuts.1]; exact meet.1
  · rw [show 26+L=13+(13+L) by omega,orbit_add,(py _).1,eq,right]

def Excluded (i : Nat) := ∃ j clock z, i=w (aux j) ∧ Accepted j clock z
theorem transfer {i : Nat} (g : Excluded i) : Transfer i := by
  obtain ⟨j,c,z,rfl,p⟩ := g
  obtain ⟨l,r⟩ := meeting p
  intro hx
  have h := (converges_shift _ (26+c)).mpr hx
  rw [l,← r] at h
  exact (converges_shift _ _).mp h

def Remaining0 := ∀ i, LowRank i → Eligible0 i → ¬Excluded i → Transfer i
theorem restore : LowResidual0 ↔ Remaining0 := by
  constructor
  · exact fun b i r e _ => b i r e
  · intro rem i r e
    by_cases g : Excluded i
    · exact transfer g
    · exact rem i r e g

theorem equivalence : (∀ n : Nat, 0<n → Converges n) ↔
    (Remaining0 ∧ Base65FiveResidual.Remaining65) := by
  rw [Base65FiveResidual.convergence_iff_remaining,← Base0DRExit.remaining_iff,restore]

theorem accepted46 (s : Nat) : Accepted (3+4*s) 6 (963874127+1162261467*s) := by
  refine ⟨_,0,0,6,.stop _,.old ?_,rfl⟩
  have e := MixedPairDR.Exit.e46 (35699041+43046721*s)
  rw [show pivot (3+4*s)=46+64*(35699041+43046721*s) by unfold pivot; omega,
      show 963874127+1162261467*s=20+27*(35699041+43046721*s) by omega]
  exact e

theorem accepted30 (s : Nat) : Accepted (6+8*s) 7 (2753355341+3486784401*s) := by
  refine ⟨_,0,0,7,.stop _,.old ?_,rfl⟩
  have e := MixedPairDR.Exit.e30 (33992041+43046721*s)
  rw [show pivot (6+8*s)=30+128*(33992041+43046721*s) by unfold pivot; omega,
      show 2753355341+3486784401*s=20+81*(33992041+43046721*s) by omega]
  exact e

theorem acceptedDR (s : Nat) : Accepted (44525+524288*s) 23 (Base0DRExit.terminal s) := by
  refine ⟨Base0DRExit.afterDR s,1,1,10,?_,?_,rfl⟩
  · rw [show pivot (44525+524288*s)=Base0DRExit.initial s by unfold pivot Base0DRExit.initial; omega]
    exact Base0DRExit.route s
  · let k := (Base0DRExit.afterDR s)/1024
    rw [show Base0DRExit.afterDR s=823+1024*k by dsimp [k]; unfold Base0DRExit.afterDR; omega,
        show Base0DRExit.terminal s=587+729*k by dsimp [k]; unfold Base0DRExit.afterDR Base0DRExit.terminal; omega]
    exact .extra k

theorem control32 (s : Nat) : orbit (X (w (434796+524288*s))) 32=963874127+1162261467*s ∧
    orbit (Y (w (434796+524288*s))) 32=963874127+1162261467*s := by
  rw [show 434796+524288*s=aux (3+4*s) by unfold aux; omega]
  exact meeting (j:=3+4*s) (clock:=6) (z:=963874127+1162261467*s) (accepted46 s)

theorem control33 (s : Nat) : orbit (X (w (828012+1048576*s))) 33=2753355341+3486784401*s ∧
    orbit (Y (w (828012+1048576*s))) 33=2753355341+3486784401*s := by
  rw [show 828012+1048576*s=aux (6+8*s) by unfold aux; omega]
  exact meeting (j:=6+8*s) (clock:=7) (z:=2753355341+3486784401*s) (accepted30 s)

theorem control49 (s : Nat) : orbit (X (w (5836022380+68719476736*s))) 49=Base0DRExit.terminal s ∧
    orbit (Y (w (5836022380+68719476736*s))) 49=Base0DRExit.terminal s := by
  rw [show 5836022380+68719476736*s=aux (44525+524288*s) by unfold aux; omega]
  exact meeting (j:=44525+524288*s) (clock:=23) (z:=Base0DRExit.terminal s) (acceptedDR s)

end Base0RouteResidual
