import GapFiveAdaptive
import GapSkewFast103

namespace GapFiveAdaptiveCover
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted
open GapSkewFast103 (paid)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Good (u h d : Nat) : Prop :=
  2≤d ∧ 249322817956833+617673396283947*u=8^h*d ∧
  ((∃ v : Nat, 9^h*d=26+32*v) ∨ ∃ v : Nat, 9^h*d=18+64*v)

theorem localMiddle (u h d : Nat) (ok : Good u h d)
    (hj : Transfer (131330537853799+325358826026112*u)) :
    Converges (81*(32333225696+94143178827*(1653+4096*u))-109) →
      Converges (32333225696+94143178827*(1653+4096*u)) := by
  have l := shift_meet ⟨12607731633964778,31234447298506752⟩ 6
      (xp ⟨131330537853799,325358826026112⟩) 1 (by decide +kernel) u
  rw [xp_at] at l
  have r := shift_meet ⟨249322817956828,617673396283947⟩ 0
      ⟨155651007826727,385610460475392⟩ 12 (by decide +kernel) u
  have c := shift_meet (yp ⟨131330537853799,325358826026112⟩) 7
      ⟨249322817956823,617673396283947⟩ 0 (by decide +kernel) u
  rw [yp_at] at c
  change _ → Converges (249322817956823+617673396283947*u) at c
  change Converges (249322817956828+617673396283947*u) → _ at r
  let L : Nat := 249322817956823+617673396283947*u
  let R : Nat := 249322817956828+617673396283947*u
  rcases ok with ⟨hd,hx,he⟩
  have hL : L=8^h*d-10 := by unfold L; omega
  have hR : R=8^h*d-5 := by unfold R; omega
  have core : Converges L → Converges R := by
    intro cv
    rw [hL] at cv
    rw [hR]
    rcases he with ⟨v,e⟩|⟨v,e⟩
    · have hcv := (converges_shift _ (3*h+5)).mpr cv
      rw [GapFiveAdaptive.exit32 h d v hd e] at hcv
      exact (converges_shift _ (3*h+5)).mp hcv
    · have hcv := (converges_shift _ (3*h+6)).mpr cv
      rw [GapFiveAdaptive.exit64 h d v hd e] at hcv
      exact (converges_shift _ (3*h+6)).mp hcv
  have outerL : 81*(32333225696+94143178827*(1653+4096*u))-109 =
      12607731633964778+31234447298506752*u := by omega
  have outerR : 32333225696+94143178827*(1653+4096*u) =
      155651007826727+385610460475392*u := by omega
  change Converges (12607731633964778+31234447298506752*u) → _ at l
  change _ → Converges (155651007826727+385610460475392*u) at r
  rw [outerL,outerR]
  intro cv
  exact r (core (c (hj (l cv))))
#print axioms localMiddle

theorem cover3 (t h d : Nat) (ok : Good (2013+4608*t) h d)
    (ih : Salida545875.Restricted (441181204590203786323+1009714565912092213248*t)) : Transfer (441181204590203786323+1009714565912092213248*t) := by
  have hp := paid 441181204590203786323 1009714565912092213248 327539323664208627 749626735164162048 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega)
    (by intro w; omega) (by intro w; omega)
  have hc := GapSevenExit103.collapse (5117801932253259+11712917736940032*t)
  have h0 : 51+64*(5117801932253259+11712917736940032*t)=327539323664208627+749626735164162048*t := by omega
  have h1 : 103+128*(5117801932253259+11712917736940032*t)=131330537853799+325358826026112*(2013+4608*t) := by omega
  rw [h0,h1] at hc
  have middle := localMiddle (2013+4608*t) h d ok (hc hp)
  let v : Nat := 916322+2097152*t
  have eq : 178863074726995+481469424205824*v=441181204590203786323+1009714565912092213248*t := by unfold v; omega
  rw [←eq] at ih ⊢
  apply Entrada545875Between.reduce3 v _ ih
  have hL : 25495783736228+68630377364883*v=81*(32333225696+94143178827*(1653+4096*(2013+4608*t)))-109 := by unfold v; omega
  have hR : 314762762177+847288609443*v=32333225696+94143178827*(1653+4096*(2013+4608*t)) := by unfold v; omega
  rwa [hL,hR]
#print axioms cover3

theorem cover26 (t h d : Nat) (ok : Good (4061+13824*t) h d)
    (ih : Salida545875.Restricted (889943233884466992211+3029143697736276639744*t)) : Transfer (889943233884466992211+3029143697736276639744*t) := by
  have hp := paid 889943233884466992211 3029143697736276639744 660706761514947315 2248880205492486144 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega)
    (by intro w; omega) (by intro w; omega)
  have hc := GapSevenExit103.collapse (10323543148671051+35138753210820096*t)
  have h0 : 51+64*(10323543148671051+35138753210820096*t)=660706761514947315+2248880205492486144*t := by omega
  have h1 : 103+128*(10323543148671051+35138753210820096*t)=131330537853799+325358826026112*(4061+13824*t) := by omega
  rw [h0,h1] at hc
  have middle := localMiddle (4061+13824*t) h d ok (hc hp)
  let v : Nat := 616129+2097152*t
  have eq : 1409284936586323+1444408272617472*v=889943233884466992211+3029143697736276639744*t := by unfold v; omega
  rw [←eq] at ih ⊢
  apply Entrada545875Between.reduce26 v _ ih
  have hL : 200884525890929+205891132094649*v=81*(32333225696+94143178827*(1653+4096*(4061+13824*t)))-109 := by unfold v; omega
  have hR : 2480055875198+2541865828329*v=32333225696+94143178827*(1653+4096*(4061+13824*t)) := by unfold v; omega
  rwa [hL,hR]
#print axioms cover26

theorem cover60 (t h d : Nat) (ok : Good (23517+41472*t) h d)
    (ih : Salida545875.Restricted (5153182512179967448147+9087431093208829919232*t)) : Transfer (5153182512179967448147+9087431093208829919232*t) := by
  have hp := paid 5153182512179967448147 9087431093208829919232 3825797421096964851 6746640616477458432 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega)
    (by intro w; omega) (by intro w; omega)
  have hc := GapSevenExit103.collapse (59778084704640075+105416259632460288*t)
  have h0 : 51+64*(59778084704640075+105416259632460288*t)=3825797421096964851+6746640616477458432*t := by omega
  have h1 : 103+128*(59778084704640075+105416259632460288*t)=131330537853799+325358826026112*(23517+41472*t) := by omega
  rw [h0,h1] at hc
  have middle := localMiddle (23517+41472*t) h d ok (hc hp)
  let v : Nat := 1189225+2097152*t
  have eq : 3228169428030547+4333224817852416*v=5153182512179967448147+9087431093208829919232*t := by unfold v; omega
  rw [←eq] at ih ⊢
  apply Entrada545875Between.reduce60 v _ ih
  have hL : 460154840380487+617673396283947*v=81*(32333225696+94143178827*(1653+4096*(23517+41472*t)))-109 := by unfold v; omega
  have hR : 5680923955316+7625597484987*v=32333225696+94143178827*(1653+4096*(23517+41472*t)) := by unfold v; omega
  rwa [hL,hR]
#print axioms cover60
end GapFiveAdaptiveCover
