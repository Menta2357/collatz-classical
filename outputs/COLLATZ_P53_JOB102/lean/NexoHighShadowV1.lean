import Q19Second
namespace HighShadow
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def W167 : Prog := ⟨57193983967037149559230078405297298887801821949252538382788942823800366020613350742058645513338810793983,87826502725999735340201520666530122514223561178537336855855842365916319992656640161483840190191895576576⟩
def Z167 : Prog := ⟨57193983967037149559230078405297298887801821949252538382788942823800366020613350742058645513338810793977,87826502725999735340201520666530122514223561178537336855855842365916319992656640161483840190191895576576⟩
def A167 : Prog := ⟨1004577261766462563650596778650275842191665976826555586305736360562575834958567721676995714300438209128165320871,1542618672443917923911863557203736675909582044485859680985913499715666876492165263214509955008675979750786727936⟩
def J167 : Prog := ⟨104118470368437406486491733843598993886416116757394843207068226580571688542414348728654316454504786227624769,159883268962531073757095746066714391919226536261017303005149124591463665195520710267305693075122668569624576⟩
def Z1021 : Prog := ⟨1297125001668037937862388041506061097254256639,5878093411061653461791678320843608089230835712⟩
def H1021 : Prog := ⟨35022375045037024322284477120663649625864929252,158708522098664643468375314662777418409232564224⟩
def A1021 : Prog := ⟨1632712393673938968106421237792019231857617234941,7398852038987696023406154465626182787008158498816⟩
def J1021A : Prog := ⟨166032000213508856046385669312775820448544849893,752395956615891643109334825067981835421546971136⟩
def J1021B : Prog := ⟨249048000320263284069578503969163730672817274833,1128593934923837464664002237601972753132320456704⟩
def J1021C : Prog := ⟨124524000160131642034789251984581865336408637377,564296967461918732332001118800986376566160228352⟩
theorem paidJ167 (t : Nat) (get : Get (A167.at t)) : Transfer (J167.at t) := by
  have down : NewDown (A167.at t) (J167.at t) := AutoRank.sound weights522 ⟨A167.a,A167.d,J167.a,J167.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J167) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paidJ1021A (t : Nat) (get : Get (A1021.at t)) : Transfer (J1021A.at t) := by
  have down : NewDown (A1021.at t) (J1021A.at t) := AutoRank.sound weights522 ⟨A1021.a,A1021.d,J1021A.a,J1021A.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J1021A) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paidJ1021B (t : Nat) (get : Get (A1021.at t)) : Transfer (J1021B.at t) := by
  have down : NewDown (A1021.at t) (J1021B.at t) := AutoRank.sound weights522 ⟨A1021.a,A1021.d,J1021B.a,J1021B.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J1021B) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paidJ1021C (t : Nat) (get : Get (A1021.at t)) : Transfer (J1021C.at t) := by
  have down : NewDown (A1021.at t) (J1021C.at t) := AutoRank.sound weights522 ⟨A1021.a,A1021.d,J1021C.a,J1021C.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J1021C) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem bridge167 (t : Nat) (get : Get (A167.at t)) : Converges (W167.at t) → Converges (Z167.at t) := by
  have L := shift_meet W167 1 (xp J167) 15 (by decide +kernel) t
  have R := shift_meet (yp J167) 74 Z167 60 (by decide +kernel) t
  rw [xp_at] at L
  rw [yp_at] at R
  exact fun H => R (paidJ167 t get (L H))
theorem bridge1021 (t : Nat) (get : Get (A1021.at t)) : Converges (Z1021.at t) → Converges (H1021.at t) := by
  have L := shift_meet Z1021 4 (xp J1021A) 11 (by decide +kernel) t
  have M := shift_meet (yp J1021A) 13 (xp J1021B) 12 (by decide +kernel) t
  have N := shift_meet (yp J1021B) 36 (xp J1021C) 35 (by decide +kernel) t
  have R := shift_meet (yp J1021C) 19 H1021 14 (by decide +kernel) t
  rw [xp_at] at L
  rw [yp_at,xp_at] at M N
  rw [yp_at] at R
  exact fun H => R (paidJ1021C t get (N (paidJ1021B t get (M (paidJ1021A t get (L H))))))
#print axioms bridge167
#print axioms bridge1021
end HighShadow
