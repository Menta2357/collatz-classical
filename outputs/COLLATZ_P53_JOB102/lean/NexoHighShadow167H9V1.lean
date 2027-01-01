import Q19Second
namespace HighShadow167H9
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def W : Prog := ⟨5780893546416669322082120848910334366404647623354541136261587112223087476372174059153919,39002802199483592877716340592955167616217498318026340722688801661418054319632915466035712⟩
def Z : Prog := ⟨5780893546416669322082120848910334366404647623354541136261587112223087476372174059153913,39002802199483592877716340592955167616217498318026340722688801661418054319632915466035712⟩
def A : Prog := ⟨101537850777621113251310364602286910644382533023926980275389857650476094045323487527255741081767,685060307345572072140466505098526839705278332675435351444687581563849077644763447032310013100032⟩
def J1 : Prog := ⟨219245740427061829104151546269784533007346635789446300871550563070979317622411342095319013,1479217387121155522473390102488373764407656232505887885186419737084892134196448349526687744⟩
def J2 : Prog := ⟨27405717553382728638018943283723066625918329473680787608943820383872414702801417761914875,184902173390144440309173762811046720550957029063235985648302467135611516774556043690835968⟩
def J3 : Prog := ⟨164434305320296371828113659702338399755509976842084725653662922303234488216808506571489253,1109413040340866641855042576866280323305742174379415913889814802813669100647336262145015808⟩
def J4 : Prog := ⟨20554288165037046478514207462792299969438747105260590706707865287904311027101063321436155,138676630042608330231880322108285040413217771797426989236226850351708637580917032768126976⟩
def J5 : Prog := ⟨54811435106765457276037886567446133251836658947361575217887640767744829405602835523829733,369804346780288880618347525622093441101914058126471971296604934271223033549112087381671936⟩
def J6 : Prog := ⟨6851429388345682159504735820930766656479582368420196902235955095968103675700354440478715,46225543347536110077293440702761680137739257265808996412075616783902879193639010922708992⟩
def J7 : Prog := ⟨41108576330074092957028414925584599938877494210521181413415730575808622054202126642872293,277353260085216660463760644216570080826435543594853978472453700703417275161834065536253952⟩
def J8 : Prog := ⟨5138572041259261619628551865698074992359686776315147676676966321976077756775265830359035,34669157510652082557970080527071260103304442949356747309056712587927159395229258192031744⟩
def J9 : Prog := ⟨876982961708247316416606185079138132029386543157785203486202252283917270489645368381275413,5916869548484622089893560409953495057630624930023551540745678948339568536785793398106750976⟩
theorem paid1 (t : Nat) (get : Get (A.at t)) : Transfer (J1.at t) := by
  have down : NewDown (A.at t) (J1.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J1.a,J1.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J1) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid2 (t : Nat) (get : Get (A.at t)) : Transfer (J2.at t) := by
  have down : NewDown (A.at t) (J2.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J2.a,J2.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J2) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid3 (t : Nat) (get : Get (A.at t)) : Transfer (J3.at t) := by
  have down : NewDown (A.at t) (J3.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J3.a,J3.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J3) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid4 (t : Nat) (get : Get (A.at t)) : Transfer (J4.at t) := by
  have down : NewDown (A.at t) (J4.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J4.a,J4.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J4) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid5 (t : Nat) (get : Get (A.at t)) : Transfer (J5.at t) := by
  have down : NewDown (A.at t) (J5.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J5.a,J5.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J5) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid6 (t : Nat) (get : Get (A.at t)) : Transfer (J6.at t) := by
  have down : NewDown (A.at t) (J6.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J6.a,J6.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J6) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid7 (t : Nat) (get : Get (A.at t)) : Transfer (J7.at t) := by
  have down : NewDown (A.at t) (J7.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J7.a,J7.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J7) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid8 (t : Nat) (get : Get (A.at t)) : Transfer (J8.at t) := by
  have down : NewDown (A.at t) (J8.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J8.a,J8.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J8) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem paid9 (t : Nat) (get : Get (A.at t)) : Transfer (J9.at t) := by
  have down : NewDown (A.at t) (J9.at t) := AutoRank.sound weights522 ⟨A.a,A.d,J9.a,J9.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J9) (w:=t) (by decide +kernel) (by decide +kernel) down
    ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
theorem bridge (t : Nat) (get : Get (A.at t)) : Converges (W.at t) → Converges (Z.at t) := by
  have L0 := shift_meet W 1 (xp J1) 11 (by decide +kernel) t
  rw [xp_at] at L0
  have L1 := shift_meet (yp J1) 13 (xp J2) 10 (by decide +kernel) t
  rw [xp_at,yp_at] at L1
  have L2 := shift_meet (yp J2) 10 (xp J3) 11 (by decide +kernel) t
  rw [xp_at,yp_at] at L2
  have L3 := shift_meet (yp J3) 13 (xp J4) 10 (by decide +kernel) t
  rw [xp_at,yp_at] at L3
  have L4 := shift_meet (yp J4) 10 (xp J5) 13 (by decide +kernel) t
  rw [xp_at,yp_at] at L4
  have L5 := shift_meet (yp J5) 13 (xp J6) 10 (by decide +kernel) t
  rw [xp_at,yp_at] at L5
  have L6 := shift_meet (yp J6) 10 (xp J7) 11 (by decide +kernel) t
  rw [xp_at,yp_at] at L6
  have L7 := shift_meet (yp J7) 13 (xp J8) 10 (by decide +kernel) t
  rw [xp_at,yp_at] at L7
  have L8 := shift_meet (yp J8) 10 (xp J9) 19 (by decide +kernel) t
  rw [xp_at,yp_at] at L8
  have L9 := shift_meet (yp J9) 21 Z 9 (by decide +kernel) t
  rw [yp_at] at L9
  intro H
  have H1 := paid1 t get (L0 H)
  have H2 := paid2 t get (L1 H1)
  have H3 := paid3 t get (L2 H2)
  have H4 := paid4 t get (L3 H3)
  have H5 := paid5 t get (L4 H4)
  have H6 := paid6 t get (L5 H5)
  have H7 := paid7 t get (L6 H6)
  have H8 := paid8 t get (L7 H7)
  have H9 := paid9 t get (L8 H8)
  exact L9 H9
#print axioms bridge
end HighShadow167H9
