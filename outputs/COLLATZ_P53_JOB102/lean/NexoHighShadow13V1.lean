import Q19Second
namespace HighShadow13
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def W : Prog := ⟨434811717740736190976961867371417178144797129121644289085838405387821684992334244185546751,624044835191737486043461449487282681859479973088421451563020826582688869114126647456571392⟩
def Z : Prog := ⟨434811717740736190976961867371417178144797129121644289085838405387821684992334244185546745,624044835191737486043461449487282681859479973088421451563020826582688869114126647456571392⟩
def A : Prog := ⟨7637201231578913906796441920686082147402444192453715846166953254852815948137721404882665885182119,10960964917529153154247464081576429435284453322806965623115001305021585242316215152516960209600512⟩
def J1 : Prog := ⟨16490636998759772576311442673641895941491565193354213037922167671004792793783343186888884197,23667478193938488359574241639813980230522499720094206162982715793358274147143173592427003904⟩
def J2 : Prog := ⟨37103933247209488296700746015694265868356021685046979335324877259760783786012522170499989441,53251825936361598809042043689581455518675624370211963866711110535056116831072140582960758784⟩
def J3 : Prog := ⟨24735955498139658864467164010462843912237347790031319556883251506507189190675014780333326273,35501217290907732539361362459720970345783749580141309244474073690037411220714760388640505856⟩
def J4 : Prog := ⟨16490636998759772576311442673641895941491565193354213037922167671004792793783343186888884161,23667478193938488359574241639813980230522499720094206162982715793358274147143173592427003904⟩
def J5 : Prog := ⟨12367977749069829432233582005231421956118673895015659778441625753253594595337507390166663105,17750608645453866269680681229860485172891874790070654622237036845018705610357380194320252928⟩
def J6 : Prog := ⟨9275983311802372074175186503923566467089005421261744833831219314940195946503130542624997313,13312956484090399702260510922395363879668906092552990966677777633764029207768035145740189696⟩
def J7 : Prog := ⟨6183988874534914716116791002615710978059336947507829889220812876626797297668753695083331521,8875304322726933134840340614930242586445937395035327311118518422509352805178690097160126464⟩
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
theorem bridge (t : Nat) (get : Get (A.at t)) : Converges (W.at t) → Converges (Z.at t) := by
  have L0 := shift_meet W 1 (xp J1) 11 (by decide +kernel) t
  rw [xp_at] at L0
  have L1 := shift_meet (yp J1) 13 (xp J2) 11 (by decide +kernel) t
  rw [xp_at,yp_at] at L1
  have L2 := shift_meet (yp J2) 19 (xp J3) 20 (by decide +kernel) t
  rw [xp_at,yp_at] at L2
  have L3 := shift_meet (yp J3) 19 (xp J4) 20 (by decide +kernel) t
  rw [xp_at,yp_at] at L3
  have L4 := shift_meet (yp J4) 19 (xp J5) 17 (by decide +kernel) t
  rw [xp_at,yp_at] at L4
  have L5 := shift_meet (yp J5) 19 (xp J6) 17 (by decide +kernel) t
  rw [xp_at,yp_at] at L5
  have L6 := shift_meet (yp J6) 19 (xp J7) 20 (by decide +kernel) t
  rw [xp_at,yp_at] at L6
  have L7 := shift_meet (yp J7) 19 Z 12 (by decide +kernel) t
  rw [yp_at] at L7
  intro H
  have H1 := paid1 t get (L0 H)
  have H2 := paid2 t get (L1 H1)
  have H3 := paid3 t get (L2 H2)
  have H4 := paid4 t get (L3 H3)
  have H5 := paid5 t get (L4 H4)
  have H6 := paid6 t get (L5 H5)
  have H7 := paid7 t get (L6 H6)
  exact L7 H7
#print axioms bridge
end HighShadow13
