import Q19Second
namespace HighShadow9
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def Z : Prog := ⟨2013553150705535902935362107320163112959,2802893357783152323623503837987712902656⟩
def V : Prog := ⟨54365935069049469379254776897644404049892,75678120660145112737834603625668248371712⟩
def A : Prog := ⟨2534492188686909874605214845583895220808701,3528047580236289989188267929852572816375808⟩
def J1 : Prog := ⟨257734803290308595575726349736980878458853,358770349796243497423808491262427251539968⟩
def J2 : Prog := ⟨32216850411288574446965793717122609807355,44846293724530437177976061407803406442496⟩
def J3 : Prog := ⟨193301102467731446681794762302735658844133,269077762347182623067856368446820438654976⟩
def J4 : Prog := ⟨24162637808466430835224345287841957355515,33634720293397827883482046055852554831872⟩
def J5 : Prog := ⟨64433700822577148893931587434245219614693,89692587449060874355952122815606812884992⟩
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
theorem bridge (t : Nat) (get : Get (A.at t)) : Converges (Z.at t) → Converges (V.at t) := by
  have L0 := shift_meet Z 4 (xp J1) 11 (by decide +kernel) t
  rw [xp_at] at L0
  have L1 := shift_meet (yp J1) 13 (xp J2) 10 (by decide +kernel) t
  rw [xp_at,yp_at] at L1
  have L2 := shift_meet (yp J2) 10 (xp J3) 11 (by decide +kernel) t
  rw [xp_at,yp_at] at L2
  have L3 := shift_meet (yp J3) 13 (xp J4) 10 (by decide +kernel) t
  rw [xp_at,yp_at] at L3
  have L4 := shift_meet (yp J4) 10 (xp J5) 13 (by decide +kernel) t
  rw [xp_at,yp_at] at L4
  have L5 := shift_meet (yp J5) 13 V 8 (by decide +kernel) t
  rw [yp_at] at L5
  intro H
  have H1 := paid1 t get (L0 H)
  have H2 := paid2 t get (L1 H1)
  have H3 := paid3 t get (L2 H2)
  have H4 := paid4 t get (L3 H3)
  have H5 := paid5 t get (L4 H4)
  exact L5 H5
#print axioms bridge
end HighShadow9
