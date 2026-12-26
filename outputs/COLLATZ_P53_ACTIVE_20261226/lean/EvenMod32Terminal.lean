import Third29
namespace NexoEvenMod32
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open NexoGapSixSmall (Trail one28 one29 trail_sound trail_mod3 trail_le)
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem price (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (small : 4096*(2*p.at t+1)<729*(2*org+1)) : NewDown org (p.at t) := by
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bound := AutoRank.upper weights522 p.a p.d t
  rw [w] at bound
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bound
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

namespace Even28
def D (t : Nat) := 2854904+4251528*t
def J : Prog := ⟨456269427,679477248⟩
def K : Prog := ⟨28516819,42467328⟩
def L : Prog := ⟨1503817,2239488⟩
def A : Prog := ⟨18*2854904-1,18*4251528⟩
def B : Prog := ⟨18*2854904+1,18*4251528⟩
def left : Prog := ⟨48*2854904-4,48*4251528⟩
def right : Prog := ⟨48*2854904+2,48*4251528⟩

theorem terminal (t org : Nat) (hb : 15000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  unfold D at hb
  have pJ := Q19Exact.payExact (p:=J) (w:=t) (by decide +kernel) (by decide +kernel)
    (price J t org (by decide +kernel) (by dsimp [J,Prog.at];omega))
    (by dsimp [J,Prog.at];omega) (by decide +kernel) get
  have pK := Q19Exact.payExact (p:=K) (w:=t) (by decide +kernel) (by decide +kernel)
    (price K t org (by decide +kernel) (by dsimp [K,Prog.at];omega))
    (by dsimp [K,Prog.at];omega) (by decide +kernel) get
  have pL := Q19Exact.payExact (p:=L) (w:=t) (by decide +kernel) (by decide +kernel)
    (price L t org (by decide +kernel) (by dsimp [L,Prog.at];omega))
    (by dsimp [L,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet left 3 A 0 (by decide +kernel) t
  have b := shift_meet A 0 (xp J) 19 (by decide +kernel) t
  have c := shift_meet (yp J) 22 (xp K) 18 (by decide +kernel) t
  have d := shift_meet (yp K) 16 (xp L) 7 (by decide +kernel) t
  have e := shift_meet (yp L) 6 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega, show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (pL (d (pK (c (pJ (b (a h))))))))


#print axioms terminal
end Even28

namespace Even29
def D (t : Nat) := 20552+4251528*t
def J : Prog := ⟨3284595,679477248⟩
def K : Prog := ⟨205267,42467328⟩
def L : Prog := ⟨10825,2239488⟩
def A : Prog := ⟨18*20552-1,18*4251528⟩
def B : Prog := ⟨18*20552+1,18*4251528⟩
def left : Prog := ⟨48*20552-4,48*4251528⟩
def right : Prog := ⟨48*20552+2,48*4251528⟩

theorem terminal (t org : Nat) (hb : 15000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  unfold D at hb
  have pJ := Q19Exact.payExact (p:=J) (w:=t) (by decide +kernel) (by decide +kernel)
    (price J t org (by decide +kernel) (by dsimp [J,Prog.at];omega))
    (by dsimp [J,Prog.at];omega) (by decide +kernel) get
  have pK := Q19Exact.payExact (p:=K) (w:=t) (by decide +kernel) (by decide +kernel)
    (price K t org (by decide +kernel) (by dsimp [K,Prog.at];omega))
    (by dsimp [K,Prog.at];omega) (by decide +kernel) get
  have pL := Q19Exact.payExact (p:=L) (w:=t) (by decide +kernel) (by decide +kernel)
    (price L t org (by decide +kernel) (by dsimp [L,Prog.at];omega))
    (by dsimp [L,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet left 3 A 0 (by decide +kernel) t
  have b := shift_meet A 0 (xp J) 19 (by decide +kernel) t
  have c := shift_meet (yp J) 22 (xp K) 18 (by decide +kernel) t
  have d := shift_meet (yp K) 16 (xp L) 7 (by decide +kernel) t
  have e := shift_meet (yp L) 6 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega, show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (pL (d (pK (c (pJ (b (a h))))))))


#print axioms terminal
end Even29

namespace Mod32Last28
def D (t : Nat) := 2596352+4251528*t
def J : Prog := ⟨122947483,201326592⟩
def K : Prog := ⟨983579869,1610612736⟩
def L : Prog := ⟨1367625,2239488⟩
def A : Prog := ⟨18*2596352-1,18*4251528⟩
def B : Prog := ⟨18*2596352+1,18*4251528⟩
def left : Prog := ⟨48*2596352-4,48*4251528⟩
def right : Prog := ⟨48*2596352+2,48*4251528⟩

theorem terminal (t org : Nat) (hb : 15000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  unfold D at hb
  have pJ := Q19Exact.payExact (p:=J) (w:=t) (by decide +kernel) (by decide +kernel)
    (price J t org (by decide +kernel) (by dsimp [J,Prog.at];omega))
    (by dsimp [J,Prog.at];omega) (by decide +kernel) get
  have pK := Q19Exact.payExact (p:=K) (w:=t) (by decide +kernel) (by decide +kernel)
    (price K t org (by decide +kernel) (by dsimp [K,Prog.at];omega))
    (by dsimp [K,Prog.at];omega) (by decide +kernel) get
  have pL := Q19Exact.payExact (p:=L) (w:=t) (by decide +kernel) (by decide +kernel)
    (price L t org (by decide +kernel) (by dsimp [L,Prog.at];omega))
    (by dsimp [L,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet left 3 A 0 (by decide +kernel) t
  have b := shift_meet A 0 (xp J) 22 (by decide +kernel) t
  have c := shift_meet (yp J) 0 (xp K) 3 (by decide +kernel) t
  have d := shift_meet (yp K) 19 (xp L) 0 (by decide +kernel) t
  have e := shift_meet (yp L) 6 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega, show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (pL (d (pK (c (pJ (b (a h))))))))


#print axioms terminal
end Mod32Last28

namespace Mod32Last29
def D (t : Nat) := 1958000+4251528*t
def J : Prog := ⟨92719003,201326592⟩
def K : Prog := ⟨741752029,1610612736⟩
def L : Prog := ⟨1547061,3359232⟩
def A : Prog := ⟨18*1958000-1,18*4251528⟩
def B : Prog := ⟨18*1958000+1,18*4251528⟩
def left : Prog := ⟨48*1958000-4,48*4251528⟩
def right : Prog := ⟨48*1958000+2,48*4251528⟩

theorem terminal (t org : Nat) (hb : 15000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  unfold D at hb
  have pJ := Q19Exact.payExact (p:=J) (w:=t) (by decide +kernel) (by decide +kernel)
    (price J t org (by decide +kernel) (by dsimp [J,Prog.at];omega))
    (by dsimp [J,Prog.at];omega) (by decide +kernel) get
  have pK := Q19Exact.payExact (p:=K) (w:=t) (by decide +kernel) (by decide +kernel)
    (price K t org (by decide +kernel) (by dsimp [K,Prog.at];omega))
    (by dsimp [K,Prog.at];omega) (by decide +kernel) get
  have pL := Q19Exact.payExact (p:=L) (w:=t) (by decide +kernel) (by decide +kernel)
    (price L t org (by decide +kernel) (by dsimp [L,Prog.at];omega))
    (by dsimp [L,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet left 3 A 0 (by decide +kernel) t
  have b := shift_meet A 0 (xp J) 22 (by decide +kernel) t
  have c := shift_meet (yp J) 0 (xp K) 3 (by decide +kernel) t
  have d := shift_meet (yp K) 20 (xp L) 0 (by decide +kernel) t
  have e := shift_meet (yp L) 5 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega, show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (pL (d (pK (c (pJ (b (a h))))))))


#print axioms terminal
end Mod32Last29

end NexoEvenMod32
