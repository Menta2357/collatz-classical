import Third29
namespace NexoThreeRepair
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

namespace All28
def D (t : Nat) := 916736+4251528*t
def J : Prog := ⟨18314037,84934656⟩
def K : Prog := ⟨97674867,452984832⟩
def L : Prog := ⟨482889,2239488⟩
def A : Prog := ⟨18*916736-1,18*4251528⟩
def B : Prog := ⟨18*916736+1,18*4251528⟩
def left : Prog := ⟨48*916736-4,48*4251528⟩
def right : Prog := ⟨48*916736+2,48*4251528⟩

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
  have b := shift_meet A 0 (xp J) 16 (by decide +kernel) t
  have c := shift_meet (yp J) 0 (xp K) 4 (by decide +kernel) t
  have d := shift_meet (yp K) 14 (xp L) 0 (by decide +kernel) t
  have e := shift_meet (yp L) 6 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega, show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (pL (d (pK (c (pJ (b (a h))))))))


#print axioms terminal
end All28

namespace One29
def D (t : Nat) := 2333912+4251528*t
def J : Prog := ⟨46625589,84934656⟩
def K : Prog := ⟨248669811,452984832⟩
def L : Prog := ⟨1229385,2239488⟩
def A : Prog := ⟨18*2333912-1,18*4251528⟩
def B : Prog := ⟨18*2333912+1,18*4251528⟩
def left : Prog := ⟨48*2333912-4,48*4251528⟩
def right : Prog := ⟨48*2333912+2,48*4251528⟩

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
  have b := shift_meet A 0 (xp J) 16 (by decide +kernel) t
  have c := shift_meet (yp J) 0 (xp K) 4 (by decide +kernel) t
  have d := shift_meet (yp K) 14 (xp L) 0 (by decide +kernel) t
  have e := shift_meet (yp L) 6 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega, show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (pL (d (pK (c (pJ (b (a h))))))))


#print axioms terminal
end One29

end NexoThreeRepair
