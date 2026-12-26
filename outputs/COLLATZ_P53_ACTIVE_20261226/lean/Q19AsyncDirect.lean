import Q19AsyncRestore
namespace Q19AsyncDirect
open Q19PairHeight (T low high)
open Q19AsyncRestore (W cut atCut)
open TerrasClock
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u z)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

def Hit (v : Nat) := orbit (low.at v) 8 = orbit (X (W.at v)) 16
instance (v : Nat) : Decidable (Hit v) := by unfold Hit; infer_instance
def Guard (t : Nat) := t%8=2 ∧ Hit (t/8)
instance (t : Nat) : Decidable (Guard t) := by unfold Guard; infer_instance

theorem bridge (v : Nat) (hit : Hit v) (get : Get (org (T v))) :
    Converges (low.at v) → Converges (high.at v) := by
  have finish := shift_meet (yp W) 8 high 0 (by decide +kernel) v
  rw [yp_at] at finish
  intro start
  have step := (converges_shift (low.at v) 8).mpr start
  unfold Hit at hit
  rw [hit] at step
  exact finish (Q19AsyncRestore.restore v get ((converges_shift _ 16).mp step))

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  obtain ⟨r,h⟩ := g
  have e : t=T (t/8) := by unfold T; omega
  rw [e] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge _ h get)

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩

private theorem extend (v i j k : Nat) (a : i+k=8) (b : j+k=16)
    (e : orbit (low.at v) i=orbit (X (W.at v)) j) : Hit v := by
  unfold Hit
  rw [←a,←b,orbit_add,orbit_add (X (W.at v)),e]

theorem outside36 (n : Nat) : Guard (290+512*n) ∧ ¬Q19AsyncRestore.Guard (290+512*n) := by
  have e := meet_sound (cut low 36 64) 6 (xp (cut W 36 64)) 14 (by decide +kernel) n
  rw [xp_at,atCut,atCut] at e
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rw [show (290+512*n)/8=36+64*n by omega]
    exact extend _ 6 14 2 rfl rfl e
  · rintro (⟨w,h⟩|⟨w,h⟩|⟨w,h⟩) <;> unfold T at h <;> omega

theorem outside111 (n : Nat) : Guard (890+1024*n) ∧ ¬Q19AsyncRestore.Guard (890+1024*n) := by
  have e := meet_sound (cut low 111 128) 7 (xp (cut W 111 128)) 15 (by decide +kernel) n
  rw [xp_at,atCut,atCut] at e
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rw [show (890+1024*n)/8=111+128*n by omega]
    exact extend _ 7 15 1 rfl rfl e
  · rintro (⟨w,h⟩|⟨w,h⟩|⟨w,h⟩) <;> unfold T at h <;> omega

theorem controls : ¬Q19PairHeight.Hit (27*(z.at 290/8)) ∧
    ¬Q19PairHeight.Hit (81*(z.at 890/16)) := by decide +kernel
end Q19AsyncDirect
