import Q19H3Pair
namespace Q19H3Select
open TerrasClock
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384


def T (v : Nat) := 2+16*v
def left : Prog := ⟨64881790702747194899806568579492216997,
                     369105298144283433563588982780274950144⟩
def right : Prog := ⟨9*left.a+6,9*left.d⟩
def d : Prog := ⟨1924594133394478559650023945900464933,
                  10948802178840438764154311867139503526⟩
def low : Prog := ⟨27*d.a-1,27*d.d⟩
def high : Prog := ⟨729*d.a-1,729*d.d⟩
def slice (p : Prog) : Prog := ⟨p.at 2,p.d*16⟩

def Hit (v : Nat) := orbit (low.at v) 16 = orbit (high.at v) 16
instance (v : Nat) : Decidable (Hit v) := by unfold Hit; infer_instance
def Guard (t : Nat) := t%16=2 ∧ Hit (t/16)
instance (t : Nat) : Decidable (Guard t) := by unfold Guard; infer_instance

theorem height (t : Nat) : t%16=2 ↔ z.at t%16=8 := by
  dsimp [z,Prog.at]
  rw [Nat.add_mod,Nat.mul_mod]
  have lt := Nat.mod_lt t (by decide : 0<16)
  omega

theorem shape (v : Nat) : z.at (T v)=8*d.at v ∧ d.at v%2=1 ∧
    243*left.at v+865=8192*d.at v ∧ right.at v=9*left.at v+6 ∧
    low.at v=27*d.at v-1 ∧ high.at v=729*d.at v-1 := by
  dsimp [T,z,d,left,right,low,high,Prog.at];omega

theorem phase (v : Nat) : left.at v%2048=165 ∧ right.at v%2048=1491 := by
  dsimp [left,right,Prog.at];omega

private theorem price (p : Prog) (v : Nat)
    (ok : AutoRank.check weights522 ⟨Q19Second.A+Q19Second.D*2,Q19Second.D*16,p.a,p.d⟩=true) :
    NewDown (org (T v)) (p.at v) := by
  let A := Q19Second.A+Q19Second.D*2
  let D := Q19Second.D*16
  rw [show org (T v)=A+D*v by
    unfold org Q19Mask.org Q19Mask.w u T A D Q19Second.A Q19Second.D Q19Mask.A
      Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega]
  exact AutoRank.sound weights522 ⟨A,D,p.a,p.d⟩ ok v

theorem down (v : Nat) : NewDown (org (T v)) (left.at v) ∧ NewDown (org (T v)) (right.at v) :=
  ⟨price left v (by decide +kernel),price right v (by decide +kernel)⟩

theorem paid (v : Nat) (get : Get (org (T v))) :
    Transfer (left.at v) ∧ Transfer (right.at v) := by
  obtain ⟨p,q⟩ := phase v
  exact ⟨Q19Exact.payExact (p:=left) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).1 (by omega) (by decide +kernel) get,
    Q19Exact.payExact (p:=right) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).2 (by omega) (by decide +kernel) get⟩

private theorem atSlice (p : Prog) (v : Nat) : (slice p).at v=p.at (T v) := by
  simp only [slice,Prog.at,T,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem center (v : Nat) : Y (left.at v)=X (right.at v) := by
  dsimp [Y,X,left,right,Prog.at];omega


-- Independent of the terminal: the two smaller transfers work at every height-three input.
theorem pair (v : Nat) (get : Get (org (T v))) :
    Converges (d.at v) → Converges (low.at v) := by
  obtain ⟨p,q⟩ := paid v get
  have a := shift_meet d 0 (xp left) 13 (by decide +kernel) v
  have l := shift_meet (yp right) 13 low 0 (by decide +kernel) v
  rw [xp_at] at a
  rw [yp_at] at l
  intro start
  have mid := p (a start)
  rw [center] at mid
  exact l (q mid)

theorem bridge (v : Nat) (h : Hit v) (get : Get (org (T v))) :
    Converges (x.at (T v)) → Converges (target.at (T v)) := by
  have f := shift_meet x 2 z 0 (by decide +kernel) (T v)
  have g := shift_meet (slice z) 3 d 0 (by decide +kernel) v
  have r := shift_meet high 0 (slice highZ) 3 (by decide +kernel) v
  have b := shift_meet highZ 0 target 2 (by decide +kernel) (T v)
  rw [atSlice] at g r
  intro start
  have hit := (converges_shift (low.at v) 16).mpr (pair v get (g (f start)))
  unfold Hit at h
  rw [h] at hit
  exact b (r ((converges_shift (high.at v) 16).mp hit))

theorem family (v : Nat) (h : Hit v) (get : Get (org (T v))) : Transfer (org (T v)) :=
  Q19Last.transfer_of_bridge _ get (bridge v h get)

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  have eq : t=T (t/16) := by unfold T; have := g.1; omega
  have h := g.2
  rw [eq] at get ⊢
  exact family _ h get

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩

private def test (p : Prog) : Prog := ⟨p.at 8,p.d*8192⟩
private theorem atTest (p : Prog) (v : Nat) : (test p).at v=p.at (8+8192*v) := by
  simp only [test,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem outside (v : Nat) : Guard (130+131072*v) ∧ ¬Q19H3Pair.Guard (130+131072*v) := by
  have e := meet_sound (test low) 14 (test high) 14 (by decide +kernel) v
  rw [atTest,atTest] at e
  refine ⟨⟨by omega,?_⟩,?_⟩
  · unfold Hit
    rw [show (130+131072*v)/16=8+8192*v by omega,show 16=14+2 by decide,
        orbit_add,orbit_add (high.at (8+8192*v)),e]
  · rintro ⟨w,eq⟩
    unfold Q19H3Pair.T at eq
    omega
end Q19H3Select
