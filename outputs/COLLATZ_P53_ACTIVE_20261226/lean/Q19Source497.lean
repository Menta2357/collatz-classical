import Q19Last
namespace Q19Source497
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def T (v : Nat) := 156802+262144*v
def Guard (t : Nat) := ∃ v, t=T v
def leaf : Prog := ⟨35766728648923231455757302107304345006577,
                     59795058299373916237301415210404541923328⟩
def d := xp leaf
def low : Prog := ⟨27*d.a-1,27*d.d⟩
def high : Prog := ⟨729*d.a-1,729*d.d⟩
def slice (p : Prog) : Prog := ⟨p.at 156802,p.d*262144⟩

theorem phase (v : Nat) : leaf.at v%2048=497 ∧ leaf.at v%27=1 := by
  dsimp [leaf,Prog.at];omega

theorem shape (v : Nat) :
    z.at (T v)=8*d.at v ∧ d.at v%32768=21973 ∧ 27*d.at v%4096=3447 := by
  dsimp [T,z,d,leaf,xp,Prog.at];omega

theorem price (v : Nat) : NewDown (org (T v)) (leaf.at v) := by
  let A := Q19Second.A+Q19Second.D*156802
  let D := Q19Second.D*262144
  rw [show org (T v)=A+D*v by
    unfold org Q19Mask.org Q19Mask.w u T A D Q19Second.A Q19Second.D Q19Mask.A
      Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega]
  exact AutoRank.sound weights522 ⟨A,D,leaf.a,leaf.d⟩ (by decide +kernel) v

theorem paid (v : Nat) (get : Get (org (T v))) : Transfer (leaf.at v) := by
  have ph := (phase v).1
  exact Q19Exact.payExact (p:=leaf) (w:=v) (by decide +kernel) (by decide +kernel)
    (price v) (by omega) (by decide +kernel) get

private theorem atSlice (p : Prog) (v : Nat) : (slice p).at v=p.at (T v) := by
  simp only [slice,Prog.at,T,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

-- The two C3 steps and the ten steps from 537 mod 1024, checked as one affine equality.
theorem terminal (v : Nat) : Converges (low.at v) → Converges (high.at v) :=
  shift_meet low 12 high 12 (by decide +kernel) v

theorem bridge (v : Nat) (get : Get (org (T v))) :
    Converges (x.at (T v)) → Converges (target.at (T v)) := by
  have f := shift_meet x 2 z 0 (by decide +kernel) (T v)
  have g := shift_meet (slice z) 3 (xp leaf) 0 (by decide +kernel) v
  have l := shift_meet (yp leaf) 15 low 15 (by decide +kernel) v
  have r := shift_meet high 0 (slice highZ) 3 (by decide +kernel) v
  have b := shift_meet highZ 0 target 2 (by decide +kernel) (T v)
  rw [atSlice,xp_at] at g
  rw [yp_at] at l
  rw [atSlice] at r
  exact fun a => b (r (terminal v (l (paid v get (g (f a))))))

theorem family (v : Nat) (get : Get (org (T v))) : Transfer (org (T v)) :=
  Q19Last.transfer_of_bridge _ get (bridge v get)

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  obtain ⟨v,rfl⟩ := g
  exact family v get

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩
end Q19Source497
