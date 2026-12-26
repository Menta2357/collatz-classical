import RepairCore
namespace RepairCore
open TerrasClock (orbit orbit_add)
open Q19Decode (Walk)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

-- A strict separation of two affine traces on a whole arithmetic progression.
def sep (a b k : Nat) : Bool :=
  match AffineTrace.go k a b, AffineTrace.go k (Hi a) (27*b) with
  | some (x,d), some (y,e) =>
    decide (x<y ∧ d≤e ∧ ((y+1<27*x ∧ e≤27*d) ∨ (27*x<y+1 ∧ 27*d≤e)))
  | _,_ => false

def away (s k : Nat) : Prop :=
  orbit s k ≠ orbit (Hi s) k ∧ orbit (Hi s) k ≠ Hi (orbit s k)

theorem sep_sound {a b k : Nat} (ha : 0<a) (h : sep a b k = true) (t : Nat) :
    away (a+b*t) k := by
  unfold sep at h
  split at h
  next x d y e l r =>
    obtain ⟨u,v,w⟩ := of_decide_eq_true h
    have le := Nat.mul_le_mul_right t v
    unfold away
    rw [show Hi (a+b*t) = Hi a+27*b*t by unfold Hi; rw [Nat.mul_add,Nat.mul_assoc];omega,
        AffineTrace.sound _ _ _ _ _ l t, AffineTrace.sound _ _ _ _ _ r t]
    unfold Hi
    rcases w with ⟨_,h₂⟩ | ⟨_,h₂⟩ <;>
      have p := Nat.mul_le_mul_right t h₂ <;> rw [Nat.mul_assoc 27 d t] at p <;> omega
  next => contradiction

theorem clear {a b n : Nat} (ha : 0<a)
    (test : (List.range n).all (fun i => sep a b (i+1)) = true)
    (t k : Nat) (lo : 0<k) (hi : k≤n) : away (a+b*t) k := by
  have h := List.all_eq_true.mp test (k-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel lo] at h
  exact sep_sound ha h t

theorem wall (v : Nat) : ¬Route false (65536+65536*v) := by
  have h := clear (a:=65536) (b:=65536) (n:=16) (by decide) (by decide +kernel) v
  intro r
  generalize he : 65536+65536*v=s at r
  cases r with
  | stop e =>
    rcases e with ⟨_,p⟩|⟨k,b,f⟩
    · cases p <;> omega
    · subst s
      by_cases z : k=0
      · subst k; change 65536+65536*v=Hi (65536+65536*v) at f; unfold Hi at f; omega
      exact (h k (by omega) b).1 f
  | move j _ _ =>
    subst s
    obtain ⟨k,lo,hi,rfl,e⟩ := j
    exact (h k lo hi).2 e

-- A longer jump cannot evade the obstruction by crossing the seven-step cut.
theorem peel (v : Nat) (p : Route false (113+128*v)) : Route false (8+9*v) := by
  have h := clear (a:=113) (b:=128) (n:=6) (by decide) (by decide +kernel) v
  obtain ⟨l,r⟩ := seven v
  generalize he : 113+128*v=s at p
  cases p with
  | stop e =>
    rcases e with ⟨_,p⟩|⟨k,b,f⟩
    · cases p <;> omega
    subst s
    by_cases z : k=0
    · subst k; change 113+128*v=Hi (113+128*v) at f; unfold Hi at f; omega
    by_cases z : k≤6
    · exact False.elim ((h k (by omega) z).1 f)
    rw [show k=7+(k-7) by omega,orbit_add,orbit_add (Hi _),l,r] at f
    exact .stop (.inr ⟨k-7,by omega,f⟩)
  | @move _ t j _ child =>
    subst s
    obtain ⟨k,lo,hi,e,f⟩ := j
    by_cases z : k≤6
    · rw [←e] at f
      exact False.elim ((h k lo z).2 f)
    by_cases z : k=7
    · rw [z,l] at e
      exact e.symm ▸ child
    rw [show k=7+(k-7) by omega,orbit_add,l] at e
    rw [show k=7+(k-7) by omega,orbit_add,r] at f
    exact .move ⟨k-7,by omega,by omega,e,f⟩ (by intro h'; contradiction) child

theorem impossible {s e n : Nat} (w : Walk n s e) (bad : ¬Route false e) : ¬Pass s := by
  have f : Route false s → Route false e := by
    induction w with
    | nil _ => exact id
    | step k _ ih => exact fun g => ih bad (peel k g)
  exact fun r => bad (f (relax r))

end RepairCore
