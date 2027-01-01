import AffineTrace
namespace Phase85Unweighted
open CollatzCharacterBridge.CoberturaInverted
structure Prog where
  a : Nat
  d : Nat
  deriving DecidableEq, Repr
def Prog.at (p : Prog) (t : Nat) : Nat := p.a+p.d*t
def xp (p : Prog) : Prog := ⟨3*p.a+2,3*p.d⟩
def yp (p : Prog) : Prog := ⟨27*p.a+20,27*p.d⟩
theorem xp_at (p : Prog) (t : Nat) : (xp p).at t = X (p.at t) := by
  simp only [xp,Prog.at,X,Nat.mul_add,Nat.mul_assoc]
  omega
theorem yp_at (p : Prog) (t : Nat) : (yp p).at t = Y (p.at t) := by
  simp only [yp,Prog.at,Y,Nat.mul_add,Nat.mul_assoc]
  omega
def meet (a : Prog) (k : Nat) (b : Prog) (l : Nat) : Bool :=
  match AffineTrace.go k a.a a.d, AffineTrace.go l b.a b.d with
  | some A, some B => decide (A=B)
  | _, _ => false
theorem meet_sound (a : Prog) (k : Nat) (b : Prog) (l : Nat)
    (h : meet a k b l=true) (t : Nat) :
    TerrasClock.orbit (a.at t) k = TerrasClock.orbit (b.at t) l := by
  unfold meet at h
  split at h
  next A B hA hB =>
    have e : A=B := of_decide_eq_true h
    rcases A with ⟨x,d⟩
    subst B
    exact (AffineTrace.sound _ _ _ _ _ hA t).trans (AffineTrace.sound _ _ _ _ _ hB t).symm
  next => contradiction

theorem single (a c : Prog) (xa xc ya yc : Nat)
    (hx : meet (xp a) xa (xp c) xc=true)
    (hy : meet (yp a) ya (yp c) yc=true)
    (base : c.a<a.a) (stride : c.d≤a.d)
    (t : Nat) (ih : ∀ j<a.at t, Transfer j) : Transfer (a.at t) := by
  have hc : c.at t<a.at t :=
    Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t stride)
  have ex := meet_sound _ _ _ _ hx t
  have ey := meet_sound _ _ _ _ hy t
  rw [xp_at,xp_at] at ex
  rw [yp_at,yp_at] at ey
  intro p
  have u := (converges_shift (X (a.at t)) xa).mpr p
  rw [ex] at u
  have v := ih (c.at t) hc ((converges_shift (X (c.at t)) xc).mp u)
  have w := (converges_shift (Y (c.at t)) yc).mpr v
  rw [← ey] at w
  exact (converges_shift (Y (a.at t)) ya).mp w

theorem toy (t : Nat) (ih : ∀ j<2133+8192*t, Transfer j) :
    Transfer (2133+8192*t) :=
  single ⟨2133,8192⟩ ⟨168,648⟩ 12 2 13 3
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t ih
#print axioms toy
end Phase85Unweighted
