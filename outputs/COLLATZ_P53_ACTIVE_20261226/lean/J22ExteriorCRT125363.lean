import J22Rest28CRT85
namespace J22ExteriorCRT125363
set_option maxHeartbeats 15000000

def P : Nat := 274877906944
def s : Nat := 1264995115589523456
def m : Nat := 1688849860263936

private def z' (x y : Nat) : Nat := x+P*(10991259215084*x+14674038153*y)

private theorem residue (z v z0 v0 : Nat) (hz : z0<P)
    (eq : s*z+m*v0=s*z0+m*v) : z%P=z0 := by
  have e : 205891132094649*z+P*v0 = 205891132094649*z0+P*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<6144 by decide)
    simp only [Nat.mul_add, ←Nat.mul_assoc]
    exact eq
  have red (x y : Nat) : (14674038153*(205891132094649*x+P*y))%P=x%P := by
    have mulEq : 14674038153*(205891132094649*x+P*y) =
        z' x y := by
      unfold z'
      rw [Nat.mul_add,←Nat.mul_assoc]
      rw [show (14674038153 : Nat)*205891132094649 = 1+P*10991259215084 by decide]
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
      ac_rfl
    rw [mulEq]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [←red z v0, e, red z0 v, Nat.mod_eq_of_lt hz]

private theorem align (b r z v z0 v0 : Nat) (e0 : b+s*z0=r+m*v0)
    (e : b+s*z=r+m*v) : s*z+m*v0=s*z0+m*v := by
  apply Nat.add_left_cancel (n:=b)
  calc
    b+(s*z+m*v0) = (b+s*z)+m*v0 := by ac_rfl
    _ = (r+m*v)+m*v0 := by rw [e]
    _ = (r+m*v0)+m*v := by ac_rfl
    _ = (b+s*z0)+m*v := by rw [e0]
    _ = b+(s*z0+m*v) := by ac_rfl

private theorem disjointExcept (b d z : Nat) (bad : Nat×Nat)
    (h : (PortV7ExteriorGuard.rows.filter (fun r => decide (r≠bad))).all
      (fun r => decide (b % Nat.gcd d r.2 ≠ r.1 % Nat.gcd d r.2))=true)
    (avoid : ∀ t, b+d*z ≠ bad.1+bad.2*t) : ¬Blind2.Removed (b+d*z) := by
  intro hit
  obtain ⟨r,hr,t,e⟩ := PortV7ExteriorGuard.removed_in _ hit
  by_cases eq : r=bad
  · subst r
    exact avoid t e
  have hf : r∈PortV7ExteriorGuard.rows.filter (fun r => decide (r≠bad)) :=
    List.mem_filter.mpr ⟨hr, decide_eq_true eq⟩
  exact PortNightSeparation.disjoint _ b d z h ⟨r,hf,t,e⟩

theorem outside125 (z : Nat) (h : z%P≠209481756892) :
    ¬ Blind2.Removed (309290733251616697+s*z) := by
  apply disjointExcept _ s z (153729566244793,m) (by decide +kernel)
  intro v e
  apply h
  apply residue z v 209481756892 156907612398646 (by decide)
  exact align _ _ _ _ _ _ (by decide) e

theorem outside363 (z : Nat) (h : z%P≠16150908110) :
    ¬ Blind2.Removed (897315806513934241+s*z) := by
  apply disjointExcept _ s z (153729566244769,m) (by decide +kernel)
  intro v e
  apply h
  apply residue z v 16150908110 12097475538287 (by decide)
  exact align _ _ _ _ _ _ (by decide) e

end J22ExteriorCRT125363
