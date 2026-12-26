import J22Rest28RankedUnion486
namespace J22Rest28W66Guard
set_option maxHeartbeats 15000000

def P : Nat := 17179869184
def s : Nat := 19212113318015887488
def m : Nat := 178120883699712

private def z' (x y : Nat) : Nat := x+P*(793533543725291*x+7357071745*y)

private theorem residue (z v z0 v0 : Nat) (hz : z0<P)
    (eq : s*z+m*v0=s*z0+m*v) : z%P=z0 := by
  have e : 1853020188851841*z+P*v0 = 1853020188851841*z0+P*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<10368 by decide)
    simp only [Nat.mul_add, ←Nat.mul_assoc]
    exact eq
  have red (x y : Nat) : (7357071745*(1853020188851841*x+P*y))%P=x%P := by
    have mulEq : 7357071745*(1853020188851841*x+P*y) =
        z' x y := by
      unfold z'
      rw [Nat.mul_add,←Nat.mul_assoc]
      rw [show (7357071745 : Nat)*1853020188851841 = 1+P*793533543725291 by decide]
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


theorem outside (z : Nat) (h : z%P≠12652269872) :
    ¬ Blind2.Removed (2483457140628191571+s*z) := by
  apply disjointExcept _ s z (16213665190227,m) (by decide +kernel)
  intro v e
  apply h
  apply residue z v 12652269872 1364673459195615 (by decide)
  exact align _ _ _ _ _ _ (by decide) e

open CentralBridge CollatzCharacterBridge.CoberturaInverted
def a0 : Nat := 12361359732292062637053
def ad : Nat := 95627921278110315577344
def c0 : Nat := 2483457140628191571
def cd : Nat := 19212113318015887488
def check (r : Nat) : Bool :=
  if r=6 then true else
    J22Rest28RankedCore.leafCore (a0+ad*r) (ad*16) (c0+cd*r) (cd*16) &&
    decide (JointGate92V7Last22Guard.Avoid42 (c0+cd*r) (cd*16)) &&
    decide (J22Rest28RankedCore.LateOK (c0+cd*r) (cd*16))

theorem table : (List.range 16).all check=true := by decide +kernel

theorem pay (z : Nat) (h1 : z%16≠6) (h2 : z%P≠12652269872)
    (ih : RankedUnion.Lower Joint1001.Candidate (a0+ad*z)) :
    Transfer (c0+cd*z) := by
  let r := z%16
  let t := z/16
  have hr : r<16 := Nat.mod_lt _ (by decide)
  have hn : r≠6 := h1
  have hh := List.all_eq_true.mp table r (List.mem_range.mpr hr)
  simp only [check, if_neg hn, Bool.and_eq_true, decide_eq_true_eq] at hh
  have eq : z=r+16*t := by dsimp [r,t]; omega
  have heA : a0+ad*z=(a0+ad*r)+(ad*16)*t := by rw [eq]; unfold a0 ad; omega
  have heC : c0+cd*z=(c0+cd*r)+(cd*16)*t := by rw [eq]; unfold c0 cd; omega
  have out := outside z h2
  change ¬Blind2.Removed (c0+cd*z) at out
  rw [heA] at ih
  rw [heC] at out ⊢
  exact J22Rest28RankedCore.pay _ _ _ _ t ih hh.1.1 out hh.1.2 hh.2

end J22Rest28W66Guard
