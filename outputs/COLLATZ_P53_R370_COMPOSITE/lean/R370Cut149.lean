import R370Direct142
namespace R370Cut149
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount shortcut)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def origin (v : Nat) := K2LocalHistory.J (2^94*v)
def sync (v : Nat) := orbit (X (origin v)) 149=orbit (Y (origin v)) 149 ∧
  oddCount (X (origin v)) 149=oddCount (Y (origin v)) 149+2
def Guard (v : Nat) := sync v ∧ v%512≠382
abbrev Prior := R370Direct142.Updated
def Cut (i : Nat) := ∃ v, i=origin v ∧ Guard v
def Updated (i : Nat) := Prior i ∨ Cut i
def Remaining := Rest Updated

theorem liftOrbit (n x b : Nat) :
    oddCount (x+2^n*b) n=oddCount x n ∧
    orbit (x+2^n*b) n=orbit x n+3^(oddCount x n)*b := by
  induction n generalizing b with
  | zero => simp [orbit,oddCount]
  | succ n ih =>
    rw [pow_succ 2, mul_assoc]
    obtain ⟨eq,h⟩ := ih (2*b)
    have par : (orbit x n+3^(oddCount x n)*(2*b))%2=orbit x n%2 := by
      rw [mul_left_comm,Nat.add_mul_mod_self_left]
    rw [oddCount,oddCount,orbit,orbit,eq,h,par]
    refine ⟨rfl,?_⟩
    unfold shortcut
    rw [par,pow_add]
    by_cases e : orbit x n%2=1
    · simp only [e,if_true,pow_one]
      rw [show 3^oddCount x n*(2*b)=2*(3^oddCount x n*b) by ring, show 3^oddCount x n*3*b=3*(3^oddCount x n*b) by ring]
      omega
    · simp only [e,if_false,pow_zero,mul_one]
      rw [show 3^oddCount x n*(2*b)=2*(3^oddCount x n*b) by ring]
      omega

theorem periodic (v q : Nat) : Guard (v+65536*q) ↔ Guard v := by
  have x : X (origin (v+65536*q)) = X (origin v)+2^149*(3^14*q) := by
    change 3*origin (v+65536*q)+2=3*origin v+2+2^149*(3^14*q)
    unfold origin K2LocalHistory.J
    ring
  have y : Y (origin (v+65536*q)) = Y (origin v)+2^149*(3^16*q) := by
    change 27*origin (v+65536*q)+20=27*origin v+20+2^149*(3^16*q)
    unfold origin K2LocalHistory.J
    ring
  obtain ⟨cx,ox⟩ := liftOrbit 149 (X (origin v)) (3^14*q)
  obtain ⟨cy,oy⟩ := liftOrbit 149 (Y (origin v)) (3^16*q)
  unfold Guard sync
  rw [x,y,cx,cy,ox,oy,show (v+65536*q)%512=v%512 by omega]
  by_cases e : oddCount (X (origin v)) 149=oddCount (Y (origin v)) 149+2
  · have eq : 3^oddCount (X (origin v)) 149*(3^14*q)=3^oddCount (Y (origin v)) 149*(3^16*q) := by
      rw [e,pow_add]
      ring
    rw [eq,Nat.add_right_cancel_iff]
  · simp only [e,and_false,false_and]

theorem finiteGuard (v : Nat) : Guard v ↔ Guard (v%65536) := by
  have h := periodic (v%65536) (v/65536)
  rw [Nat.mod_add_div] at h
  exact h

theorem injective : Function.Injective origin := by
  intro r s h
  unfold origin K2LocalHistory.J at h
  omega

theorem oldIff (v : Nat) : Prior (origin v) ↔ v%512=382 := by
  have pre := (K2LocalHistory.residual _).mpr (fun h => K2Reserve.free v (.inr (.inr h)))
  constructor
  · rintro (old|⟨r,eq⟩)
    · exact (pre.2 old).elim
    · rw [R370Direct142.form] at eq
      have e : v=382+512*r := injective eq
      rw [e,Nat.add_mul_mod_self_left]
  · intro h
    refine .inr ⟨v/512,?_⟩
    rw [R370Direct142.form,←h,Nat.mod_add_div]
    rfl

theorem everyFresh (v : Nat) (g : Guard v) : LiveNow (origin v) ∧ ¬Prior (origin v) :=
  ⟨K2LocalHistory.live _,fun h=>g.2 ((oldIff v).mp h)⟩

theorem pay (v : Nat) (g : Guard v) : Transfer (origin v) := by
  intro hx
  have E := (converges_shift (X (origin v)) 149).mpr hx
  rw [g.1.1] at E
  exact (converges_shift (Y (origin v)) 149).mp E

theorem sample : Guard 59 := by unfold Guard sync; decide +kernel

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨v,rfl,g⟩
    exact ⟨(everyFresh v g).1,(everyFresh v g).2,.inr ⟨v,rfl,g⟩⟩

theorem witness : LiveNow (origin 59) ∧ ¬Prior (origin 59) ∧ Updated (origin 59) :=
  (exact_delta _).mpr ⟨59,rfl,sample⟩
theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ (LiveNow i ∧ ¬Prior i) ∧ ¬Cut i := by
  constructor
  · exact fun ⟨live,out⟩ => ⟨⟨live,fun p => out (.inl p)⟩,fun h => out (.inr h)⟩
  · exact fun ⟨⟨live,out⟩,off⟩ => ⟨live,fun h => h.elim out off⟩

theorem restore (rem : Remaining) : R370Direct142.Remaining := by
  intro i live out
  by_cases hit : Cut i
  · obtain ⟨r,rfl,g⟩ := hit
    exact pay r g
  · exact rem i live (fun h => h.elim out hit)

theorem remaining_iff : R370Direct142.Remaining ↔ Remaining :=
  ⟨fun rem i live out => rem i live (fun h => out (.inl h)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Direct142.convergence_iff_remaining.trans remaining_iff
end R370Cut149
