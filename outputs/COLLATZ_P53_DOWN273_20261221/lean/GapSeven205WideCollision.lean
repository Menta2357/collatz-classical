import GapSeven205WidePilot
namespace GapSeven205WideCollision
set_option maxHeartbeats 10000000
def b (t : Nat) := 256717880430739+488038239039168*t
theorem hit (z : Nat) :
    Phase1107GuardedCandidate.Cut (b (79169533+268435456*z)) := by
  refine ⟨2249013616679+7625597484987*z, ?_, ?_⟩
  · unfold b Phase1107GuardedCandidate.a; omega
  · unfold Phase1107GuardedCandidate.Guard; omega

theorem hit_iff (t : Nat) :
    Phase1107GuardedCandidate.Cut (b t) ↔ t%268435456=79169533 := by
  constructor
  · rintro ⟨u,hu,_⟩
    unfold b Phase1107GuardedCandidate.a at hu
    have hh := congrArg (fun x : Nat => (256732531*x)%17179869184) hu
    change (256732531*(256717880430739 + 488038239039168*t))%17179869184 =
      (256732531*(11239179347+17179869184*u))%17179869184 at hh
    simp only [Nat.mul_add,← Nat.mul_assoc] at hh
    have L : ((256732531*256717880430739)+(256732531*488038239039168)*t)%17179869184 =
        (4569893129+64*(t%268435456))%17179869184 := by
      have hA : (256732531*256717880430739)%17179869184=4569893129 := by decide
      have hD : (256732531*488038239039168)%17179869184=64 := by decide
      rw [Nat.add_mod,hA,Nat.mul_mod _ t,hD]
      have hM : (64*(t%17179869184))%17179869184=64*(t%268435456) := by
        rw [show 17179869184=64*268435456 by decide, Nat.mul_mod_mul_left]
        rw [Nat.mod_mod_of_dvd t (by decide : 268435456 ∣ 64*268435456)]
      rw [hM]
    have R : ((256732531*11239179347)+(256732531*17179869184)*u)%17179869184 =
        9636743241 := by
      have hA : (256732531*11239179347)%17179869184=9636743241 := by decide
      have hD : (256732531*17179869184)%17179869184=0 := by decide
      rw [Nat.add_mod,hA,Nat.mul_mod _ u,hD,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
    rw [L,R] at hh
    clear hu L R
    generalize h : t%268435456 = v at hh ⊢
    have hv : v<268435456 := h ▸ Nat.mod_lt _ (by decide)
    clear h
    by_cases hlt : 4569893129+64*v < 17179869184
    · rw [Nat.mod_eq_of_lt hlt] at hh
      omega
    · have hge : 17179869184 ≤ 4569893129+64*v := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hh
      omega
  · intro h
    have e : t = 79169533+268435456*(t/268435456) := by omega
    rw [e]
    exact hit _
#print axioms hit
#print axioms hit_iff
end GapSeven205WideCollision
