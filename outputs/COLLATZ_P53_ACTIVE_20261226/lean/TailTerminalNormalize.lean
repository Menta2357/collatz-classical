import TailTerminalEscapeReturn
namespace TailTerminalNormalize
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def src (h d : Nat) : Nat := 2+4*(4^h*d)
def dst (h d : Nat) : Nat := 2+3^(h+1)*d
theorem normalize (h d : Nat) :
    orbit (src h d) (2+2*h)=dst h d ∧
    orbit (9*src h d-10) (2+2*h)=3*dst h d-4 := by
  have E := GapSixSecondZ.entry (4^h*d)
  have J := GapSixSecondCorridor.jump h (3*d)
  have eq : 3*(4^h*d)=4^h*(3*d) := by ac_rfl
  have eq3 : 3^(h+1)*d=3^h*(3*d) := by rw [Nat.pow_succ,Nat.mul_assoc]
  constructor
  · unfold src dst
    rw [orbit_add,E.2,eq,J.2,eq3]
  · unfold src dst
    rw [show 9*(2+4*(4^h*d))-10=8+36*(4^h*d) by omega,orbit_add,E.1,
      show 9*(4^h*d)=3*(4^h*(3*d)) by rw [←eq]; omega,J.1,eq3]
    omega
theorem smaller (h d : Nat) (hd : 0<d) : dst h d<src h d := by
  have le : 3^h≤4^h := Nat.pow_le_pow_left (by decide) _
  have p : 0<4^h := Nat.pow_pos (by decide)
  have lt : 3^(h+1)<4^(h+1) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have q := Nat.mul_lt_mul_of_pos_right lt hd
  unfold src dst
  rw [show 4*(4^h*d)=4^(h+1)*d by rw [Nat.pow_succ]; ac_rfl]
  omega
theorem normalizeIff (h d : Nat) :
    (Converges (src h d) ↔ Converges (9*src h d-10)) ↔
    (Converges (dst h d) ↔ Converges (3*dst h d-4)) := by
  have E := normalize h d
  have a := (converges_shift (src h d) (2+2*h)).symm
  have b := (converges_shift (9*src h d-10) (2+2*h)).symm
  rw [E.1] at a
  rw [E.2] at b
  constructor
  · intro ih
    exact a.symm.trans (ih.trans b)
  · intro ih
    exact a.trans (ih.trans b.symm)
theorem factor4 (t : Nat) (ht : 0<t) :
    ∃ h d : Nat, 0<d ∧ d%4≠0 ∧ t=4^h*d := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hz : t%4=0
    · obtain ⟨h,d,hd,hn,eq⟩ := ih (t/4) (by omega) (by omega)
      refine ⟨h+1,d,hd,hn,?_⟩
      calc
        t=4*(t/4) := by omega
        _=4*(4^h*d) := by rw [eq]
        _=4^(h+1)*d := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0,t,ht,hz,by simp⟩
theorem allEven (S : Nat) (hs : 2<S) (hm : S%4=2) :
    ∃ h d, 0<d ∧ d%4≠0 ∧ S=src h d ∧ dst h d<S ∧
      ((Converges S ↔ Converges (9*S-10)) ↔
        (Converges (dst h d) ↔ Converges (3*dst h d-4))) := by
  obtain ⟨h,d,hd,hn,eq⟩ := factor4 (S/4) (by omega)
  have es : S=src h d := by unfold src; omega
  refine ⟨h,d,hd,hn,es,?_,?_⟩
  · rw [es]
    exact smaller h d hd
  · rw [es]
    exact normalizeIff h d
#print axioms normalize
#print axioms smaller
#print axioms normalizeIff
#print axioms factor4
#print axioms allEven
end TailTerminalNormalize
