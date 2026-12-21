import Phase85UnweightedCore
namespace Phase85Unweighted
open CollatzCharacterBridge.CoberturaInverted
structure Link where
  c : Prog
  j : Nat
  k : Nat
def chainOK (a : Prog) (p : Prog) (j : Nat) (q : Prog) (k : Nat) : List Link → Bool
  | [] => meet p j q k
  | h::ls => decide (h.c.a < a.a) && decide (h.c.d ≤ a.d) &&
      meet p j (xp h.c) h.j && chainOK a (yp h.c) h.k q k ls
theorem shift_meet (p : Prog) (j : Nat) (q : Prog) (k : Nat)
    (h : meet p j q k=true) (t : Nat) :
    Converges (p.at t) → Converges (q.at t) := by
  intro u
  have v := (converges_shift (p.at t) j).mpr u
  rw [meet_sound p j q k h t] at v
  exact (converges_shift (q.at t) k).mp v

theorem chain_sound (a p : Prog) (j : Nat) (q : Prog) (k : Nat) (ls : List Link)
    (h : chainOK a p j q k ls=true) (t : Nat) (ih : ∀ i<a.at t, Transfer i) :
    Converges (p.at t) → Converges (q.at t) := by
  induction ls generalizing p j with
  | nil => exact shift_meet p j q k h t
  | cons f ls aux =>
    simp only [chainOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb,hd⟩,hm⟩,rest⟩ := h
    have hc : f.c.at t<a.at t :=
      Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right t hd)
    intro u
    have v := shift_meet p j (xp f.c) f.j hm t u
    rw [xp_at] at v
    have w := ih (f.c.at t) hc v
    rw [← yp_at] at w
    exact aux (yp f.c) f.k rest w

def Covers (a d : Nat) : Prop := ∀ t : Nat,
    (∀ i<a+d*t, Transfer i) → Transfer (a+d*t)

theorem row (a : Prog) (u v : Nat) (ls : List Link)
    (h : chainOK a (xp a) u (yp a) v ls=true) : Covers a.a a.d := by
  intro t ih
  have aux := chain_sound a (xp a) u (yp a) v ls h t ih
  rw [xp_at,yp_at] at aux
  exact aux

theorem split_cover (a d : Nat) (hl : Covers a (2*d)) (hr : Covers (a+d) (2*d)) :
    Covers a d := by
  intro t
  have h := Nat.mod_add_div t 2
  by_cases e : t%2=0
  · have eq : a+d*t = a+(2*d)*(t/2) := by
      conv => lhs; rw [show t=2*(t/2) by omega]
      rw [← Nat.mul_assoc,Nat.mul_comm d 2]
    rw [eq]
    exact hl (t/2)
  · have eq : a+d*t = a+d+(2*d)*(t/2) := by
      conv => lhs; rw [show t=1+2*(t/2) by omega]
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
    rw [eq]
    exact hr (t/2)
#print axioms row
#print axioms split_cover
end Phase85Unweighted
