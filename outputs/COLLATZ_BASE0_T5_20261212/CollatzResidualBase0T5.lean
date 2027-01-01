import CollatzResidualBase0Ternary81

/-! Discharge the ineligible transfer at c by two transfers off the
    enlarged support. No assumption on convergence of smaller inputs. -/
namespace CollatzResidualBase0T5
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 5+81*q
def b (q : Nat) := 5937480+84934656*q
def v (q : Nat) := 600491872+8589934592*q

def Guard (q : Nat) : Prop := q%3≠2 ∧ t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0Ternary81.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0Ternary81.Removed x := by
  obtain ⟨q,rfl,_⟩ := h
  rintro (⟨s,e,ne,_⟩ | ⟨s,e,_⟩)
  · unfold u t at e
    omega
  · unfold u t CollatzResidualBase0Ternary81.t at e
    omega

theorem first : Added 4348 := ⟨0,rfl,by unfold Guard t; decide⟩

theorem failed_direct (q : Nat) : 3 ∣ c (t q)+1 :=
  (CollatzResidualBase0W768.ternary _).mpr (by unfold t; omega)

theorem cut (q : Nat) :
    Path (X (c (t q))) 2 (X (b q)) 0 0 "EE" := by
  have p : Path 71249768 2 17812442 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (c (t q)) = 71249768 + 2^2*(254803968*q) by unfold X c t; omega,
      show X (b q) = 17812442 + 3^0*(254803968*q) by unfold X b; omega]
  exact liftPath p (254803968*q)

theorem bridge (q : Nat) :
    Path (X (v q)) 13 (Y (b q)) 6 14638 "EOEOEEOEEOOEO" := by
  have p : Path 1801475618 13 160311980 6 14638 "EOEOEEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (v q) = 1801475618 + 2^13*(3145728*q) by unfold X v; omega,
      show Y (b q) = 160311980 + 3^6*(3145728*q) by unfold Y b; omega]
  exact liftPath p (3145728*q)

theorem back (q : Nat) :
    Path (Y (v q)) 11 (Y (c (t q))) 4 2188 "EEOEEOEEOEO" := by
  have p : Path 16213280564 11 641247914 4 2188 "EEOEEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (v q) = 16213280564 + 2^11*(113246208*q) by unfold Y v; omega,
      show Y (c (t q)) = 641247914 + 3^4*(113246208*q) by unfold Y c t; omega]
  exact liftPath p (113246208*q)

theorem support {x : Nat} (h : Removed x) : x%8=4 := by
  rcases h with old | ⟨q,rfl,_⟩
  · exact CollatzResidualBase0Ternary81.support old
  · unfold u; omega

private theorem multipleEight (rem : Remaining0) {x : Nat} (even : x%8=0)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  refine rem x ⟨1,(x+2)/2,by decide,by omega,by omega⟩ ⟨ter,?_,?_⟩ ?_
  · rintro ⟨m,e⟩; omega
  · rintro (⟨a,k,d,e,r,_⟩ | ⟨a,_,_,e,_,_⟩)
    · rw [Nat.mul_assoc] at r
      omega
    · omega
  · intro h; have := support h; omega

theorem obstruction (q : Nat) : 3 ∣ v q+1 ↔ q%3=2 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have e : (v q+1)%3 = ((1+(2*(q%3))%3)%3+1)%3 := by
    unfold v
    rw [Nat.add_mod, Nat.add_mod 600491872, Nat.mul_mod]
  rw [e]
  omega

theorem indirect (rem : Remaining0) (q : Nat) (ok : q%3≠2) :
    Transfer (c (t q)) := by
  have pb : Transfer (b q) := multipleEight rem (by unfold b; omega) (by unfold b; omega)
  have pv : Transfer (v q) :=
    multipleEight rem (by unfold v; omega) (fun d => ok ((obstruction q).mp d))
  intro hx
  have xb := (converges_shift _ 2).mpr hx
  rw [(cut q).1] at xb
  have xv : Converges (X (v q)) :=
    (converges_shift _ 13).mp (by rw [(bridge q).1]; exact pb xb)
  have yc := (converges_shift _ 11).mpr (pv xv)
  rwa [(back q).1] at yc

private theorem firstTwo (rem : Remaining0) (s : Nat) (good : s%1024≠741) :
    Transfer (i s) ∧ Transfer (j s) := by
  constructor
  · refine rem _ ⟨2,(i s+2)/4,by decide,by unfold i; omega,by unfold i; omega⟩
      ⟨by unfold i; omega,by unfold i; omega,?_⟩ ?_
    · unfold i
      rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
    · intro h; have hh := support h; unfold i at hh; omega
  · refine rem _ ⟨0,j s+2,by decide,by unfold j; omega,by simp⟩
      ⟨by unfold j; omega,fun d => good ((dyadic s).mp d),?_⟩ ?_
    · unfold j
      rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
    · intro h; have hh := support h; unfold j at hh; omega

theorem transfer (rem : Remaining0) (q : Nat) (g : Guard q) : Transfer (u (t q)) := by
  obtain ⟨pi,pj⟩ := firstTwo rem (t q) g.2
  have pc := indirect rem q g.1
  intro hx
  have xi : Converges (X (i (t q))) :=
    (converges_shift _ 2).mp (by rwa [(start (t q)).1])
  have xj := (converges_shift _ 7).mpr (pi xi)
  rw [(between (t q)).1] at xj
  have hk := (converges_shift _ 3).mpr (pj xj)
  rw [(left (t q)).1] at hk
  have xc : Converges (X (c (t q))) :=
    (converges_shift _ 22).mp (by rwa [(right (t q)).1])
  have hy := (converges_shift _ 14).mpr (pc xc)
  rwa [(finish (t q)).1] at hy

theorem first_transfer (rem : Remaining0) : Transfer 4348 :=
  transfer rem 0 (by unfold Guard t; decide)

theorem remaining_iff : CollatzResidualBase0Ternary81.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old x low el free
    exact old x low el (fun h => free (Or.inl h))
  · intro rem x low el old
    by_cases h : Added x
    · obtain ⟨q,rfl,g⟩ := h
      exact transfer rem q g
    · exact rem x low el (fun r => r.elim old h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Ternary81.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0T5
