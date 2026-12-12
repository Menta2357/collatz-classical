import CollatzResidualBase0T5

/-! Discharge the ineligible transfer at c by two transfers off the
    enlarged support. No assumption on convergence of smaller inputs. -/
namespace CollatzResidualBase0T8
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 8+9*q
def b (q : Nat) := 9083208+9437184*q
def v0 (q : Nat) := 1033467298+3221225472*q
def v1 (q : Nat) := 526802280+268435456*q

def Guard (q : Nat) : Prop := t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0T5.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0T5.Removed x := by
  obtain ⟨q,rfl,_⟩ := h
  rintro ((⟨s,e,ne,_⟩ | ⟨s,e,_⟩) | ⟨s,e,_⟩)
  · unfold u t at e
    omega
  · unfold u t CollatzResidualBase0Ternary81.t at e
    omega
  · unfold u t CollatzResidualBase0T5.t at e
    omega

theorem first : Added 6652 := ⟨0,rfl,by unfold Guard t; decide⟩

theorem failed_direct (q : Nat) : 3 ∣ c (t q)+1 :=
  (CollatzResidualBase0W768.ternary _).mpr (by unfold t; omega)

theorem cut (q : Nat) :
    Path (X (c (t q))) 2 (X (b q)) 0 0 "EE" := by
  have p : Path 108998504 2 27249626 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (c (t q)) = 108998504 + 2^2*(28311552*q) by unfold X c t; omega,
      show X (b q) = 27249626 + 3^0*(28311552*q) by unfold X b; omega]
  exact liftPath p (28311552*q)

theorem bridge0 (q : Nat) :
    Path (X (v0 q)) 10 (Y (b (3*q))) 4 1688 "EEEOEEOOEO" := by
  have p : Path 3100401896 10 245246636 4 1688 "EEEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (v0 q) = 3100401896 + 2^10*(9437184*q) by unfold X v0; omega,
      show Y (b (3*q)) = 245246636 + 3^4*(9437184*q) by unfold Y b; omega]
  exact liftPath p (9437184*q)

theorem back0 (q : Nat) :
    Path (Y (v0 q)) 8 (Y (c (t (3*q)))) 2 134 "EOEEEEEO" := by
  have p : Path 27903617066 8 980986538 2 134 "EOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (v0 q) = 27903617066 + 2^8*(339738624*q) by unfold Y v0; omega,
      show Y (c (t (3*q))) = 980986538 + 3^2*(339738624*q) by unfold Y c t; omega]
  exact liftPath p (339738624*q)

theorem bridge1 (q : Nat) :
    Path (X (v1 q)) 8 (Y (b (q+1))) 4 422 "EOEEOOEO" := by
  have p : Path 1580406842 8 500050604 4 422 "EOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (v1 q) = 1580406842 + 2^8*(3145728*q) by unfold X v1; omega,
      show Y (b (q+1)) = 500050604 + 3^4*(3145728*q) by unfold Y b; omega]
  exact liftPath p (3145728*q)

theorem back1 (q : Nat) :
    Path (Y (v1 q)) 6 (Y (c (t (q+1)))) 2 20 "EEOOEE" := by
  have p : Path 14223661580 6 2000202410 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (v1 q) = 14223661580 + 2^6*(113246208*q) by unfold Y v1; omega,
      show Y (c (t (q+1))) = 2000202410 + 3^2*(113246208*q) by unfold Y c t; omega]
  exact liftPath p (113246208*q)

theorem support {x : Nat} (h : Removed x) : x%8=4 := by
  rcases h with old | ⟨q,rfl,_⟩
  · exact CollatzResidualBase0T5.support old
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

theorem even_aux (rem : Remaining0) (q : Nat) : Transfer (v0 q) := by
  refine rem _ ⟨2,(v0 q+2)/4,by decide,by unfold v0; omega,by unfold v0; omega⟩
      ⟨by unfold v0; omega,by unfold v0; omega,?_⟩ ?_
  · unfold v0
    rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
  · intro h; have hh := support h; unfold v0 at hh; omega

theorem obstruction (q : Nat) : 3 ∣ v1 q+1 ↔ q%3=2 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have e : (v1 q+1)%3 = ((0+(1*(q%3))%3)%3+1)%3 := by
    unfold v1
    rw [Nat.add_mod, Nat.add_mod 526802280, Nat.mul_mod]
  rw [e]
  omega

theorem indirect (rem : Remaining0) (q : Nat) : Transfer (c (t q)) := by
  have pb : Transfer (b q) := multipleEight rem (by unfold b; omega) (by unfold b; omega)
  intro hx
  have xb := (converges_shift _ 2).mpr hx
  rw [(cut q).1] at xb
  have yb := pb xb
  by_cases h : q%3=0
  · obtain ⟨z,rfl⟩ : ∃ z, q=3*z := ⟨q/3, by omega⟩
    have xv : Converges (X (v0 z)) :=
      (converges_shift _ 10).mp (by rwa [(bridge0 z).1])
    have yc := (converges_shift _ 8).mpr (even_aux rem z xv)
    rwa [(back0 z).1] at yc
  · obtain ⟨z,rfl⟩ : ∃ z, q=z+1 := ⟨q-1, by omega⟩
    have pv : Transfer (v1 z) := multipleEight rem (by unfold v1; omega)
      (fun d => by have := (obstruction z).mp d; omega)
    have xv : Converges (X (v1 z)) :=
      (converges_shift _ 8).mp (by rwa [(bridge1 z).1])
    have yc := (converges_shift _ 6).mpr (pv xv)
    rwa [(back1 z).1] at yc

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
  obtain ⟨pi,pj⟩ := firstTwo rem (t q) g
  have pc := indirect rem q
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

theorem first_transfer (rem : Remaining0) : Transfer 6652 :=
  transfer rem 0 (by unfold Guard t; decide)

theorem remaining_iff : CollatzResidualBase0T5.Remaining0 ↔ Remaining0 := by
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
  CollatzResidualBase0T5.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0T8
