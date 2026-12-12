import CollatzResidualBase0T11

/-! Discharge the ineligible transfer at c by two transfers off the
    enlarged support. No assumption on convergence of smaller inputs. -/
namespace CollatzResidualBase0T14
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 5+9*q
def b (q : Nat) := 5937480+9437184*q
def v0 (q : Nat) := 291549196+536870912*q
def v1 (q : Nat) := 235253083+268435456*q
def v2 (q : Nat) := 1801475618+8589934592*q

def Phase (q : Nat) : Prop := q%9≠0 ∧ q%9≠5 ∧ q%9≠7
def Guard (q : Nat) : Prop := Phase q ∧ t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0T11.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0T11.Removed x := by
  obtain ⟨q,rfl,g⟩ := h
  have hq := g.1.1
  rintro ((((⟨s,e,ne,_⟩ | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩)
  · unfold u t at e
    omega
  · unfold u t CollatzResidualBase0Ternary81.t at e
    omega
  · unfold u t CollatzResidualBase0T5.t at e
    omega
  · unfold u t CollatzResidualBase0T8.t at e
    omega
  · unfold u t CollatzResidualBase0T11.t at e
    omega

theorem first : Added 11260 := ⟨1,rfl,by unfold Guard Phase t; decide⟩

theorem failed_direct (q : Nat) : 3 ∣ c (t q)+1 :=
  (CollatzResidualBase0W768.ternary _).mpr (by unfold t; omega)

theorem cut (q : Nat) :
    Path (X (c (t q))) 2 (X (b q)) 0 0 "EE" := by
  have p : Path 71249768 2 17812442 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (c (t q)) = 71249768 + 2^2*(28311552*q) by unfold X c t; omega,
      show X (b q) = 17812442 + 3^0*(28311552*q) by unfold X b; omega]
  exact liftPath p (28311552*q)

theorem bridge0 (q : Nat) :
    Path (X (v0 q)) 9 (Y (b (3*q+1))) 5 1006 "EOOEEOOEO" := by
  have p : Path 874647590 9 415115948 5 1006 "EOOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (v0 q) = 874647590 + 2^9*(3145728*q) by unfold X v0; omega,
      show Y (b (3*q+1)) = 415115948 + 3^5*(3145728*q) by unfold Y b; omega]
  exact liftPath p (3145728*q)

theorem back0 (q : Nat) :
    Path (Y (v0 q)) 7 (Y (c (t (3*q+1)))) 3 184 "EEEOOEO" := by
  have p : Path 7871828312 7 1660463786 3 184 "EEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (v0 q) = 7871828312 + 2^7*(113246208*q) by unfold Y v0; omega,
      show Y (c (t (3*q+1))) = 1660463786 + 3^3*(113246208*q) by unfold Y c t; omega]
  exact liftPath p (113246208*q)

theorem bridge1 (q : Nat) :
    Path (X (v1 q)) 8 (Y (b (3*q+2))) 5 503 "OOEEOOEO" := by
  have p : Path 705759251 8 669919916 5 503 "OOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (v1 q) = 705759251 + 2^8*(3145728*q) by unfold X v1; omega,
      show Y (b (3*q+2)) = 669919916 + 3^5*(3145728*q) by unfold Y b; omega]
  exact liftPath p (3145728*q)

theorem back1 (q : Nat) :
    Path (Y (v1 q)) 6 (Y (c (t (3*q+2)))) 3 65 "OEEOEO" := by
  have p : Path 6351833261 6 2679679658 3 65 "OEEOEO" := by unfold Path; decide +kernel
  rw [show Y (v1 q) = 6351833261 + 2^6*(113246208*q) by unfold Y v1; omega,
      show Y (c (t (3*q+2))) = 2679679658 + 3^3*(113246208*q) by unfold Y c t; omega]
  exact liftPath p (113246208*q)

theorem bridge2 (q : Nat) :
    Path (X (v2 q)) 13 (Y (b (3*q))) 5 14152 "EEEOEEOEEOOEO" := by
  have p : Path 5404426856 13 160311980 5 14152 "EEEOEEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (v2 q) = 5404426856 + 2^13*(3145728*q) by unfold X v2; omega,
      show Y (b (3*q)) = 160311980 + 3^5*(3145728*q) by unfold Y b; omega]
  exact liftPath p (3145728*q)

theorem back2 (q : Nat) :
    Path (Y (v2 q)) 11 (Y (c (t (3*q)))) 3 1810 "EOEEEEEEOEO" := by
  have p : Path 48639841706 11 641247914 3 1810 "EOEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (v2 q) = 48639841706 + 2^11*(113246208*q) by unfold Y v2; omega,
      show Y (c (t (3*q))) = 641247914 + 3^3*(113246208*q) by unfold Y c t; omega]
  exact liftPath p (113246208*q)

theorem support32 {x : Nat} (h : Removed x) : x%32=28 := by
  rcases h with (((((⟨s,rfl,_⟩ | ⟨s,rfl,_⟩) | ⟨s,rfl,_⟩) | ⟨s,rfl,_⟩) | ⟨s,rfl,_⟩) | ⟨s,rfl,_⟩) <;> unfold u <;> omega

theorem support {x : Nat} (h : Removed x) : x%8=4 := by
  have := support32 h
  omega

private theorem multipleEight (rem : Remaining0) {x : Nat} (even : x%8=0)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  refine rem x ⟨1,(x+2)/2,by decide,by omega,by omega⟩ ⟨ter,?_,?_⟩ ?_
  · rintro ⟨m,e⟩; omega
  · rintro (⟨a,k,d,e,r,_⟩ | ⟨a,_,_,e,_,_⟩)
    · rw [Nat.mul_assoc] at r
      omega
    · omega
  · intro h; have := support h; omega

theorem auxiliary (rem : Remaining0) {x : Nat} (phase : x%32=12 ∨ x%32=27 ∨ x%32=2)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  apply rem
  · rcases phase with ha|ha|ha
    · exact ⟨1,(x+2)/2,by decide,by omega,by omega⟩
    · exact ⟨0,x+2,by decide,by omega,by simp⟩
    · exact ⟨2,(x+2)/4,by decide,by omega,by omega⟩
  · refine ⟨ter,by omega,?_⟩
    rintro (⟨a,k,d,e,r,odd⟩ | ⟨a,_,_,e,_,_⟩)
    · cases k with
      | zero => simp only [Nat.pow_zero, Nat.one_mul] at r odd; omega
      | succ k =>
        rw [Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, ← Nat.mul_assoc 2 4, Nat.mul_assoc] at r
        omega
    · omega
  · intro h; have := support32 h; omega

theorem indirect (rem : Remaining0) (q : Nat) (ok : Phase q) : Transfer (c (t q)) := by
  have pb : Transfer (b q) := multipleEight rem (by unfold b; omega) (by unfold b; omega)
  intro hx
  have xb := (converges_shift _ 2).mpr hx
  rw [(cut q).1] at xb
  have yb := pb xb
  unfold Phase at ok
  have hh : q%3=1 ∨ q%3=2 ∨ q%3=0 := by omega
  rcases hh with hh | hh | hh
  · obtain ⟨k,rfl⟩ : ∃ k, q=3*k+1 := ⟨q/3, by omega⟩
    have ter : ¬3 ∣ v0 k+1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have e : (v0 k+1)%3 = ((1+(2*(k%3))%3)%3+1)%3 := by
        unfold v0
        rw [Nat.add_mod, Nat.add_mod 291549196, Nat.mul_mod]
      rw [e]
      omega
    have pv := auxiliary rem (x:=v0 k) (by unfold v0; omega) ter
    have xv : Converges (X (v0 k)) :=
      (converges_shift _ 9).mp (by rwa [(bridge0 k).1])
    have yc := (converges_shift _ 7).mpr (pv xv)
    rwa [(back0 k).1] at yc
  · obtain ⟨k,rfl⟩ : ∃ k, q=3*k+2 := ⟨q/3, by omega⟩
    have ter : ¬3 ∣ v1 k+1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have e : (v1 k+1)%3 = ((1+(1*(k%3))%3)%3+1)%3 := by
        unfold v1
        rw [Nat.add_mod, Nat.add_mod 235253083, Nat.mul_mod]
      rw [e]
      omega
    have pv := auxiliary rem (x:=v1 k) (by unfold v1; omega) ter
    have xv : Converges (X (v1 k)) :=
      (converges_shift _ 8).mp (by rwa [(bridge1 k).1])
    have yc := (converges_shift _ 6).mpr (pv xv)
    rwa [(back1 k).1] at yc
  · obtain ⟨k,rfl⟩ : ∃ k, q=3*k := ⟨q/3, by omega⟩
    have ter : ¬3 ∣ v2 k+1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have e : (v2 k+1)%3 = ((2+(2*(k%3))%3)%3+1)%3 := by
        unfold v2
        rw [Nat.add_mod, Nat.add_mod 1801475618, Nat.mul_mod]
      rw [e]
      omega
    have pv := auxiliary rem (x:=v2 k) (by unfold v2; omega) ter
    have xv : Converges (X (v2 k)) :=
      (converges_shift _ 13).mp (by rwa [(bridge2 k).1])
    have yc := (converges_shift _ 11).mpr (pv xv)
    rwa [(back2 k).1] at yc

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

theorem first_transfer (rem : Remaining0) : Transfer 11260 :=
  transfer rem 1 (by unfold Guard Phase t; decide)

theorem remaining_iff : CollatzResidualBase0T11.Remaining0 ↔ Remaining0 := by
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
  CollatzResidualBase0T11.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0T14
