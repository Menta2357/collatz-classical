import CollatzResidualBase0T8

/-! Discharge the ineligible transfer at c by two transfers off the
    enlarged support. No assumption on convergence of smaller inputs. -/
namespace CollatzResidualBase0T11
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 2+9*q
def a (p : Nat) := 98+288*p
def b (p : Nat) := 24+72*p
def v (p : Nat) := 87+256*p

def Guard (q : Nat) : Prop := q%3≠0 ∧ t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0T8.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0T8.Removed x := by
  obtain ⟨q,rfl,g⟩ := h
  have hq := g.1
  rintro (((⟨s,e,ne,_⟩ | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩)
  · unfold u t at e
    omega
  · unfold u t CollatzResidualBase0Ternary81.t at e
    omega
  · unfold u t CollatzResidualBase0T5.t at e
    omega
  · unfold u t CollatzResidualBase0T8.t at e
    omega

theorem first : Added 8956 := ⟨1,rfl,by unfold Guard t; decide⟩

theorem failed_direct (q : Nat) : 3 ∣ c (t q)+1 :=
  (CollatzResidualBase0W768.ternary _).mpr (by unfold t; omega)

theorem cut (p : Nat) :
    Path (X (a p)) 2 (X (b p)) 0 0 "EE" := by
  have hp : Path 296 2 74 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (a p) = 296 + 2^2*(216*p) by unfold X a; omega,
      show X (b p) = 74 + 3^0*(216*p) by unfold X b; omega]
  exact liftPath hp (216*p)

theorem bridge (p : Nat) :
    Path (X (v p)) 5 (Y (b p)) 4 73 "OOOEO" := by
  have hp : Path 263 5 668 4 73 "OOOEO" := by unfold Path; decide +kernel
  rw [show X (v p) = 263 + 2^5*(24*p) by unfold X v; omega,
      show Y (b p) = 668 + 3^4*(24*p) by unfold Y b; omega]
  exact liftPath hp (24*p)

theorem back (p : Nat) :
    Path (Y (v p)) 3 (Y (a p)) 2 7 "OEO" := by
  have hp : Path 2369 3 2666 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show Y (v p) = 2369 + 2^3*(864*p) by unfold Y v; omega,
      show Y (a p) = 2666 + 3^2*(864*p) by unfold Y a; omega]
  exact liftPath hp (864*p)

theorem support {x : Nat} (h : Removed x) : x%8=4 := by
  rcases h with old | ⟨q,rfl,_⟩
  · exact CollatzResidualBase0T8.support old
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

theorem obstruction (p : Nat) : 3 ∣ v p+1 ↔ 27 ∣ a p+1 := by
  unfold a v
  omega

theorem relay (rem : Remaining0) (p : Nat) (ok : ¬27 ∣ a p+1) :
    Transfer (a p) := by
  have pb : Transfer (b p) := multipleEight rem (by unfold b; omega) (by unfold b; omega)
  have pv : Transfer (v p) := by
    refine rem _ ⟨0,v p+2,by decide,by unfold v; omega,by simp⟩
      ⟨fun d => ok ((obstruction p).mp d),by unfold v; omega,?_⟩ ?_
    · unfold v
      rintro (⟨d,_,_,e,_,_⟩ | ⟨d,_,_,e,_,_⟩) <;> omega
    · intro h; have hh := support h; unfold v at hh; omega
  intro hx
  have xb := (converges_shift _ 2).mpr hx
  rw [(cut p).1] at xb
  have xv : Converges (X (v p)) :=
    (converges_shift _ 5).mp (by rw [(bridge p).1]; exact pb xb)
  have yc := (converges_shift _ 3).mpr (pv xv)
  rwa [(back p).1] at yc

theorem exact_reserve_two (rem : Remaining0) (x : Nat) (phase : x%32=2)
    (div : 9 ∣ x+1) (ok : ¬27 ∣ x+1) : Transfer x := by
  have h : x = a (x/288) := by unfold a; omega
  have hx := relay rem (x/288) (by rwa [← h])
  rwa [← h] at hx

theorem indirect (rem : Remaining0) (q : Nat) (ok : q%3≠0) : Transfer (c (t q)) := by
  apply exact_reserve_two rem <;> unfold c t <;> omega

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

theorem first_transfer (rem : Remaining0) : Transfer 8956 :=
  transfer rem 1 (by unfold Guard t; decide)

theorem remaining_iff : CollatzResidualBase0T8.Remaining0 ↔ Remaining0 := by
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
  CollatzResidualBase0T8.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0T11
