import CollatzResidualBase0T14

/-! Restore the missing transfer via the other residual, directly.
    The joint equivalence is preserved without assuming the full LowResidual0. -/
namespace CollatzResidualBase0T29
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open CollatzResidualBase0T11 (a b v cut bridge back)
open CollatzResidualP2H0 (Remaining65)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 29+729*q
def param (q : Nat) := 431990+10616832*q
def Guard (q : Nat) : Prop := t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0T14.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0T14.Removed x := by
  obtain ⟨q,rfl,_⟩ := h
  rintro (((((⟨s,e,ne,_⟩ | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,ne,_⟩) | ⟨s,e,_⟩)
  · unfold u t at e; omega
  · unfold u t CollatzResidualBase0Ternary81.t at e; omega
  · unfold u t CollatzResidualBase0T5.t at e; omega
  · unfold u t CollatzResidualBase0T8.t at e; omega
  · unfold u t CollatzResidualBase0T11.t at e; omega
  · unfold u t CollatzResidualBase0T14.t at e; omega

theorem first : Added 22780 := ⟨0,rfl,by unfold Guard t; decide⟩

theorem support32 {x : Nat} (h : Removed x) : x%32=28 := by
  rcases h with old | ⟨q,rfl,_⟩
  · exact CollatzResidualBase0T14.support32 old
  · unfold u; omega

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

private theorem outside_monks {x : Nat} (phase : x%16=7) (p : Nat) :
    x ≠ EncuentroAntecedentes.u p := by
  unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem from65 (other : Remaining65) {x : Nat} (phase : x%16=7)
    (ternary : x%81=65) : Transfer x := by
  have odd : x%2=1 := by omega
  have low : LowRank x := ⟨0,x+2,by decide,by omega,by simp⟩
  have eligible : Eligible65 x := by
    refine ⟨ternary,by omega,?_⟩
    rintro (⟨j,e⟩ | ⟨j,_,_,_,e,_,_,_⟩ | ⟨j,e,_⟩)
    · unfold Base65Odd.seed at e; omega
    · unfold Base65Nexo.seed at e; omega
    · unfold Base65H0.seed Base65Nexo.seed at e; omega
  refine other x low eligible ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2Transfer16.u at odd
    omega
  · rintro ⟨j, same⟩
    rw [same, K2D12LowResidual.u_value] at odd
    omega
  · intro member
    obtain ⟨j, same⟩ := (K2LongParameter.family_iff_parameter _).mpr member
    rw [same] at odd
    unfold K2LongLowResidual.U at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2DoubleShadow46R5.u at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold D2Row151LowResidual.index at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold D2Row379LowResidual.index at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2DoubleShadow46R5Complement.selected K2DoubleShadow46R5Complement.u at odd
    omega
  · rintro ⟨r, same⟩
    exact outside_monks phase (EncuentroAntecedentes.parameter r) same
  · rintro (⟨e, j, same⟩ | ⟨r, same⟩)
    · rw [same] at odd
      unfold CollatzResidualEleven.k2Index K2DoubleShadow46R5Complement.u at odd
      omega
    · exact outside_monks phase (OtroCilindro.parameter r) same
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2DoubleShadow46R5Complement.u at odd
    omega
  · rintro ⟨r, same⟩
    exact outside_monks phase (MonksResiduoUno.parameter r) same
  · rintro ⟨j, same⟩
    rw [same, K2CogenticR26.index_value] at odd
    omega
  · rintro ⟨s,same⟩
    rw [same, P2H0Transfer.historical] at phase
    unfold DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed at phase
    omega

theorem cross (rem : Remaining0) (other : Remaining65) (p : Nat)
    (phase : v p%81=65) : Transfer (a p) := by
  have pb : Transfer (b p) := multipleEight rem (by unfold b; omega) (by unfold b; omega)
  have pv : Transfer (v p) := from65 other (by unfold v; omega) phase
  intro hx
  have xb := (converges_shift _ 2).mpr hx
  rw [(cut p).1] at xb
  have xv : Converges (X (v p)) :=
    (converges_shift _ 5).mp (by rw [(bridge p).1]; exact pb xb)
  have yc := (converges_shift _ 3).mpr (pv xv)
  rwa [(back p).1] at yc

theorem labels (q : Nat) : c (t q) = a (param q) ∧ v (param q)%81=65 ∧
    3 ∣ v (param q)+1 ∧ 27 ∣ c (t q)+1 := by
  unfold c t a param v
  omega

theorem indirect (rem : Remaining0) (other : Remaining65) (q : Nat) :
    Transfer (c (t q)) := by
  rw [(labels q).1]
  exact cross rem other _ (labels q).2.1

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

theorem transfer (rem : Remaining0) (other : Remaining65) (q : Nat) (g : Guard q) : Transfer (u (t q)) := by
  obtain ⟨pi,pj⟩ := firstTwo rem (t q) g
  have pc := indirect rem other q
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

theorem first_transfer (rem : Remaining0) (other : Remaining65) : Transfer 22780 :=
  transfer rem other 0 (by unfold Guard t; decide)

theorem remaining_iff (other : Remaining65) :
    CollatzResidualBase0T14.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old x low el free
    exact old x low el (fun h => free (Or.inl h))
  · intro rem x low el old
    by_cases h : Added x
    · obtain ⟨q,rfl,g⟩ := h
      exact transfer rem other q g
    · exact rem x low el (fun r => r.elim old h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) := by
  rw [CollatzResidualBase0T14.convergence_iff_remaining]
  exact ⟨fun h => ⟨(remaining_iff h.2).mp h.1,h.2⟩,
         fun h => ⟨(remaining_iff h.2).mpr h.1,h.2⟩⟩
end CollatzResidualBase0T29
