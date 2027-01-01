import CollatzResidualBase0T29

/-! Restore the missing transfer via the other residual, directly.
    The joint equivalence is preserved without assuming the full LowResidual0. -/
namespace CollatzResidualBase0T50
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open CollatzResidualP2H0 (Remaining65)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 50+81*q
def Guard (q : Nat) : Prop := t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0T29.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0T29.Removed x := by
  obtain ⟨q,rfl,_⟩ := h
  rintro ((((((⟨s,e,ne,_⟩ | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,ne,_⟩) | ⟨s,e,hp,_⟩) | ⟨s,e,_⟩)
  · unfold u t at e; omega
  · unfold u t CollatzResidualBase0Ternary81.t at e; omega
  · unfold u t CollatzResidualBase0T5.t at e; omega
  · unfold u t CollatzResidualBase0T8.t at e; omega
  · unfold u t CollatzResidualBase0T11.t at e; omega
  · unfold CollatzResidualBase0T14.Phase at hp
    unfold u t CollatzResidualBase0T14.t at e; omega
  · unfold u t CollatzResidualBase0T29.t at e; omega

theorem first : Added 38908 := ⟨0,rfl,by unfold Guard t; decide⟩

theorem support32 {x : Nat} (h : Removed x) : x%32=28 := by
  rcases h with old | ⟨q,rfl,_⟩
  · exact CollatzResidualBase0T29.support32 old
  · unfold u; omega

theorem support {x : Nat} (h : Removed x) : x%8=4 := by
  have := support32 h
  omega

private theorem outside_monks {x : Nat} (phase : x%16≠15) (p : Nat) :
    x ≠ EncuentroAntecedentes.u p := by
  unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem from65 (other : Remaining65) {x : Nat} (phase : x%16≠15)
    (off : x%4≠0) (low : LowRank x) (ternary : x%81=65) : Transfer x := by
  have eligible : Eligible65 x := by
    refine ⟨ternary,by omega,?_⟩
    rintro (⟨j,e⟩ | ⟨j,_,_,_,e,_,_,_⟩ | ⟨j,e,_⟩)
    · unfold Base65Odd.seed at e; omega
    · unfold Base65Nexo.seed at e; omega
    · unfold Base65H0.seed Base65Nexo.seed at e; omega
  refine other x low eligible ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, same⟩
    rw [same] at off
    unfold K2Transfer16.u at off
    omega
  · rintro ⟨j, same⟩
    rw [same, K2D12LowResidual.u_value] at off
    omega
  · intro member
    obtain ⟨j, same⟩ := (K2LongParameter.family_iff_parameter _).mpr member
    rw [same] at off
    unfold K2LongLowResidual.U at off
    omega
  · rintro ⟨j, same⟩
    rw [same] at off
    unfold K2DoubleShadow46R5.u at off
    omega
  · rintro ⟨j, same⟩
    rw [same] at off
    unfold D2Row151LowResidual.index at off
    omega
  · rintro ⟨j, same⟩
    rw [same] at off
    unfold D2Row379LowResidual.index at off
    omega
  · rintro ⟨j, same⟩
    rw [same] at off
    unfold K2DoubleShadow46R5Complement.selected K2DoubleShadow46R5Complement.u at off
    omega
  · rintro ⟨r, same⟩
    exact outside_monks phase (EncuentroAntecedentes.parameter r) same
  · rintro (⟨e, j, same⟩ | ⟨r, same⟩)
    · rw [same] at off
      unfold CollatzResidualEleven.k2Index K2DoubleShadow46R5Complement.u at off
      omega
    · exact outside_monks phase (OtroCilindro.parameter r) same
  · rintro ⟨j, same⟩
    rw [same] at off
    unfold K2DoubleShadow46R5Complement.u at off
    omega
  · rintro ⟨r, same⟩
    exact outside_monks phase (MonksResiduoUno.parameter r) same
  · rintro ⟨j, same⟩
    rw [same, K2CogenticR26.index_value] at off
    omega
  · rintro ⟨s,same⟩
    rw [same, P2H0Transfer.historical] at phase
    unfold DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed at phase
    omega

theorem phase_iff (s : Nat) : c s%81=65 ↔ s%81=50 := by
  have r : c s%81 = (21+(43*(s%81))%81)%81 := by
    unfold c
    rw [Nat.add_mod, Nat.mul_mod]
  rw [r]
  omega

theorem labels (q : Nat) : c (t q) = 212493602+339738624*q ∧
    c (t q)%8=2 ∧ c (t q)%81=65 ∧ 3 ∣ c (t q)+1 := by
  refine ⟨?_,?_,(phase_iff _).mpr ?_,?_⟩ <;> simp only [c,t] <;> omega

theorem direct (other : Remaining65) (x : Nat) (phase : x%8=2)
    (ternary : x%81=65) : Transfer x :=
  from65 other (by omega) (by omega)
    ⟨2,(x+2)/4,by decide,by omega,by omega⟩ ternary

theorem auxiliary (other : Remaining65) (q : Nat) : Transfer (c (t q)) :=
  direct other _ (labels q).2.1 (labels q).2.2.1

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
  have pc := auxiliary other q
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

theorem first_transfer (rem : Remaining0) (other : Remaining65) : Transfer 38908 :=
  transfer rem other 0 (by unfold Guard t; decide)

theorem remaining_iff (other : Remaining65) :
    CollatzResidualBase0T29.Remaining0 ↔ Remaining0 := by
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
  rw [CollatzResidualBase0T29.convergence_iff_remaining]
  exact ⟨fun h => ⟨(remaining_iff h.2).mp h.1,h.2⟩,
         fun h => ⟨(remaining_iff h.2).mpr h.1,h.2⟩⟩
end CollatzResidualBase0T50
