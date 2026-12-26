import RankGate
import PortV7J2Union501
import CollatzResidualBase0Rank0P53Full2065
namespace RebaseGate92AndV7Full2065
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open Full2065 (a b c Full)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
private theorem meet_ab (t : Nat) : Converges (X (a t)) → Converges (X (b t)) := by
  have h := shift_meet (xp ⟨2065,463856467968⟩) 34 (xp ⟨261,57982058496⟩) 31 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_bc (t : Nat) : Converges (Y (b t)) → Converges (X (c t)) := by
  have h := shift_meet (yp ⟨261,57982058496⟩) 31 (xp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_ca (t : Nat) : Converges (Y (c t)) → Converges (Y (a t)) := by
  have h := shift_meet (yp ⟨3921,880602513408⟩) 27 (yp ⟨2065,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route (t : Nat) (pb : Transfer (b t)) (pc : Transfer (c t)) : Transfer (a t) :=
  fun hx => meet_ca t (pc (meet_bc t (pb (meet_ab t hx))))


def Union (g : Nat → Prop) (i : Nat) := Full2065.Candidate i ∨ g i

theorem rebase (base g : Nat → Prop)
    (old : Rest base ↔ Rest g)
    (sub : ∀ i, base i → Full2065.Candidate i)
    (historicalIn : ∀ i, Blind2.Removed i → g i)
    (notB : ∀ t, ¬g (b t)) (notC : ∀ t, ¬g (c t)) :
    Rest Full2065.Candidate ↔ Rest (Union g) := by
  constructor
  · intro prev i hi ho
    exact prev i hi (fun h => ho (.inl h))
  · intro rem
    have hg : Rest g := by
      intro i hi ho
      by_cases h : Full2065.Candidate i
      · rcases h with level|⟨t,eq⟩
        · rcases (CollatzResidualBase0Rank0P53Level41.accumulated i).mp level with historical|⟨k,eq⟩
          · exact (ho (historicalIn i historical)).elim
          · rw [eq]
            have Ea : 2065+1020031160299843366158336*k=a (2^41*k) := by unfold a; omega
            rw [Ea]
            exact route (2^41*k)
              (rem (b _) (Full2065.available_b _).1 (fun h => h.elim (Full2065.available_b _).2 (notB _)))
              (rem (c _) (Full2065.available_c _).1 (fun h => h.elim (Full2065.available_c _).2 (notC _)))
        · rw [eq]
          exact route t
            (rem (b t) (Full2065.available_b t).1 (fun h => h.elim (Full2065.available_b t).2 (notB t)))
            (rem (c t) (Full2065.available_c t).1 (fun h => h.elim (Full2065.available_c t).2 (notC t)))
      · exact rem i hi (fun z => z.elim h ho)
    intro i hi ho
    exact old.mpr hg i hi (fun hb => ho (sub i hb))

abbrev Gate := Union RankGate.AllRemoved
abbrev V7 := Union PortV7J2Union501.Cut

private theorem gate_ph (i : Nat) (h : RankGate.AllRemoved i) (h0 : ¬Blind2.Removed i) :
    i%2048≠17 ∧ i%2048≠261 ∧ i%2048≠1873 := by
  rcases h with (old|v7)|six|nine
  · exact (h0 old).elim
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] <;> omega

theorem gate_remaining_iff : CollatzResidualBase0Rank0P53Full2065.Remaining0 ↔ Rest Gate := by
  apply rebase Blind2.Removed _ RankGate.remaining_iff
  · intro i h
    exact .inl ((CollatzResidualBase0Rank0P53Level41.accumulated i).mpr (.inl h))
  · exact fun _ h => .inl (.inl h)
  · intro t h
    have hb := (gate_ph _ h (fun old => (Full2065.live_b t).2 (.inl old))).2.1
    unfold b at hb
    omega
  · intro t h
    have hc := (gate_ph _ h (fun old => (Full2065.live_c t).2 (.inl old))).2.2
    unfold c at hc
    omega

private theorem gate_fresh (i : Nat) (h : LiveNow i) (hn : ¬Blind2.Removed i)
    (hg : RankGate.AllRemoved i) : ¬Full2065.Candidate i := by
  have hp := (gate_ph i hg hn).1
  rintro (old|⟨t,rfl⟩)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated i).mp old with b0|⟨t,rfl⟩
    · exact hn b0
    · exact hp (by omega)
  · exact hp (by unfold a; omega)

theorem gate_exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ Full2065.Candidate i ∧ Gate i) ↔
      (PortV7TerminalWideUnion.Candidate i ∨ SixGate.Cut i ∨ RankGate.Cut i) := by
  constructor
  · rintro ⟨hl,hn,h|hg⟩
    · exact (hn h).elim
    · exact (RankGate.exact_delta i).mp ⟨hl,fun h => hn (.inl ((CollatzResidualBase0Rank0P53Level41.accumulated i).mpr (.inl h))),hg⟩
  · intro h
    obtain ⟨hl,hn,hg⟩ := (RankGate.exact_delta i).mpr h
    exact ⟨hl,gate_fresh i hl hn hg,.inr hg⟩

private theorem v7phase (i : Nat) (h : PortV7J2Union501.Candidate i) : i%2048=1021 := by
  obtain ⟨t,_,rfl⟩ := h
  unfold PortV7J2NetDelta.target PortV7HeldOutJ2.target
  omega

theorem v7_remaining_iff : CollatzResidualBase0Rank0P53Full2065.Remaining0 ↔ Rest V7 := by
  apply rebase Level41.Candidate _ PortV7J2Union501.remaining_iff
  · exact fun _ h => .inl h
  · intro i h
    exact .inl ((CollatzResidualBase0Rank0P53Level41.accumulated i).mpr (.inl h))
  · intro t h
    rcases h with h|h
    · exact (Full2065.available_b t).2 (.inl h)
    · have hp := v7phase _ h
      unfold b at hp
      omega
  · intro t h
    rcases h with h|h
    · exact (Full2065.available_c t).2 (.inl h)
    · have hp := v7phase _ h
      unfold c at hp
      omega

theorem v7_exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ Full2065.Candidate i ∧ V7 i) ↔ PortV7J2Union501.Candidate i := by
  constructor
  · rintro ⟨hl,hn,h|(old|v)⟩
    · exact (hn h).elim
    · exact (hn (.inl old)).elim
    · exact v
  · intro h
    obtain ⟨hl,hn,hg⟩ := (PortV7J2Union501.exact_delta i).mpr h
    refine ⟨hl,?_,.inr hg⟩
    rintro (old|⟨t,rfl⟩)
    · exact hn old
    · have hp := v7phase _ h
      unfold a at hp
      omega
end RebaseGate92AndV7Full2065
