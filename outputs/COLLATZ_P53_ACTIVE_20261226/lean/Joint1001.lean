import No1855

namespace Joint1001
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def a (t : Nat) := 41829+9393093476352*t

theorem live_a (t : Nat) : LiveNow (a t) ∧ ¬Base (a t) := by
  unfold a
  apply guardedSource 41829 9393093476352 869 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 41829+9393093476352*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 41829+9393093476352*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def b (t : Nat) := 33501+7522959753216*t

theorem live_b (t : Nat) : LiveNow (b t) ∧ ¬Base (b t) := by
  unfold b
  apply guardedSource 33501 7522959753216 733 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,ph⟩)
    · omega
    · have hj : j = 8375+1880739938304*t := by omega
      subst j
      rw [Nat.mul_assoc] at hc
      have hu : 16*(1325+297538935552*t)=4^k*c := by omega
      have umod : (1325+297538935552*t)%8=5 := by omega
      cases k with
      | zero =>
          simp at hu ph
          omega
      | succ k =>
          cases k with
          | zero =>
              simp at hu ph
              omega
          | succ k =>
              cases k with
              | zero =>
                  simp at hu ph
                  omega
              | succ k =>
                  have h64 : 64 ∣ 4^(k+3)*c := by
                    refine ⟨4^k*c, ?_⟩
                    rw [Nat.pow_add, show (4:Nat)^3=64 by decide]
                    ac_rfl
                  have hk : k+1+1+1=k+3 := by omega
                  rw [hk] at hu
                  rw [←hu] at h64
                  omega
  · generalize eq : 33501+7522959753216*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 33501+7522959753216*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def c (t : Nat) := 66075+14843406974976*t

theorem live_c (t : Nat) : LiveNow (c t) ∧ ¬Base (c t) := by
  unfold c
  apply guardedSource 66075 14843406974976 539 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 66075+14843406974976*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 66075+14843406974976*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def d (t : Nat) := 47061+10567230160896*t

theorem live_d (t : Nat) : LiveNow (d t) ∧ ¬Base (d t) := by
  unfold d
  apply guardedSource 47061 10567230160896 2005 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 47061+10567230160896*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 47061+10567230160896*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def e (t : Nat) := 89343+20061226008576*t

theorem live_e (t : Nat) : LiveNow (e t) ∧ ¬Base (e t) := by
  unfold e
  apply guardedSource 89343 20061226008576 1279 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 89343+20061226008576*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 89343+20061226008576*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def CutU (i : Nat) := ∃ t, i=No1855.u t
def CutV (i : Nat) := ∃ t, i=No1855.v t
def Cut (i : Nat) := CutU i ∨ CutV i
def Candidate (i : Nat) := No1855.Candidate i ∨ Cut i

theorem disjoint_uv (s t : Nat) : No1855.u s ≠ No1855.v t := by
  unfold No1855.u No1855.v
  omega

theorem available_a (t : Nat) : LiveNow (a t) ∧ ¬Candidate (a t) := by
  have hl := live_a t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (a t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold a at er
                omega
            · unfold Full2065.a a at es
              omega
          · unfold Full2065.c a at es
            omega
        · unfold No1873.k a at es
          omega
      · unfold No1793.p a at es
        omega
    · unfold No1793.q a at es
      omega
  · unfold No1855.u a at es
    omega
  · unfold No1855.v a at es
    omega

theorem available_b (t : Nat) : LiveNow (b t) ∧ ¬Candidate (b t) := by
  have hl := live_b t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (b t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold b at er
                omega
            · unfold Full2065.a b at es
              omega
          · unfold Full2065.c b at es
            omega
        · unfold No1873.k b at es
          omega
      · unfold No1793.p b at es
        omega
    · unfold No1793.q b at es
      omega
  · unfold No1855.u b at es
    omega
  · unfold No1855.v b at es
    omega

theorem available_c (t : Nat) : LiveNow (c t) ∧ ¬Candidate (c t) := by
  have hl := live_c t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (c t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold c at er
                omega
            · unfold Full2065.a c at es
              omega
          · unfold Full2065.c c at es
            omega
        · unfold No1873.k c at es
          omega
      · unfold No1793.p c at es
        omega
    · unfold No1793.q c at es
      omega
  · unfold No1855.u c at es
    omega
  · unfold No1855.v c at es
    omega

theorem available_d (t : Nat) : LiveNow (d t) ∧ ¬Candidate (d t) := by
  have hl := live_d t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (d t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold d at er
                omega
            · unfold Full2065.a d at es
              omega
          · unfold Full2065.c d at es
            omega
        · unfold No1873.k d at es
          omega
      · unfold No1793.p d at es
        omega
    · unfold No1793.q d at es
      omega
  · unfold No1855.u d at es
    omega
  · unfold No1855.v d at es
    omega

theorem available_e (t : Nat) : LiveNow (e t) ∧ ¬Candidate (e t) := by
  have hl := live_e t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (e t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold e at er
                omega
            · unfold Full2065.a e at es
              omega
          · unfold Full2065.c e at es
            omega
        · unfold No1873.k e at es
          omega
      · unfold No1793.p e at es
        omega
    · unfold No1793.q e at es
      omega
  · unfold No1855.u e at es
    omega
  · unfold No1855.v e at es
    omega

private theorem meet_ua (t : Nat) : Converges (X (No1855.u t)) → Converges (X (a t)) := by
  have h := shift_meet (xp ⟨23529,5283615080448⟩) 28 (xp ⟨41829,9393093476352⟩) 32 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_au (t : Nat) : Converges (Y (a t)) → Converges (Y (No1855.u t)) := by
  have h := shift_meet (yp ⟨41829,9393093476352⟩) 32 (yp ⟨23529,5283615080448⟩) 28 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem meet_vb (t : Nat) : Converges (X (No1855.v t)) → Converges (X (b t)) := by
  have h := shift_meet (xp ⟨176277,39582418599936⟩) 42 (xp ⟨33501,7522959753216⟩) 19 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_bc (t : Nat) : Converges (Y (b t)) → Converges (X (c t)) := by
  have h := shift_meet (yp ⟨33501,7522959753216⟩) 19 (xp ⟨66075,14843406974976⟩) 39 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_cd (t : Nat) : Converges (Y (c t)) → Converges (X (d t)) := by
  have h := shift_meet (yp ⟨66075,14843406974976⟩) 39 (xp ⟨47061,10567230160896⟩) 29 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_de (t : Nat) : Converges (Y (d t)) → Converges (X (e t)) := by
  have h := shift_meet (yp ⟨47061,10567230160896⟩) 29 (xp ⟨89343,20061226008576⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_ev (t : Nat) : Converges (Y (e t)) → Converges (Y (No1855.v t)) := by
  have h := shift_meet (yp ⟨89343,20061226008576⟩) 22 (yp ⟨176277,39582418599936⟩) 42 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

theorem route_u (t : Nat) (pa : Transfer (a t)) : Transfer (No1855.u t) :=
  fun hx => meet_au t (pa (meet_ua t hx))

theorem route_v (t : Nat) (pb : Transfer (b t)) (pc : Transfer (c t))
    (pd : Transfer (d t)) (pe : Transfer (e t)) : Transfer (No1855.v t) :=
  fun hx => meet_ev t (pe (meet_de t (pd (meet_cd t (pc (meet_bc t (pb (meet_vb t hx))))))))

theorem pay_u (rem : Rest Candidate) (t : Nat) : Transfer (No1855.u t) :=
  route_u t (rem (a t) (available_a t).1 (available_a t).2)

theorem pay_v (rem : Rest Candidate) (t : Nat) : Transfer (No1855.v t) :=
  route_v t (rem (b t) (available_b t).1 (available_b t).2)
    (rem (c t) (available_c t).1 (available_c t).2)
    (rem (d t) (available_d t).1 (available_d t).2)
    (rem (e t) (available_e t).1 (available_e t).2)

theorem remaining_iff : Rest No1855.Candidate ↔ Rest Candidate := by
  constructor
  · intro rem i live outside
    exact rem i live (fun old => outside (Or.inl old))
  · intro rem i live outside
    by_cases h : Cut i
    · rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩
      · exact pay_u rem t
      · exact pay_v rem t
    · exact rem i live (fun cut => cut.elim outside h)

theorem restore (rem : Rest Candidate) : Rest No1855.Candidate :=
  remaining_iff.mpr rem

theorem parent_remaining_iff :
    CollatzResidualBase0Rank0P53No1873.Remaining0 ↔ Rest Candidate :=
  No1855.parent_remaining_iff.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬No1855.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old | cut⟩
    · exact (outside old).elim
    · exact cut
  · intro cut
    rcases cut with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact ⟨(No1855.available_u t).1,(No1855.available_u t).2,Or.inr (Or.inl ⟨t,rfl⟩)⟩
    · exact ⟨(No1855.available_v t).1,(No1855.available_v t).2,Or.inr (Or.inr ⟨t,rfl⟩)⟩

#print axioms pay_u
#print axioms pay_v
#print axioms remaining_iff
#print axioms exact_delta
end Joint1001
