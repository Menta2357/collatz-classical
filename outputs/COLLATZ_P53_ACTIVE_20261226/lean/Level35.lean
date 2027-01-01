import Full2065

namespace Level35
open RankedUnion
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def W (s : Nat) := 128+984770902183611232881*s

def a (t : Nat) := 2065+15937986879685052596224*t


theorem live_a (t : Nat) : LiveNow (a t) ∧ ¬Base (a t) := by
  unfold a
  apply guardedSource 2065 15937986879685052596224 17 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2065+15937986879685052596224*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2065+15937986879685052596224*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def b (t : Nat) := 97+747093134985236840448*t


theorem live_b (t : Nat) : LiveNow (b t) ∧ ¬Base (b t) := by
  unfold b
  apply guardedSource 97 747093134985236840448 97 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 97+747093134985236840448*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 97+747093134985236840448*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_b (t : Nat) : NewDown (a t) (b t) :=
  AutoRank.sound weights522 ⟨2065,15937986879685052596224,97,747093134985236840448⟩ (by decide +kernel) t

theorem available_b (t : Nat) : LiveNow (b t) ∧ ¬Level41.Candidate (b t) := by
  have hl := live_b t
  refine ⟨hl.1, ?_⟩
  intro old
  rcases (CollatzResidualBase0Rank0P53Level41.accumulated (b t)).mp old with removed | level
  · exact hl.2 (Or.inl removed)
  · obtain ⟨k,eq⟩ := level
    unfold b at eq
    omega

def c (t : Nat) := 97+757285924434069159936*t


theorem live_c (t : Nat) : LiveNow (c t) ∧ ¬Base (c t) := by
  unfold c
  apply guardedSource 97 757285924434069159936 97 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 97+757285924434069159936*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 97+757285924434069159936*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_c (t : Nat) : NewDown (a t) (c t) :=
  AutoRank.sound weights522 ⟨2065,15937986879685052596224,97,757285924434069159936⟩ (by decide +kernel) t

theorem available_c (t : Nat) : LiveNow (c t) ∧ ¬Level41.Candidate (c t) := by
  have hl := live_c t
  refine ⟨hl.1, ?_⟩
  intro old
  rcases (CollatzResidualBase0Rank0P53Level41.accumulated (c t)).mp old with removed | level
  · exact hl.2 (Or.inl removed)
  · obtain ⟨k,eq⟩ := level
    unfold c at eq
    omega

def d (t : Nat) := 235+1819538433915500888064*t


theorem live_d (t : Nat) : LiveNow (d t) ∧ ¬Base (d t) := by
  unfold d
  apply guardedSource 235 1819538433915500888064 235 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 235+1819538433915500888064*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 235+1819538433915500888064*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_d (t : Nat) : NewDown (a t) (d t) :=
  AutoRank.sound weights522 ⟨2065,15937986879685052596224,235,1819538433915500888064⟩ (by decide +kernel) t

theorem available_d (t : Nat) : LiveNow (d t) ∧ ¬Level41.Candidate (d t) := by
  have hl := live_d t
  refine ⟨hl.1, ?_⟩
  intro old
  rcases (CollatzResidualBase0Rank0P53Level41.accumulated (d t)).mp old with removed | level
  · exact hl.2 (Or.inl removed)
  · obtain ⟨k,eq⟩ := level
    unfold d at eq
    omega

def e (t : Nat) := 129+1009714565912092213248*t


theorem live_e (t : Nat) : LiveNow (e t) ∧ ¬Base (e t) := by
  unfold e
  apply guardedSource 129 1009714565912092213248 129 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 129+1009714565912092213248*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 129+1009714565912092213248*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_e (t : Nat) : NewDown (a t) (e t) :=
  AutoRank.sound weights522 ⟨2065,15937986879685052596224,129,1009714565912092213248⟩ (by decide +kernel) t

theorem available_e (t : Nat) : LiveNow (e t) ∧ ¬Level41.Candidate (e t) := by
  have hl := live_e t
  refine ⟨hl.1, ?_⟩
  intro old
  rcases (CollatzResidualBase0Rank0P53Level41.accumulated (e t)).mp old with removed | level
  · exact hl.2 (Or.inl removed)
  · obtain ⟨k,eq⟩ := level
    unfold e at eq
    omega

def f (t : Nat) := 249+1943032497545508028416*t


theorem live_f (t : Nat) : LiveNow (f t) ∧ ¬Base (f t) := by
  unfold f
  apply guardedSource 249 1943032497545508028416 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 249+1943032497545508028416*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 249+1943032497545508028416*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_f (t : Nat) : NewDown (a t) (f t) :=
  AutoRank.sound weights522 ⟨2065,15937986879685052596224,249,1943032497545508028416⟩ (by decide +kernel) t

theorem available_f (t : Nat) : LiveNow (f t) ∧ ¬Level41.Candidate (f t) := by
  have hl := live_f t
  refine ⟨hl.1, ?_⟩
  intro old
  rcases (CollatzResidualBase0Rank0P53Level41.accumulated (f t)).mp old with removed | level
  · exact hl.2 (Or.inl removed)
  · obtain ⟨k,eq⟩ := level
    unfold f at eq
    omega


private theorem pow3_odd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem factor : ∀ n : Nat, 0<n →
    ∃ h u : Nat, 0<u ∧ u%2=1 ∧ n=2^h*u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases odd : n%2=1
    · exact ⟨0,n,hn,odd,by simp⟩
    · have hp : 0<n/2 := by omega
      have hlt : n/2<n := by omega
      obtain ⟨h,u,hu,hu2,eq⟩ := ih (n/2) hlt hp
      refine ⟨h+1,u,hu,hu2,?_⟩
      have htwo : n=2*(n/2) := by omega
      rw [htwo,eq,Nat.pow_succ]
      ac_rfl

theorem splitW (s : Nat) :
    (Converges (W s-1) ↔ Converges (3*W s-1)) ∨
    (Converges (3*W s-1) ↔ Converges (9*W s-1)) := by
  obtain ⟨h,u,hu,hu2,hw⟩ := factor (W s) (by unfold W; omega)
  let M := 3^h*u
  have hm2 : M%2=1 := by
    dsimp [M]
    rw [Nat.mul_mod, pow3_odd h, hu2]
  have hcase : M%4=1 ∨ M%4=3 := by omega
  rcases hcase with h1 | h3
  · right
    have hm : (3^h*(3^1*u))%4=3 := by
      have eq : 3^h*(3^1*u)=3*M := by
        dsimp [M]
        change 3^h*(3*u)=3*(3^h*u)
        ac_rfl
      rw [eq,Nat.mul_mod,h1]
    have pair := AdaptivePair2065.adjacent h u 1 hu hm
    have left : 3^1*(2^h*u)-1=3*W s-1 := by rw [show (3:Nat)^1=3 by decide,hw]
    have right : 3^(1+1)*(2^h*u)-1=9*W s-1 := by rw [show (3:Nat)^(1+1)=9 by decide,hw]
    rw [left,right] at pair
    exact pair
  · left
    have hm : (3^h*(3^0*u))%4=3 := by
      rw [show (3:Nat)^0=1 by decide, Nat.one_mul]
      exact h3
    have pair := AdaptivePair2065.adjacent h u 0 hu hm
    have left : 3^0*(2^h*u)-1=W s-1 := by
      rw [show (3:Nat)^0=1 by decide, Nat.one_mul]
      rw [hw]
    have right : 3^(0+1)*(2^h*u)-1=3*W s-1 := by rw [show (3:Nat)^(0+1)=3 by decide,hw]
    rw [left,right] at pair
    exact pair

def pW : Prog := ⟨127,984770902183611232881⟩
def p3 : Prog := ⟨383,2954312706550833698643⟩
def p9 : Prog := ⟨1151,8862938119652501095929⟩

private theorem pW_eq (s : Nat) : pW.at s=W s-1 := by
  dsimp [pW,Prog.at,W]
  omega
private theorem p3_eq (s : Nat) : p3.at s=3*W s-1 := by
  dsimp [p3,Prog.at,W]
  omega
private theorem p9_eq (s : Nat) : p9.at s=9*W s-1 := by
  dsimp [p9,Prog.at,W]
  omega


private theorem meet_ab (t : Nat) : Converges (X (a t)) → Converges (X (b t)) := by
  have h := shift_meet (xp ⟨2065,15937986879685052596224⟩) 69 (xp ⟨97,747093134985236840448⟩) 63 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h


private theorem meet_bc (t : Nat) : Converges (Y (b t)) → Converges (X (c t)) := by
  have h := shift_meet (yp ⟨97,747093134985236840448⟩) 63 (xp ⟨97,757285924434069159936⟩) 44 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h


private theorem meet_cd (t : Nat) : Converges (Y (c t)) → Converges (X (d t)) := by
  have h := shift_meet (yp ⟨97,757285924434069159936⟩) 44 (xp ⟨235,1819538433915500888064⟩) 31 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h


private theorem meet_be (t : Nat) : Converges (Y (b t)) → Converges (X (e t)) := by
  have h := shift_meet (yp ⟨97,747093134985236840448⟩) 63 (xp ⟨129,1009714565912092213248⟩) 46 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h


private theorem meet_ef (t : Nat) : Converges (Y (e t)) → Converges (X (f t)) := by
  have h := shift_meet (yp ⟨129,1009714565912092213248⟩) 46 (xp ⟨249,1943032497545508028416⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h


private theorem meet_d9 (t : Nat) : Converges (Y (d t)) → Converges (9*W t-1) := by
  have h := shift_meet (yp ⟨235,1819538433915500888064⟩) 31 p9 0 (by decide +kernel) t
  rw [yp_at,p9_eq] at h
  exact h


private theorem meet_fW (t : Nat) : Converges (Y (f t)) → Converges (W t-1) := by
  have h := shift_meet (yp ⟨249,1943032497545508028416⟩) 20 pW 0 (by decide +kernel) t
  rw [yp_at,pW_eq] at h
  exact h


private theorem meet_3a (t : Nat) : Converges (3*W t-1) → Converges (Y (a t)) := by
  have h := shift_meet p3 0 (yp ⟨2065,15937986879685052596224⟩) 69 (by decide +kernel) t
  rw [p3_eq,yp_at] at h
  exact h


theorem rule (s : Nat) (ih : Lower Level41.Candidate (a s)) : Transfer (a s) := by
  have pb := ih (b s) (available_b s).1 (available_b s).2 (price_b s)
  rcases splitW s with lo | hi
  · have pe := ih (e s) (available_e s).1 (available_e s).2 (price_e s)
    have pf := ih (f s) (available_f s).1 (available_f s).2 (price_f s)
    exact fun hx => meet_3a s (lo.mp (meet_fW s (pf (meet_ef s (pe (meet_be s (pb (meet_ab s hx))))))))
  · have pc := ih (c s) (available_c s).1 (available_c s).2 (price_c s)
    have pd := ih (d s) (available_d s).1 (available_d s).2 (price_d s)
    exact fun hx => meet_3a s (hi.mpr (meet_d9 s (pd (meet_cd s (pc (meet_bc s (pb (meet_ab s hx))))))))

def Cut (i : Nat) := ∃ s, i=a s
def Candidate (i : Nat) := Level41.Candidate i ∨ Cut i

theorem solved : Solves Level41.Candidate Cut := by
  rintro i ⟨s,rfl⟩ _ _ ih
  exact rule s ih

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Level41.Remaining0 ↔ Rest Candidate :=
  RankedUnion.cut solved

private theorem old_iff (s : Nat) : Level41.Level41 (a s) ↔ s%64=0 := by
  unfold Level41.Level41 a
  constructor
  · rintro ⟨k,eq⟩
    omega
  · intro h
    exact ⟨s/64, by omega⟩

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Level41.Candidate i ∧ Candidate i) ↔
      (∃ s, i=a s ∧ s%64≠0) := by
  constructor
  · rintro ⟨_,outside,old | ⟨s,eq⟩⟩
    · exact (outside old).elim
    · refine ⟨s,eq,?_⟩
      intro hz
      apply outside
      exact (CollatzResidualBase0Rank0P53Level41.accumulated i).mpr
        (Or.inr (by rw [eq]; exact (old_iff s).mpr hz))
  · rintro ⟨s,rfl,hz⟩
    have hl := live_a s
    refine ⟨hl.1,?_,Or.inr ⟨s,rfl⟩⟩
    intro old
    rcases (CollatzResidualBase0Rank0P53Level41.accumulated (a s)).mp old with removed | level
    · exact hl.2 (Or.inl removed)
    · exact hz ((old_iff s).mp level)

theorem hybrid (t : Nat) (ih : Lower Level41.Candidate (Full2065.a t))
    (hc : t%2^35≠0 → Transfer (Full2065.c t)) : Transfer (Full2065.a t) := by
  by_cases h : t%2^35=0
  · have eq : Full2065.a t = a (t/2^35) := by unfold Full2065.a a; omega
    rw [eq] at ih ⊢
    exact rule (t/2^35) ih
  · exact Full2065.selector t ih (hc h)

#print axioms splitW
#print axioms rule
#print axioms remaining_iff
#print axioms exact_delta
#print axioms hybrid
end Level35
