import CollatzResidualBase0Rank0A111563R38
namespace CollatzResidualBase0Rank0A111431

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)
open Base0Lift1Direct (a1)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Bridge (Safe Sources)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem origin117_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase117.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase117.a
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : a1 j%54=9 := by
  unfold a1
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem guardedAdmitted {i : Nat} (odd : i%2=1) (eligible : Eligible0 i)
    (no15 : i%32≠15) (direct : ¬Base0Direct27.Direct i) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no17 : i%32≠17) (no54 : i%54≠9) : PriorAdmitted i := by
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq
    exact no54 (eq.symm ▸ origin59_mod54 p)
  · intro n eq
    exact no54 (eq.symm ▸ origin1_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin63_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin117_mod54 n)


private theorem noBank {i s : Nat} (h : Safe i) (row : A11Favorable.Bank i s) : False := by
  unfold Safe at h
  cases row <;> unfold A11Favorable.a at h <;> omega

def Outside (extra : Nat → Prop) : Prop :=
  ∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → i%256≠205 →
    i%512≠343 → ¬A1563R38.Hit i → ¬extra i → Transfer i

/-- Only the safe sources must stay outside the new exclusion. -/
theorem sourcesFor {extra : Nat → Prop} (rem : Outside extra)
    (disjoint : ∀ i, Safe i → ¬extra i) : Sources := by
  intro i hi
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  have nb : ¬Removed i := by
    rintro ⟨_,_,_,_,_,row,_,_,_⟩
    exact noBank hi row
  have keep := disjoint i hi
  have outside38 : ¬A1563R38.Hit i := by
    intro h
    have residue := A1563R38.support h
    unfold Safe at hi
    omega
  unfold Safe at hi
  have el : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨m,hm⟩; omega
    · rintro ⟨m,hm⟩; omega
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,e,eq,book,_⟩)
      · omega
      · have multiple : 81*b+25=32*(4^k*e) := by simpa [Nat.mul_assoc] using book
        omega
  exact rem i (guardedAdmitted (by omega) el (by omega) direct (by omega)
    (by omega) (by omega) (by omega)) nb (by omega) (by omega) (by omega) outside38 keep

/-- Generic restore: the new cells are payable using only disjoint safe sources. -/
theorem restoreFor {extra : Nat → Prop}
    (disjoint : ∀ i, Safe i → ¬extra i)
    (pay : Sources → ∀ i, extra i → Transfer i) (rem : Outside extra) :
    CollatzResidualBase0Rank0A111563R38.Remaining0 := by
  intro i admitted noFavor no443 no205 no343 noR38
  by_cases hit : extra i
  · exact pay (sourcesFor rem disjoint) i hit
  · exact rem i admitted noFavor no443 no205 no343 noR38 hit

def a (q : Nat) : Nat := 4611686018427284887+6917529027641081856*q
def Hit (i : Nat) : Prop := ∃ q, i=a q
def Remaining0 : Prop := Outside Hit

theorem support {i : Nat} (h : Hit i) : i%2048=1431 := by
  obtain ⟨q,rfl⟩ := h
  unfold a
  omega

theorem safe_disjoint (i : Nat) (s : Safe i) : ¬Hit i := by
  intro h
  have r := support h
  unfold Safe at s
  omega

theorem books (q : Nat) :
    Path (X (a q)) 61 (3^28*(2+3*q)-1) 27 50840267924053411
      "OOOEOEOEEOOEOEEOEOOOEEOOEOEEOEOOEOOOOEEEOEEOEEEEEOEEEOOEEEEEE" ∧
    Path (Y (a q)) 61 (3^35*(2+3*q)-1) 32 5151756778050662085247
      "OEOEOEOEEEEEEEOEOOOEEOOEEEOEOEEEEEEOEEEEEEOOOOOOOOOOOOOOOOOOO" := by
  constructor
  · have b : Path 13835058055281854663 61 45753584909921 27 50840267924053411
      "OOOEOEOEEOOEOEEOEOOOEEOOEOEEOEOOEOOOOEEEOEEOEEEEEOEEEOOEEEEEE" := by unfold Path; decide +kernel
    rw [show X (a q)=13835058055281854663+20752587082923245568*q by unfold X a; omega,
        show 3^28*(2+3*q)-1=45753584909921+68630377364883*q by
          simp only [Nat.reducePow]; omega]
    exact liftAffine (z:=9) b (by decide) (by decide) q
  · have b : Path 124515522497536691969 61 100063090197999413 32 5151756778050662085247
      "OEOEOEOEEEEEEEOEOOOEEOOEEEOEOEEEEEEOEEEEEEOOOOOOOOOOOOOOOOOOO" := by unfold Path; decide +kernel
    rw [show Y (a q)=124515522497536691969+186773283746309210112*q by unfold Y a; omega,
        show 3^35*(2+3*q)-1=100063090197999413+150094635296999121*q by
          simp only [Nat.reducePow]; omega]
    exact liftAffine (z:=81) b (by decide) (by decide) q

theorem transferFamily (src : Sources) (q : Nat) : Transfer (a q) := by
  obtain ⟨bx,by0⟩ := books q
  intro hx
  have x := converges_shift (X (a q)) 61
  have y := converges_shift (Y (a q)) 61
  rw [bx.1] at x
  rw [by0.1] at y
  exact y.mp (A1563R38.iterate src 28 (2+3*q) 7 (by decide) (by omega) (x.mpr hx))

theorem paid (src : Sources) (i : Nat) (h : Hit i) : Transfer i := by
  obtain ⟨q,rfl⟩ := h
  exact transferFamily src q

theorem restore : Remaining0 → CollatzResidualBase0Rank0A111563R38.Remaining0 :=
  restoreFor safe_disjoint paid

theorem remaining_iff : CollatzResidualBase0Rank0A111563R38.Remaining0 ↔ Remaining0 :=
  ⟨fun old i adm nf n443 n205 n343 n38 _ => old i adm nf n443 n205 n343 n38, restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A111563R38.convergence_iff_remaining.trans remaining_iff

private theorem prefixBad {i s : Nat} {b : Bool} (hr : i%2048=1431)
    (p : Base0Direct27.Prefix i s b) : False := by
  cases p <;> omega

private theorem bankAnchor {i s : Nat} (b : A11Favorable.Bank i s)
    (hi : i=a 0) : s+1=4924686192529527369 := by
  change i=4611686018427284887 at hi
  cases b <;> unfold A11Favorable.a at hi <;> omega

theorem freshWitness :
    PriorAdmitted (a 0) ∧ ¬Removed (a 0) ∧ (a 0)%2048≠443 ∧ (a 0)%256≠205 ∧
    (a 0)%512≠343 ∧ ¬A1563R38.Hit (a 0) ∧ Hit (a 0) := by
  refine ⟨?_,?_,by decide,by decide,by decide,?_,⟨0,rfl⟩⟩
  · have el : Eligible0 (a 0) := by
      have ter : (a 0+1)%3≠0 := by decide
      have dy : (a 0+1)%8192≠0 := by decide
      have ph : (a 0)%4=3 := by decide
      refine ⟨fun h => ter (Nat.dvd_iff_mod_eq_zero.mp h),
        fun h => dy (Nat.dvd_iff_mod_eq_zero.mp h),?_⟩
      rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
    refine guardedAdmitted (by decide) el (by decide) ?_ (by decide) (by decide) (by decide) (by decide)
    rintro ⟨_,_,_,_,p,_,_,_⟩
    exact prefixBad (by decide : (a 0)%2048=1431) p
  · rintro ⟨_,_,s,h,u,bank,entry,odd,phase⟩
    rw [bankAnchor bank rfl] at entry
    have pe : 2^h*u=2^0*4924686192529527369 := entry.symm.trans (by decide)
    have he := Base0K1L15.uniqueOddPow h 0 u 4924686192529527369 odd (by decide) pe
    subst h
    have ue : u=4924686192529527369 := Nat.mul_left_cancel (Nat.pow_pos (by decide)) pe
    subst u
    exact (by decide : (3^0*4924686192529527369:Nat)%4≠3) phase
  · exact fun h => (by decide : (a 0)%2048≠1563) (A1563R38.support h)

theorem pending2845 :
    PriorAdmitted 2845 ∧ ¬Removed 2845 ∧ 2845%2048≠443 ∧ 2845%256≠205 ∧
    2845%512≠343 ∧ ¬A1563R38.Hit 2845 ∧ ¬Hit 2845 := by
  obtain ⟨a,b,c,d,e,f⟩ := CollatzResidualBase0Rank0A111563R38.pending2845
  exact ⟨a,b,c,d,e,f,fun h => (by decide : (2845:Nat)%2048≠1431) (support h)⟩

end CollatzResidualBase0Rank0A111431
