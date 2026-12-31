import K2Cone108
namespace K2Admit1137
open Net15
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

private theorem before {j : Nat} (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r)
    (retain : ¬R107Adaptive.Added135 j)
    (ng : ¬Fusion701Pruned.NeighborGuard j) (direct : ¬Base0Direct27.Direct j)
    (fav : ¬CollatzResidualBase0Rank0A11Favorable.Removed j) : WasPending j := by
  have hu : P53Three.U j := uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ⟨live, retain,
    (n 2048 51 (by decide)), (n 2048 1569 (by decide)), ?_⟩
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp



open K2Cone108 (mods modCheck)
open K2Period (Q)

theorem phase (j : Nat) (h : 2^28 ∣ 9*j+7) : j%2048=1137 := by
  have hh : 2048 ∣ 9*j+7 := dvd_trans (by decide : 2048 ∣ (2:Nat)^28) h
  omega

theorem row28 : (9*R107Adaptive.row.a+7)%2^28=2^27 ∧
    2^28 ∣ R107Adaptive.row.d := by decide +kernel

theorem retain (j : Nat) (h : 2^28 ∣ 9*j+7) : ¬R107Adaptive.Added135 j := by
  rintro ⟨z,eq⟩
  rw [eq,(R107Adaptive.rowSpec z).1, Nat.mul_add,
    Nat.add_right_comm (9*R107Adaptive.row.a)] at h
  have div : 2^28 ∣ 9*(R107Adaptive.row.d*z) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left row28.2 _) _
  have bad := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div, row28.1] at bad
  exact (by decide : ((2:Nat)^27+0)%2^28 ≠ 0) bad

theorem noDirect (j : Nat) (ph : j%2048=1137) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,_,_,_⟩
  cases pre <;> omega

theorem table : mods.all (modCheck 1137)=true ∧ masks.all (modCheck 1137)=true :=
  by decide +kernel

private theorem avoid {j m r : Nat} {xs : List (Nat × Nat)}
    (ph : j%2048=1137) (ok : xs.all (modCheck 1137)=true)
    (mem : (m,r) ∈ xs) : j%m≠r := by
  have ne : 1137%Nat.gcd 2048 m ≠ r%Nat.gcd 2048 m :=
    of_decide_eq_true (List.all_eq_true.mp ok (m,r) mem)
  intro eq
  apply ne
  rw [←ph,←eq, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left 2048 m),
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 2048 m)]

theorem live (i : Nat) (h : 2^28 ∣ 9*i+7) (h3 : i%3≠2) (h54 : i%54≠9) : LiveNow i := by
  have ph := phase i h
  have hn : ∀ m r, (m,r)∈masks → i%m≠r := fun _ _ mem => avoid ph table.2 mem
  have avo : ∀ m r, (m,r)∈mods → i%m≠r := fun _ _ mem => avoid ph table.1 mem
  have hr' := retain i h
  have nd := noDirect i ph
  have odd := avo 2 0 (by decide)
  have ha : FlexSafe i := by
    refine ⟨by omega,odd,h3,?_,?_,?_,?_,?_,h54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals exact avoid ph table.1 (by decide)
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · have h := avo 128 93 (by decide)
      rw [Nat.mul_assoc] at hc
      omega) nd (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank
    · have H := avo 2048 443 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 797 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 855 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 973 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1087 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1251 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1387 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1431 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1563 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1917 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1959 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 2015 (by decide)
      simp only [A11Favorable.a] at *
      omega
    )
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (p|p|p)
    · exact avo 2048 73 (by decide) p
    · exact avo 2048 1107 (by decide) (Phase1107GuardedCandidate.cut_phase _ p)
    · exact not85 (avo 2048 85 (by decide)) p
  · intro p
    exact avo 2048 1107 (by decide) (Phase1107AfterTriple.on1107 p)
  · rintro ⟨v,_,_,he⟩
    have H := avo 2048 1107 (by decide)
    unfold NineCRT.origin NineCRT.idx at he
    omega

def disjointRow (p : Nat × Nat) :=
  decide (1137%Nat.gcd 2048 p.2 ≠ p.1%Nat.gcd 2048 p.2)

theorem separation : PortNightSeparation.oldRows.all disjointRow=true ∧
    K2Fine.extraRows.all disjointRow=true ∧
    K2Fine.excluded.all (fun a => decide (1137≠a))=true := by decide +kernel

theorem skips (j : Nat) (ph : j%2048=1137) (p : Nat × Nat)
    (ok : disjointRow p=true) : K2Fine.skips (j%Q) p=true := by
  have ne : 1137%Nat.gcd 2048 p.2 ≠ p.1%Nat.gcd 2048 p.2 := of_decide_eq_true ok
  have dv : Nat.gcd 2048 p.2 ∣ Nat.gcd Q p.2 :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (by decide : 2048 ∣ Q)) (Nat.gcd_dvd_right _ _)
  unfold K2Fine.skips
  apply decide_eq_true
  intro eq
  have low := congrArg (fun a : Nat => a % Nat.gcd 2048 p.2) eq
  change ((j%Q)%Nat.gcd Q p.2)%Nat.gcd 2048 p.2 = (p.1%Nat.gcd Q p.2)%Nat.gcd 2048 p.2 at low
  rw [Nat.mod_mod_of_dvd _ dv, Nat.mod_mod_of_dvd _ dv,
      Nat.mod_mod_of_dvd _ (dvd_trans (Nat.gcd_dvd_left 2048 p.2) (by decide : 2048 ∣ Q))] at low
  apply ne
  rw [←ph,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left 2048 p.2)]
  exact low

theorem fresh (j : Nat) (ph : j%2048=1137) : ¬K17FirstTwo.Candidate j := by
  apply K2Fine.fresh
  unfold K2Fine.Fine K2Fine.test
  simp only [Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩,?_⟩
  · intro p mem
    exact skips j ph p (List.all_eq_true.mp separation.1 p mem)
  · intro p mem
    exact skips j ph p (List.all_eq_true.mp separation.2.1 p mem)
  · apply List.all_eq_true.mpr
    intro a mem
    rw [Nat.mod_mod_of_dvd j (by decide : 2048 ∣ Q),ph]
    exact List.all_eq_true.mp separation.2.2 a mem

theorem admission (j : Nat) (h : 2^28 ∣ 9*j+7) (h3 : j%3≠2) (h54 : j%54≠9) :
    LiveNow j ∧ ¬K17FirstTwo.Candidate j :=
  ⟨live j h h3 h54, fresh j (phase j h)⟩
end K2Admit1137
