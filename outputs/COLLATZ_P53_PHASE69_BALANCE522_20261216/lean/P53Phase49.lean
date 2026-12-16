import P53Routes49
namespace P53Local49
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def matching (i : Nat) := supports.filter fun s => decide (i%s.m = s.r)

theorem matchingMod (i : Nat) : matching (i%165888) = matching i := by
  suffices lift : ∀ l : List AutoRank.Sector, l.all (fun s => decide (s.m ∣ 165888)) = true →
      l.filter (fun s => decide (i%165888%s.m=s.r)) =
        l.filter (fun s => decide (i%s.m=s.r)) from lift supports (by decide +kernel)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons s l ih =>
    intro h
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.filter_cons,Nat.mod_mod_of_dvd i h.1,ih h.2]

theorem grid : (List.range 81).all (fun t =>
    decide ((matching (49+2048*t)).length = if (49+2048*t)%3=2 then 0 else 1)) = true :=
  by decide +kernel

theorem gridCount : ((List.range 81).filter fun t =>
    decide ((49+2048*t)%3≠2)).length = 54 := by decide +kernel

/-- All indices, including the ones excluded by the ternary guard.
    There is exactly one support in the permitted case. -/
theorem multiplicity (i : Nat) (p : Target i) :
    (matching i).length = if i%3=2 then 0 else 1 := by
  have res : i%165888%2048=49 := by
    rw [Nat.mod_mod_of_dvd i (by decide : 2048 ∣ 165888)]
    exact p
  have rep : i%165888 = 49+2048*(i%165888/2048) := by omega
  have small : i%165888/2048 < 81 := by omega
  have h := List.all_eq_true.mp grid (i%165888/2048) (List.mem_range.mpr small)
  simp only [decide_eq_true_eq] at h
  rw [← rep,Nat.mod_mod_of_dvd i (by decide : 3 ∣ 165888),matchingMod] at h
  exact h

theorem dispatch (i : Nat) (ih : IH i) (s : AutoRank.Sector)
    (m : s ∈ supports) (active : i%s.m = s.r) : Transfer i := by
  simp only [supports,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change i%6144=2097 at active
    have form : i=2097+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route2097 _)
  · change i%165888=98353 at active
    have form : i=98353+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route98353 _)
  · change i%18432=49 at active
    have form : i=49+18432*(i/18432) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route49 _)
  · change i%18432=12337 at active
    have form : i=12337+18432*(i/18432) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route12337 _)
  · change i%165888=6193 at active
    have form : i=6193+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route6193 _)
  · change i%165888=24625 at active
    have form : i=24625+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route24625 _)
  · change i%165888=43057 at active
    have form : i=43057+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route43057 _)
  · change i%165888=61489 at active
    have form : i=61489+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route61489 _)
  · change i%165888=79921 at active
    have form : i=79921+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route79921 _)
  · change i%165888=116785 at active
    have form : i=116785+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route116785 _)
  · change i%165888=135217 at active
    have form : i=135217+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route135217 _)
  · change i%165888=153649 at active
    have form : i=153649+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route153649 _)

theorem phase49 (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := by
  have h := multiplicity i p
  rw [if_neg (P53Local322.needTernary need)] at h
  cases eq : matching i with
  | nil => simp [eq] at h
  | cons s l =>
    have hit : s ∈ matching i := by rw [eq]; simp
    have ok := List.mem_filter.mp hit
    exact dispatch i ih s ok.1 (of_decide_eq_true ok.2)

theorem strictCalls (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, Live j → ¬Target j → rank j < rank i → Transfer j) : Transfer i :=
  phase49 i p need (fun j live off down => ih j live off (by omega))

theorem fromExterior (ext : Exterior) (i : Nat) (p : Target i)
    (need : P53Weighted.Need i) : Transfer i :=
  phase49 i p need (fun j live off _ => ext j live off)

theorem pendingWitness : Live 49 ∧ Target 49 :=
  ⟨CollatzResidualBase0Rank0P53Phase43.pending49,rfl⟩

theorem freshOfSafe {i : Nat} (p : i%2048=49) (hs : P53Three.Safe i) :
    Live i ∧ Target i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at p <;> omega
  have off : PhaseSeven.Off i := by unfold PhaseSeven.Off; omega
  have ok : P53Local345.Allowed i :=
    ⟨⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
      by unfold P53Local322.Target; omega⟩,by omega,by omega⟩
  obtain ⟨need,cut,_⟩ := P53Local345.admissible ok
  have old : ¬Prior i := fun h => h.elim cut (fun q => q.elim ok.2.1 ok.2.2)
  exact ⟨⟨⟨⟨⟨need,fun h => h.elim old (by unfold Added; omega)⟩,by unfold P53Local29.Target; omega⟩,
    by unfold P53Local376.Target; omega⟩,by unfold P53Local43.Target; omega⟩,p⟩

theorem fresh2097 (t : Nat) : Live (2097+165888*t) ∧ Target (2097+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 2097 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh98353 (t : Nat) : Live (98353+165888*t) ∧ Target (98353+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 98353 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh49 (t : Nat) : Live (49+165888*t) ∧ Target (49+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 49 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh12337 (t : Nat) : Live (12337+165888*t) ∧ Target (12337+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 12337 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh6193 (t : Nat) : Live (6193+165888*t) ∧ Target (6193+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 6193 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh24625 (t : Nat) : Live (24625+165888*t) ∧ Target (24625+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 24625 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh43057 (t : Nat) : Live (43057+165888*t) ∧ Target (43057+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 43057 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh61489 (t : Nat) : Live (61489+165888*t) ∧ Target (61489+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 61489 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh79921 (t : Nat) : Live (79921+165888*t) ∧ Target (79921+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 79921 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh116785 (t : Nat) : Live (116785+165888*t) ∧ Target (116785+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 116785 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh135217 (t : Nat) : Live (135217+165888*t) ∧ Target (135217+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 135217 165888 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh153649 (t : Nat) : Live (153649+165888*t) ∧ Target (153649+165888*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 153649 165888 t
    (by unfold P53Three.AffineSafe; decide))

end P53Local49
