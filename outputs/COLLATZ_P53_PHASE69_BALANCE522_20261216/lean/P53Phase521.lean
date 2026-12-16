import P53Routes521
namespace P53Local521
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

/-- Domains of physical paths. The two ternary branches of 57 (and of 69)
    share a single sector weight. -/
def blocks : List (Nat × Nat) := [
  ⟨6144,55⟩,
  ⟨55296,45111⟩,
  ⟨55296,2103⟩,
  ⟨55296,8247⟩,
  ⟨55296,14391⟩,
  ⟨55296,20535⟩,
  ⟨55296,26679⟩,
  ⟨55296,32823⟩,
  ⟨55296,38967⟩,
  ⟨55296,51255⟩,
  ⟨6144,57⟩,
  ⟨6144,4153⟩,
  ⟨6144,69⟩,
  ⟨6144,4165⟩]
def matching (i : Nat) := blocks.filter fun s => decide (i%s.1 = s.2)
theorem blockCount : blocks.length = 14 := by rfl

theorem matchingMod (i : Nat) : matching (i%55296) = matching i := by
  suffices lift : ∀ l : List (Nat × Nat), l.all (fun s => decide (s.1 ∣ 55296)) = true →
      l.filter (fun s => decide (i%55296%s.1=s.2)) =
        l.filter (fun s => decide (i%s.1=s.2)) from lift blocks (by decide +kernel)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons s l ih =>
    intro h
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.filter_cons,Nat.mod_mod_of_dvd i h.1,ih h.2]

theorem grid (p : Nat) (hp : p=55 ∨ p=57 ∨ p=69) :
    (List.range 27).all (fun t =>
    decide ((matching (p+2048*t)).length = if (p+2048*t)%3=2 then 0 else 1)) = true := by
  rcases hp with rfl|rfl|rfl <;> decide +kernel

theorem multiplicity (i : Nat) (p : Target i) :
    (matching i).length = if i%3=2 then 0 else 1 := by
  have rep : i%55296 = i%2048+2048*(i%55296/2048) := by omega
  have small : i%55296/2048 < 27 := by omega
  have h := List.all_eq_true.mp (grid (i%2048) p) (i%55296/2048) (List.mem_range.mpr small)
  simp only [decide_eq_true_eq] at h
  rw [← rep,Nat.mod_mod_of_dvd i (by decide : 3 ∣ 55296),matchingMod] at h
  exact h

theorem dispatch (i : Nat) (ih : IH i) (s : Nat × Nat)
    (m : s ∈ blocks) (active : i%s.1 = s.2) : Transfer i := by
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change i%6144=55 at active
    have form : i=55+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route55 _)
  · change i%55296=45111 at active
    have form : i=45111+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route45111 _)
  · change i%55296=2103 at active
    have form : i=2103+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route2103 _)
  · change i%55296=8247 at active
    have form : i=8247+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route8247 _)
  · change i%55296=14391 at active
    have form : i=14391+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route14391 _)
  · change i%55296=20535 at active
    have form : i=20535+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route20535 _)
  · change i%55296=26679 at active
    have form : i=26679+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route26679 _)
  · change i%55296=32823 at active
    have form : i=32823+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route32823 _)
  · change i%55296=38967 at active
    have form : i=38967+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route38967 _)
  · change i%55296=51255 at active
    have form : i=51255+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route51255 _)
  · change i%6144=57 at active
    have form : i=57+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route57 _)
  · change i%6144=4153 at active
    have form : i=4153+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route4153 _)
  · change i%6144=69 at active
    have form : i=69+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route69 _)
  · change i%6144=4165 at active
    have form : i=4165+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route4165 _)

theorem phase (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := by
  have h := multiplicity i p
  rw [if_neg (P53Local322.needTernary need)] at h
  cases eq : matching i with
  | nil => simp [eq] at h
  | cons s l =>
    have hit : s ∈ matching i := by rw [eq]; simp
    have ok := List.mem_filter.mp hit
    exact dispatch i ih s ok.1 (of_decide_eq_true ok.2)

theorem phase55 (i : Nat) (p : i%2048=55) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := phase i (Or.inl p) need ih
theorem phase57 (i : Nat) (p : i%2048=57) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := phase i (Or.inr (Or.inl p)) need ih
theorem phase69 (i : Nat) (p : i%2048=69) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := phase i (Or.inr (Or.inr p)) need ih

theorem strictCalls (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, Live j → ¬Target j → rank j < rank i → Transfer j) : Transfer i :=
  phase i p need (fun j live off down => ih j live off (by omega))

theorem fromExterior (ext : Exterior) (i : Nat) (p : Target i)
    (need : P53Weighted.Need i) : Transfer i :=
  phase i p need (fun j live off _ => ext j live off)

/-- Full row, including all 17 carried calls and the new one. -/
theorem repair451 (t : Nat) (ih : IH (451+576*t)) : Transfer (451+576*t) :=
  runRoute ih (route451 t)

theorem repairFromExterior (ext : Exterior) (t : Nat) : Transfer (451+576*t) :=
  repair451 t (fun j live off _ => ext j live off)

theorem joint (ext : Exterior) :
    (∀ i, Live i → Target i → Transfer i) ∧ (∀ t, Transfer (451+576*t)) :=
  ⟨fun i live p => fromExterior ext i p ((liveSpec i).mp live).1, repairFromExterior ext⟩

theorem pendingWitness : Live 55 ∧ Target 55 :=
  ⟨CollatzResidualBase0Rank0P53Phase49.pending55,Or.inl rfl⟩

theorem noNine {i : Nat} (need : P53Weighted.Need i) : i%54≠9 := by
  have prior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := need.1.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n1,n63,n117⟩ := prior
  intro eq
  have h : i=9+162*(i/162) ∨ i=63+162*(i/162) ∨ i=117+162*(i/162) := by omega
  rcases h with a|b|c
  · exact n1 (i/162) a
  · exact n63 ⟨i/162,b⟩
  · exact n117 ⟨i/162,c⟩

/-- Exact intersection with the integrated phase-49 parent. -/
theorem liveIff (i : Nat) (target : Target i) :
    Live i ↔ (i%3≠2 ∧ i%54≠9) := by
  constructor
  · intro l
    have n := ((liveSpec i).mp l).1
    exact ⟨P53Local322.needTernary n, noNine n⟩
  rintro ⟨h3,h54⟩
  unfold Target at target
  have hs : P53Three.Safe i := by unfold P53Three.Safe; omega
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at target <;> omega
  have off : PhaseSeven.Off i := by unfold PhaseSeven.Off; omega
  have ok : P53Local345.Allowed i :=
    ⟨⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
      by unfold P53Local322.Target; omega⟩,by omega,by omega⟩
  obtain ⟨need,cut,_⟩ := P53Local345.admissible ok
  have old : ¬Prior i := fun h => h.elim cut (fun q => q.elim ok.2.1 ok.2.2)
  exact ⟨⟨⟨⟨⟨need,fun h => h.elim old (by unfold Added; omega)⟩,by unfold P53Local29.Target; omega⟩,
    by unfold P53Local376.Target; omega⟩,by unfold P53Local43.Target; omega⟩,
    by unfold P53Local49.Target; omega⟩

theorem gridCount (p : Nat) (hp : p=55 ∨ p=57 ∨ p=69) :
    ((List.range 27).filter fun t => decide ((p+2048*t)%3≠2)).length = 18 ∧
    ((List.range 27).filter fun t => decide ((p+2048*t)%3≠2 ∧ (p+2048*t)%54≠9)).length = 17 := by
  rcases hp with rfl|rfl|rfl <;> decide +kernel

theorem livePeriodic (p t : Nat) (hp : p=55 ∨ p=57 ∨ p=69) :
    Live (p+2048*t) ↔ Live (p+2048*(t%27)) := by
  have a : Target (p+2048*t) := by unfold Target; omega
  have b : Target (p+2048*(t%27)) := by unfold Target; omega
  rw [liveIff _ a,liveIff _ b]
  omega

theorem fresh55 (t : Nat) : Live (55+55296*t) ∧ Target (55+55296*t) := by
  have h : Target (55+55296*t) := by unfold Target; omega
  exact ⟨(liveIff _ h).mpr (by omega),h⟩

theorem fresh57 (t : Nat) : Live (57+55296*t) ∧ Target (57+55296*t) := by
  have h : Target (57+55296*t) := by unfold Target; omega
  exact ⟨(liveIff _ h).mpr (by omega),h⟩

theorem fresh69 (t : Nat) : Live (69+55296*t) ∧ Target (69+55296*t) := by
  have h : Target (69+55296*t) := by unfold Target; omega
  exact ⟨(liveIff _ h).mpr (by omega),h⟩

theorem fresh4153 (t : Nat) : Live (4153+55296*t) ∧ Target (4153+55296*t) := by
  have h : Target (4153+55296*t) := by unfold Target; omega
  exact ⟨(liveIff _ h).mpr (by omega),h⟩

theorem fresh4165 (t : Nat) : Live (4165+55296*t) ∧ Target (4165+55296*t) := by
  have h : Target (4165+55296*t) := by unfold Target; omega
  exact ⟨(liveIff _ h).mpr (by omega),h⟩

theorem fresh45111 (t : Nat) : Live (45111+55296*t) ∧ Target (45111+55296*t) := by
  have h : Target (45111+55296*t) := by unfold Target; omega
  exact ⟨(liveIff _ h).mpr (by omega),h⟩

end P53Local521
