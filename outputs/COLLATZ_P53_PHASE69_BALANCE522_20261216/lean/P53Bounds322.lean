import P53Rank322

namespace P53Local322
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Compare only positive integral weights by residue modulo 2048,
    for this exact list of calls and this strict contraction factor. -/
def Valid (w : Nat → Nat) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i, w i = w (i%2048)) ∧
  ∀ j i, AutoRank.Edge rows j i →
    4096 * (w j * (2*j+1)) < 729 * (w i * (2*i+1))

private theorem periodic (ss : List AutoRank.Sector)
    (ok : ss.all (fun s => decide (2048 % s.m = 0)) = true) (i : Nat) :
    AutoRank.wt ss i = AutoRank.wt ss (i%2048) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    have e := ih ok.2
    unfold AutoRank.wt at e ⊢
    simp only [AutoRank.bound, Nat.mod_mod_of_dvd i (Nat.dvd_of_mod_eq_zero ok.1)]
    rw [e]

theorem attained : Valid (AutoRank.wt weights) :=
  ⟨fun i => AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights,
    periodic weights (by decide +kernel),fun _ _ h => contraction h⟩

theorem forced1 {w : Nat → Nat} (hw : Valid w) : 13961946 ≤ w 1 := by
  have e : AutoRank.Edge rows 3727389 1 :=
    ⟨⟨1,6144,3727389,10871635968⟩, List.mem_of_getElem? (i:=299) rfl, 0, rfl, rfl⟩
  have down := hw.2.2 3727389 1 e
  have low := hw.1 3727389
  omega

theorem forced27 {w : Nat → Nat} (hw : Valid w) : 563126 ≤ w 27 := by
  have e : AutoRank.Edge rows 2756167 27 :=
    ⟨⟨27,2048,2756167,201326592⟩, List.mem_of_getElem? (i:=311) rfl, 0, rfl, rfl⟩
  have down := hw.2.2 2756167 27 e
  have low := hw.1 2756167
  omega

theorem forced31 {w : Nat → Nat} (hw : Valid w) : 279369 ≤ w 31 := by
  have e : AutoRank.Edge rows 1566229 31 :=
    ⟨⟨31,4096,1566229,201326592⟩, List.mem_of_getElem? (i:=320) rfl, 0, rfl, rfl⟩
  have down := hw.2.2 1566229 31 e
  have low := hw.1 1566229
  omega

theorem forced7 {w : Nat → Nat} (hw : Valid w) : 16547492 ≤ w 7 := by
  have e : AutoRank.Edge rows 5529601 26214407 :=
    ⟨⟨7,262144,1,55296⟩, List.mem_of_getElem? (i:=246) rfl, 100, rfl, rfl⟩
  have down := hw.2.2 5529601 26214407 e
  rw [show w 26214407 = w 7 from hw.2.1 26214407] at down
  rw [show w 5529601 = w 1 from hw.2.1 5529601] at down
  have low := forced1 hw
  omega

theorem forced341 {w : Nat → Nat} (hw : Valid w) : 557918780 ≤ w 341 := by
  have e : AutoRank.Edge rows 51207 8533 :=
    ⟨⟨8533,24576,51207,147456⟩, List.mem_of_getElem? (i:=85) rfl, 0, rfl, rfl⟩
  have down := hw.2.2 51207 8533 e
  rw [show w 8533 = w 341 from hw.2.1 8533] at down
  rw [show w 51207 = w 7 from hw.2.1 51207] at down
  have low := forced7 hw
  omega

theorem forced1075 {w : Nat → Nat} (hw : Valid w) : 63472558907 ≤ w 1075 := by
  have e : AutoRank.Edge rows 11919367 17459 :=
    ⟨⟨17459,18432,11919367,12582912⟩, List.mem_of_getElem? (i:=69) rfl, 0, rfl, rfl⟩
  have down := hw.2.2 11919367 17459 e
  rw [show w 17459 = w 1075 from hw.2.1 17459] at down
  rw [show w 11919367 = w 7 from hw.2.1 11919367] at down
  have low := forced7 hw
  omega

/-- Each of the six coordinates attains its lower bound simultaneously.
    No assertion about a different set of edges or a different rank model. -/
theorem optimalSix :
    Valid (AutoRank.wt weights) ∧
    (AutoRank.wt weights 1 = 13961946 ∧
     AutoRank.wt weights 27 = 563126 ∧
     AutoRank.wt weights 31 = 279369 ∧
     AutoRank.wt weights 7 = 16547492 ∧
     AutoRank.wt weights 341 = 557918780 ∧
     AutoRank.wt weights 1075 = 63472558907) ∧
    (∀ w, Valid w → 13961946 ≤ w 1 ∧
      563126 ≤ w 27 ∧
      279369 ≤ w 31 ∧
      16547492 ≤ w 7 ∧
      557918780 ≤ w 341 ∧
      63472558907 ≤ w 1075) := by
  refine ⟨attained,by decide +kernel,?_⟩
  intro w hw
  exact ⟨forced1 hw,forced27 hw,forced31 hw,forced7 hw,forced341 hw,forced1075 hw⟩

/-- Raising only weight 1 cannot extend the former assignment. -/
theorem unchangedSevenImpossible {w : Nat → Nat} (h : Valid w) (old : w 7 = 108914) :
    False := by
  have high := forced7 h
  omega

end P53Local322
