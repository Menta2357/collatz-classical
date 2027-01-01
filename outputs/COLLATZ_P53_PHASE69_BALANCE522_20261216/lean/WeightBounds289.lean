import P53Rank289

namespace SelectorAudit289
open P53Rank289 (rows weights)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- A competitor assigns positive integral weights by residue class modulo 2048.
    It must satisfy the prescribed contraction on all calls in this graph. -/
def Valid (w : Nat → Nat) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i, w i = w (i%2048)) ∧
  ∀ j i, AutoRank.Edge rows j i →
    4096 * (w j * (2*j+1)) < 729 * (w i * (2*i+1))

theorem lowerBounds {w : Nat → Nat} (hw : Valid w) :
    72311 ≤ w 21 ∧ 558428 ≤ w 25 ∧ 75305992 ≤ w 341 := by
  obtain ⟨pos,per,down⟩ := hw
  have a : AutoRank.Edge rows 276697 21 :=
    P53Rank289.edge21 ⟨21,2048,276697,25165824⟩
      (List.mem_of_getElem? (i:=1) rfl) 0
  have b : AutoRank.Edge rows 2534395 25 :=
    P53Rank289.edge25 ⟨25,2048,2534395,191102976⟩
      (List.mem_of_getElem? (i:=4) rfl) 0
  have c : AutoRank.Edge rows 499737 20821 :=
    ⟨⟨20821,24576,499737,589824⟩,
      List.mem_append_left _ (List.mem_append_left _ P53Rank289.criticalRow),0,rfl,rfl⟩
  have h21 := down _ _ a
  have h25 := down _ _ b
  have h341 := down _ _ c
  rw [show w 499737 = w 25 from per 499737, show w 20821 = w 341 from per 20821] at h341
  have pa := pos 276697
  have pb := pos 2534395
  omega

private theorem modular (ss : List AutoRank.Sector)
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

theorem attained : Valid (AutoRank.wt weights) ∧
    AutoRank.wt weights 21 = 72311 ∧ AutoRank.wt weights 25 = 558428 ∧
    AutoRank.wt weights 341 = 75305992 := by
  refine ⟨⟨fun i => AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights,
    modular weights (by decide +kernel),fun _ _ h => P53Rank289.contraction h⟩,?_⟩
  decide +kernel

/-- Simultaneous componentwise minimum at precisely these three residues,
    for this graph and factor. Other kinds of ranking need not obey these bounds. -/
theorem optimalThree :
    Valid (AutoRank.wt weights) ∧
    ∀ w, Valid w → AutoRank.wt weights 21 ≤ w 21 ∧
                    AutoRank.wt weights 25 ≤ w 25 ∧
                    AutoRank.wt weights 341 ≤ w 341 := by
  obtain ⟨valid,h21,h25,h341⟩ := attained
  refine ⟨valid, fun _ hw => ?_⟩
  rw [h21,h25,h341]
  exact lowerBounds hw

/-- An incoming edge constrains any later attempt to raise weight 1.
    This is already forced by t=1 in one of the old rows. -/
theorem ceilingOne {w : Nat → Nat} (hw : Valid w) (h7 : w 7 = 108914) :
    w 1 ≤ 91896 := by
  have mem : (⟨7,262144,1,55296⟩ : Four.Row) ∈ Phase13.rows :=
    List.mem_of_getElem? (i:=246) rfl
  have edge : AutoRank.Edge rows 55297 262151 :=
    ⟨_,List.mem_append_left _ (List.mem_append_left _ mem),1,rfl,rfl⟩
  have h := hw.2.2 _ _ edge
  rw [show w 55297 = w 1 from hw.2.1 55297, show w 262151 = w 7 from hw.2.1 262151,h7] at h
  omega

/-- At the index 1 itself the current graph metric admits no contracted child. -/
theorem baseOne (j : Nat) :
    ¬ 4096 * P53Rank289.rank j < 729 * P53Rank289.rank 1 := by
  have pos := attained.1.1 j
  have one : P53Rank289.rank 1 = 3 := by decide +kernel
  rw [one]
  have low : 1 ≤ P53Rank289.rank j :=
    Nat.mul_pos pos (Nat.succ_pos (2*j))
  omega

end SelectorAudit289
