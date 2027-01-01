import R107Links

namespace R107Adaptive
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live Restricted NewDown weights522 rows522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Two natural but invalid translations. At 18 the index is even.
    At 90 the canonical index and the numerical source both fail eligibility. -/
theorem original18 (h : Nat) :
    orbit (base57 h - 1) 18 = X (index18 h) ∧
    orbit (base57 h) 18 = Y (index18 h) ∧ ¬ Live (index18 h) := by
  refine ⟨?_,?_,?_⟩
  · have e := (left18Book h).1
    unfold base57 index18 X
    rw [show 20918538846812176383 + 373546567492618420224*h - 1 =
        20918538846812176382 + 373546567492618420224*h by omega,e]
    omega
  · unfold base57 index18 Y
    rw [(right18Book h).1]
    omega
  · intro l
    have odd : index18 h % 2 = 1 := ((P53Local521.liveSpec _).mp l.1).1.1.1.1.1
    unfold index18 at odd
    omega

private theorem excluded {i : Nat} (h : 8192 ∣ i+1) : ¬ Live i := by
  intro l
  have e : VecinosResiduals.Eligible0 i := ((P53Local521.liveSpec _).mp l.1).1.1.1.1.2.1
  exact e.2.1 h

theorem excluded90 (t : Nat) :
    orbit (origin t) 90 = Y (index90 t) ∧ ¬ Live (index90 t) ∧ ¬ Live (source t) := by
  refine ⟨?_, excluded (by unfold index90; omega), excluded (by unfold source; omega)⟩
  rw [(instance13 t).1,show orbit (prefix26 (prefixParam t)) 90 = W26 (prefixParam t)
     from (prefixBook _).1]
  unfold W26 prefixParam Y index90
  omega

private theorem actual {i : Nat} (res : i%2048=1137 ∨ i%2048=1335)
    (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,rowBank,_,_,_⟩
      cases rowBank <;> unfold A11Favorable.a at res <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49

theorem live61 (t : Nat) : Live (index61 t) :=
  actual (Or.inl (by unfold index61; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))

theorem liveLeaf (t : Nat) : Live (leaf t) :=
  actual (Or.inr (by unfold leaf; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))

theorem price (t : Nat) : NewDown (index61 t) (leaf t) :=
  AutoRank.sound weights522
    ⟨193097512021290635018778565064542478867569,229651807495169757903555555471100408233984,
     4316065729140280969860670679760183,5133117902915993882050116855005184⟩
    (by decide +kernel) t

theorem rawSourceTooLarge (t : Nat) : 10*index61 t < source t ∧
    ¬ NewDown (index61 t) (source t) := by
  have h : 10*index61 t < source t := by unfold index61 source; omega
  refine ⟨h,?_⟩
  have u : AutoRank.wt weights522 (index61 t) ≤ 1 :=
    Nat.le_trans (AutoRank.upper weights522 193097512021290635018778565064542478867569
      229651807495169757903555555471100408233984 t) (by decide +kernel)
  have v : 1 ≤ AutoRank.wt weights522 (source t) := AutoRank.baseBound _ _
  have z := Nat.mul_le_mul_right (2*index61 t+1) u
  have w := Nat.mul_le_mul_right (2*source t+1) v
  unfold NewDown P53Balance.newRank AutoRank.rank
  omega

/-- A stronger condition than testing the new origin alone. Neither end occurs
    on either side of any earlier row. The ternary part of the guard matters. -/
def separated (x : Nat) : Prop :=
  (∀ j, ¬AutoRank.Edge rows522 j x) ∧ (∀ j, ¬AutoRank.Edge rows522 x j)

private theorem separateAt (x r : Nat) (res : x%221184=r)
    (chk : rows522.all (fun e => decide (
      e.a%Nat.gcd e.d 221184 ≠ r%Nat.gcd e.d 221184 ∧
      e.b%Nat.gcd e.s 221184 ≠ r%Nat.gcd e.s 221184)) = true) : separated x := by
  constructor
  · rintro j ⟨e,mem,t,_,rfl⟩
    have h := List.all_eq_true.mp chk e mem
    simp only [decide_eq_true_eq] at h
    exact Four.affineAvoid h.1 res
  · rintro j ⟨e,mem,t,rfl,_⟩
    have h := List.all_eq_true.mp chk e mem
    simp only [decide_eq_true_eq] at h
    exact Four.affineAvoid h.2 res

theorem gap61 (t : Nat) : separated (index61 t) :=
  separateAt _ 23665 (by unfold index61; omega) (by decide +kernel)

theorem gapLeaf (t : Nat) : separated (leaf t) :=
  separateAt _ 56631 (by unfold leaf; omega) (by decide +kernel)

theorem distinct (s t : Nat) : index61 s ≠ leaf t := by
  unfold index61 leaf
  omega

/-- The only recursive premise in the splice is Transfer at the cheaper leaf.
    The path through source is an equality, never a request for Converges. -/
theorem transport {s p q : Nat}
    (join : orbit (Y (leaf s)) p = orbit (source s) q)
    (paid : Transfer (leaf s)) : Transfer (index61 s) := by
  intro h
  have hx : Converges (X (leaf s)) := by
    rw [← left s]
    exact (converges_shift _ _).mpr h
  have hy := (converges_shift _ p).mpr (paid hx)
  rw [join] at hy
  have hn := (sameOrbit s).mpr ((converges_shift _ _).mp hy)
  rw [← right s]
  exact (converges_shift _ _).mpr hn

theorem transfer522 (t : Nat) (ih : Restricted (index61 (parameter t))) :
    Transfer (index61 (parameter t)) :=
  transport (splice t) (ih _ (liveLeaf _) (by unfold leaf; omega) (price _))

end R107Adaptive
