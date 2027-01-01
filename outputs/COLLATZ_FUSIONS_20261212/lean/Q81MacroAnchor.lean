import Q81HardMacroGraph

namespace CollatzCharacterBridge.Q81MacroAnchor

open P5CompensationMeetings (Affine Word checkWord word_segment endpoint affine_edge)
open Front4bQ81C7Next (X)
open Front4bRowC7 (seed)
open Q81PhaseThreeInjective (PhaseEdge)
open Q81HardMacroGraph (SmallEdge Edge phase_excludes_hard)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

private def base : Affine :=
  ⟨216656961619972678638218971171967,324518553658426726783156020576256⟩

private def backwardRoot : Affine :=
  ⟨618254200526646938119664102599809,926048982908189704504266658086912⟩

/-- The extra backward edge and the exact seven real edges from T60 to X. -/
private def word : Word :=
  [(2, ⟨463690650394985203589748076949857,694536737181142278378199993565184⟩),
   (2, ⟨347767987796238902692311057712393,520902552885856708783649995173888⟩),
   (2, ⟨260825990847179177019233293284295,390676914664392531587737496380416⟩),
   (1, ⟨391238986270768765528849939926443,586015371996588797381606244570624⟩),
   (1, ⟨586858479406153148293274909889665,879023057994883196072409366855936⟩),
   (2, ⟨440143859554614861219956182417249,659267293496162397054307025141952⟩),
   (2, ⟨330107894665961145914967136812937,494450470122121797790730268856464⟩),
   (2, ⟨247580920999470859436225352609703,370837852591591348343047701642348⟩)]

private theorem seedEq (t : Nat) : base.at t=seed t := by
  change _=Front4bRowEven.originalSeed (Front4bRowC7.parameter t)
  rw [Front4bRowEven.originalSeedFormula]
  simp only [base,Affine.at,Front4bRowC7.parameter,Nat.mul_add,←Nat.mul_assoc,
    Nat.reduceMul,Nat.reduceAdd] <;> omega

private def Within (y : Affine) : Prop :=
  y.offset<6*base.offset ∧ y.slope≤6*base.slope

private instance (y : Affine) : Decidable (Within y) := by
  unfold Within
  infer_instance

private def Tagged (x y : Affine) (a : Nat) : Prop :=
  ((a=1 ∧ x.offset%3≠0 ∧ x.slope%3=0 ∧ x.offset%9≠7 ∧ x.slope%9=0) ∨ a=2) ∧
  y.offset%81≠47 ∧ y.slope%81=0

private instance (x y : Affine) (a : Nat) : Decidable (Tagged x y a) := by
  unfold Tagged
  infer_instance

private def checkTag (start : Affine) : Word→Bool
  | [] => decide (Within start)
  | (a,next)::tail => decide (Within start ∧ Tagged start next a) && checkTag next tail

private theorem residueAt {f : Affine} {m : Nat} (t : Nat) (slope : f.slope%m=0) :
    f.at t%m=f.offset%m := by
  change (f.offset+f.slope*t)%m=f.offset%m
  rw [Nat.add_mod,Nat.mul_mod,slope,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

private theorem withinAt {f : Affine} (guard : Within f) (t : Nat) :
    f.at t<6*base.at t := by
  simp only [Affine.at,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le guard.1 (Nat.mul_le_mul_right _ guard.2)

private theorem ordinaryTagged {x y : Affine} {a : Nat}
    (phys : P5CompensationMeetings.EdgeCoefficients x y a) (tag : Tagged x y a)
    (t : Nat) : SmallEdge (x.at t) (y.at t) ∧ Edge (base.at t) (x.at t) (y.at t) := by
  have book := (affine_edge phys t).book
  have phase : y.at t%81≠47 := by rw [residueAt t tag.2.2]; exact tag.2.1
  have competing := phase_excludes_hard (N:=base.at t) phase
  rcases tag.1 with ⟨one,x3,s3,x9,s9⟩|two
  · rw [one] at book
    have q3 : x.at t%3≠0 := by rw [residueAt t s3]; exact x3
    have q9 : x.at t%9≠7 := by rw [residueAt t s9]; exact x9
    exact ⟨Or.inl book,Or.inl ⟨Or.inl ⟨q3,q9,book⟩,competing⟩⟩
  · rw [two] at book
    exact ⟨Or.inr (Or.inl book),Or.inl ⟨Or.inr (Or.inl book),competing⟩⟩

private theorem checkTrace (t : Nat) {start : Affine} {moves : Word}
    (phys : checkWord start moves=true) (tags : checkTag start moves=true) :
    (∀ i≤moves.length, orbit (start.at t) i<6*base.at t) ∧
    (∀ i<moves.length, SmallEdge (orbit (start.at t) i) (orbit (start.at t) (i+1)) ∧
      Edge (base.at t) (orbit (start.at t) i) (orbit (start.at t) (i+1))) := by
  induction moves generalizing start with
  | nil =>
    simp only [checkTag] at tags
    constructor
    · intro i hi
      have z : i=0 := by simp at hi; omega
      subst i
      exact withinAt (of_decide_eq_true tags) t
    · intro i hi
      simp at hi
  | cons e more ih =>
    rcases e with ⟨a,next⟩
    change (decide (P5CompensationMeetings.EdgeCoefficients start next a) &&
      checkWord next more)=true at phys
    change (decide (Within start ∧ Tagged start next a) && checkTag next more)=true at tags
    have pb := Bool.and_eq_true_iff.mp phys
    have tb := Bool.and_eq_true_iff.mp tags
    have head : P5CompensationMeetings.EdgeCoefficients start next a := of_decide_eq_true pb.1
    have guard : Within start ∧ Tagged start next a := of_decide_eq_true tb.1
    have walk := ih pb.2 tb.2
    have nextAt : orbit (start.at t) 1=next.at t :=
      A2Header.physical_endpoint (affine_edge head t).physical
    have advance (i : Nat) : orbit (start.at t) (i+1)=orbit (next.at t) i := by
      rw [show i+1=1+i by omega,orbit_add,nextAt]
    constructor
    · intro i hi
      cases i with
      | zero => exact withinAt guard.1 t
      | succ i =>
        have live : i≤more.length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hi
        rw [advance i]
        exact walk.1 i live
    · intro i hi
      cases i with
      | zero =>
        change SmallEdge (start.at t) (orbit (start.at t) 1) ∧
          Edge (base.at t) (start.at t) (orbit (start.at t) 1)
        rw [nextAt]
        exact ordinaryTagged head guard.2 t
      | succ i =>
        have live : i<more.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
        change SmallEdge (orbit (start.at t) (i+1)) (orbit (start.at t) (i+1+1)) ∧
          Edge (base.at t) (orbit (start.at t) (i+1)) (orbit (start.at t) (i+1+1))
        rw [advance (i+1),advance i]
        exact walk.2 i live

private theorem fixedPhys : checkWord backwardRoot word=true := by decide

private theorem fixedTags : checkTag backwardRoot word=true := by decide

private theorem fixedEnd (t : Nat) : orbit (backwardRoot.at t) 8=X t := by
  have ends := A2Header.physical_endpoint (word_segment t backwardRoot word fixedPhys).physical
  have same : (endpoint backwardRoot word).at t=X t := by
    rw [Front4bQ81C7Next.xAffine]
    rfl
  change orbit (backwardRoot.at t) 8=(endpoint backwardRoot word).at t at ends
  exact ends.trans same

private theorem rootDivisible (t : Nat) : backwardRoot.at t%3=0 := by
  rw [residueAt (f:=backwardRoot) (m:=3) t (by decide)]
  decide

/-- Eight protected, genuine edges connect the multiple-of-three anchor
to X. Every ordinary edge excludes a competing hard predecessor. -/
theorem anchor (t : Nat) :
    ∃ r, r%3=0 ∧ orbit r 8=X t ∧ (∀ i≤8, orbit r i<6*seed t) ∧
      (∀ i<8, SmallEdge (orbit r i) (orbit r (i+1))) ∧
      (∀ i<8, Edge (seed t) (orbit r i) (orbit r (i+1))) := by
  have path := checkTrace t fixedPhys fixedTags
  rw [seedEq t] at path
  exact ⟨backwardRoot.at t,rootDivisible t,fixedEnd t,path.1,
    fun i hi => (path.2 i hi).1,fun i hi => (path.2 i hi).2⟩

end CollatzCharacterBridge.Q81MacroAnchor
