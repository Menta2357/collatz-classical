import Independent469Delta
namespace MinYRecCommonLateFresh
open CentralBridge Phase85Unweighted
set_option maxHeartbeats 6000000
private theorem rootPhase (p : Prog) (A : p.a%2048=1175) (D : p.d%2048=0) (w : Nat) :
    p.at w%2048=1175 := by
  unfold Prog.at
  rw [Nat.add_mod,Nat.mul_mod,A,D]
  simp
private theorem refinePhase (r m w : Nat) : (CrossInverse1175RefinedV3.root r m).at w%2048=1175 := by
  change (49448809036951+641959232274432*r+(641959232274432*m)*w)%2048=1175
  rw [Nat.mul_assoc]; omega
private theorem genericPhase (r w : Nat) : (CrossInverse1175GenericTwoLeavesV2.root r).at w%2048=1175 := by
  change (CrossInverse1175RefinedV3.root r 65536).at w%2048=1175
  exact refinePhase r 65536 w
theorem beforeLate (i : Nat) (P : i%2048≠1175) :
    Independent469Delta.Updated i ↔ SignedUniversalDelta.Updated i := by
  refine ⟨?_,fun h => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (h))))))))))⟩
  rintro ((((((((((old|cross31)|bankV8)|r15)|full5)|holdout)|bank108)|signatures)|refined)|common)|independent)
  · exact old
  · obtain ⟨⟨w,eq⟩,_,_⟩:=cross31
    apply False.elim; apply P; rw [eq]
    exact rootPhase _ (by decide +kernel) (by decide +kernel) w
  · apply False.elim; apply P
    rcases bankV8.1 with ⟨w,eq⟩|⟨w,eq⟩|⟨w,eq⟩|⟨w,eq⟩|⟨w,eq⟩|⟨w,eq⟩ <;>
      rw [eq] <;> exact rootPhase _ (by decide +kernel) (by decide +kernel) w
  · apply False.elim; apply P
    rcases r15.1 with ⟨w,eq⟩|⟨w,h,b,E,G,eq⟩
    · rw [eq]; exact rootPhase _ (by decide +kernel) (by decide +kernel) w
    · rw [eq]; exact rootPhase _ (by decide +kernel) (by decide +kernel) _
  · obtain ⟨⟨w,eq⟩,_,_⟩:=full5
    apply False.elim; apply P; rw [eq]; exact rootPhase _ (by decide +kernel) (by decide +kernel) w
  · obtain ⟨⟨w,eq⟩,_,_⟩:=holdout
    apply False.elim; apply P; rw [eq]; exact rootPhase _ (by decide +kernel) (by decide +kernel) w
  · apply False.elim; apply P
    rcases bank108.1 with ⟨r,_,w,eq⟩|⟨x,_,w,eq⟩
    · rw [eq]; exact genericPhase r w
    · rw [eq]; exact genericPhase _ w
  · obtain ⟨⟨x,_,w,eq⟩,_,_⟩:=signatures
    apply False.elim; apply P; rw [eq]; exact genericPhase _ w
  · apply False.elim; apply P
    rcases refined.1 with ⟨x,_,w,eq⟩|⟨w,eq⟩ <;> rw [eq] <;> exact refinePhase _ _ w
  · obtain ⟨⟨x,_,w,eq⟩,_,_⟩:=common
    apply False.elim; apply P; rw [eq]; exact refinePhase _ _ w
  · obtain ⟨⟨x,_,w,eq⟩,_,_⟩:=independent
    apply False.elim; apply P; rw [eq]; exact refinePhase _ _ w
#print axioms beforeLate
end MinYRecCommonLateFresh
