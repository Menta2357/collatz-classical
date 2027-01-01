import Base0A11855Phase117

namespace Base0A11855Outer

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem qOrigin54 (q : Nat) : Base0K1L15.a q%54=9 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem a13_mod54 (s : Nat) : Base0Corte58Q12.a13 s%54=9 := by
  unfold Base0Corte58Q12.a13
  omega

private theorem a12_mod54 (s : Nat) : Base0Corte58Q12.a12 s%54=9 := by
  unfold Base0Corte58Q12.a12
  omega

private theorem aQ_mod54 (s : Nat) : Base0Corte58Q12.aQ s%54=9 := by
  unfold Base0Corte58Q12.aQ
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

/-- Admission of an odd source in phase 17 when it lies outside 9 mod 54.
    All historical K1 exclusions are subsets of 9 mod 54. -/
theorem payOuterNo54 (rem : Base0A11855.Remaining0) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (no54 : i%54≠9)
    (reserve : i%8192≠8191) (no15 : i%32≠15)
    (no45 : i%196608≠45) (no103 : i%128≠103)
    (no443 : i%2048≠443) (no205 : i%256≠205)
    (no343 : i%512≠343)
    (no17Or58 : i%32≠17 ∨ ¬Base0Corte58Q12.Removed58 i) : Transfer i := by
  by_cases no17 : i%32≠17
  · exact Base0A11855Leaves.payOuterAny rem i odd ternary no54 reserve
      no15 no17 no45 no103 no443 no205 no343
  have no58 := no17Or58.resolve_left no17
  by_cases neighbor : Fusion701Pruned.NeighborGuard i
  · rcases neighbor with ⟨c,k,d,eq,book,phase⟩ | ⟨c,k,d,eq,book,phase⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d book phase).mp
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases favorable : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved favorable
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,neighbor⟩
    · rintro ⟨k,eq⟩
      clear rem odd no54 reserve no15 no45 no103 no443 no205 no343 no17
        neighbor direct favorable
      omega
    · rintro ⟨k,eq⟩
      clear rem odd ternary no54 no15 no45 no103 no443 no205 no343 no17
        neighbor direct favorable
      omega
  apply rem i ?_ favorable no443 no205 no343
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨q,_,rfl⟩
    exact no54 (by unfold Base0K1FirstCut.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q0.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q3.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q6.a; omega)
  · rintro ⟨q,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; unfold Base0K1Direct17.a Base0K1FirstCut.a; omega)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; unfold Base0K1L15Odds.a; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q9.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0Reserve15.a; omega)
  · exact no58
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact no54 (a13_mod54 j)
    · exact no54 (a12_mod54 j)
  · rintro ⟨z,rfl,_⟩
    exact no54 (aQ_mod54 z)
  · rintro ⟨n,rfl⟩
    exact no54 (by unfold Base0Q12H4RPos.a; omega)
  · rintro ⟨j,_,_,_,eq,_,_,_,_⟩
    exact no54 (by rw [eq]; unfold Base0Q12H3_52.a; omega)
  · intro p eq
    exact no54 (by rw [eq]; unfold Base0Lift59Direct.a59; simp only [Nat.reducePow]; omega)
  · intro n eq
    exact no54 (by rw [eq]; unfold Base0Lift1Direct.a1; omega)
  · rintro ⟨n,eq⟩
    exact no54 (by rw [eq]; unfold CollatzResidualBase0Rank0Phase63.a; omega)
  · rintro ⟨n,eq⟩
    exact no54 (by rw [eq]; unfold CollatzResidualBase0Rank0Phase117.a; omega)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem pay58 (rem : Base0A11855.Remaining0) (s : Nat) :
    Transfer (Base0Corte58Q12.a58 s) := by
  have pb : Transfer (Base0Corte58Q12.b58 s) := by
    apply payOuterNo54 rem
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · exact Or.inl (by unfold Base0Corte58Q12.b58; omega)
  intro hx
  have hbX := (meeting (Base0Corte58Q12.c58_0_0 s)
    (Base0Corte58Q12.c58_0_1 s)).mp hx
  exact (meeting (Base0Corte58Q12.c58_1_0 s)
    (Base0Corte58Q12.c58_1_1 s)).mp (pb hbX)

theorem pay443 (rem : Base0A11855.Remaining0) (q : Nat)
    (ternary : Base0A11443.a q%3≠2) : Transfer (Base0A11443.a q) := by
  apply Base0A11443.transferViaB q
  by_cases nine : Base0A11443.b q%54=9
  · have eq : Base0A11443.b q=9+54*(Base0A11443.b q/54) := by omega
    rw [eq]
    exact Base0A11855Phase117.transfer9 rem _
  apply payOuterNo54 rem
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.a Base0A11443.b at *; omega
  · exact nine
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · exact Or.inl (by unfold Base0A11443.b; omega)

theorem pay205 (rem : Base0A11855.Remaining0) (q : Nat) :
    Transfer (Base0A11Cut205.a q) := by
  apply Base0A11Cut205.transferViaB q
  apply payOuterNo54 rem <;> unfold Base0A11Cut205.b <;> omega

theorem pay103 (rem : Base0A11855.Remaining0) (q : Nat)
    (ternary : CollatzResidualBase0Rank0Phase103.a q%3≠2)
    (reserve : CollatzResidualBase0Rank0Phase103.a q%8192≠8191) :
    Transfer (CollatzResidualBase0Rank0Phase103.a q) := by
  have pb : Transfer (CollatzResidualBase0Rank0Phase103.b q) := by
    by_cases nine : CollatzResidualBase0Rank0Phase103.b q%54=9
    · have eq : CollatzResidualBase0Rank0Phase103.b q=
          9+54*(CollatzResidualBase0Rank0Phase103.b q/54) := by omega
      rw [eq]
      exact Base0A11855Phase117.transfer9 rem _
    apply payOuterNo54 rem
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.a CollatzResidualBase0Rank0Phase103.b at *
      omega
    · exact nine
    · unfold CollatzResidualBase0Rank0Phase103.a CollatzResidualBase0Rank0Phase103.b at *
      omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · exact Or.inl (by unfold CollatzResidualBase0Rank0Phase103.b; omega)
  intro hx
  have hbX := (pathConv (CollatzResidualBase0Rank0Phase103.bX q)).mpr
    ((pathConv (CollatzResidualBase0Rank0Phase103.aX q)).mp hx)
  have hbY := pb hbX
  exact (pathConv (CollatzResidualBase0Rank0Phase103.aY q)).mpr
    ((pathConv (CollatzResidualBase0Rank0Phase103.bY q)).mp hbY)

/-- Total odd-leaf consumer on this audited support; prior sectors are paid by
    their physical source books, and the 343 cut never funds itself. -/
theorem payOdd (rem : Base0A11855.Remaining0) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (reserve : i%8192≠8191)
    (no15 : i%32≠15) (no45 : i%196608≠45)
    (no343 : i%512≠343) : Transfer i := by
  by_cases nine : i%54=9
  · have eq : i=9+54*(i/54) := by omega
    rw [eq]
    exact Base0A11855Phase117.transfer9 rem _
  by_cases old103 : i%128=103
  · have eq : i=CollatzResidualBase0Rank0Phase103.a (i/128) := by
      unfold CollatzResidualBase0Rank0Phase103.a; omega
    rw [eq]
    exact pay103 rem _ (eq ▸ ternary) (eq ▸ reserve)
  by_cases old443 : i%2048=443
  · have eq : i=Base0A11443.a (i/2048) := by unfold Base0A11443.a; omega
    rw [eq]
    exact pay443 rem _ (eq ▸ ternary)
  by_cases old205 : i%256=205
  · have eq : i=Base0A11Cut205.a (i/256) := by unfold Base0A11Cut205.a; omega
    rw [eq]
    exact pay205 rem _
  by_cases old58 : Base0Corte58Q12.Removed58 i
  · rcases old58 with ⟨s,_,eq⟩
    rw [eq]
    exact pay58 rem s
  exact payOuterNo54 rem i odd ternary nine reserve no15 no45 old103
    old443 old205 no343 (Or.inr old58)

end Base0A11855Outer
