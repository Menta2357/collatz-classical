import CollatzResidualBase0Rank0Q12H4H3_52

namespace Base0Q12H3Leaves

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def OutsideQ : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
    ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
    ¬Base0Q12H5H4R0.Removed i → ¬Base0Q12H4RPos.Removed i →
    ¬Base0Q12H3_52.Removed i → (∀ z, i ≠ aQ z) → Transfer i

def CleanOdd : Prop :=
  ∀ i : Nat, i%2=1 → ¬(3 ∣ i+1) → ¬(8192 ∣ i+1) → i%32≠15 →
    i%196608≠45 → (∀ z, i ≠ aQ z) → Transfer i

private theorem eligibleOrTransfer {i : Nat} (odd : i%2=1)
    (ternary : ¬3 ∣ i+1) (reserve : ¬8192 ∣ i+1) : Eligible0 i ∨ Transfer i := by
  by_cases neighbor : Fusion701Pruned.NeighborGuard i
  · right
    rcases neighbor with ⟨b,k,d,eq,_,_⟩ | ⟨b,k,d,eq,book,phase⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable b k d book phase).mp
  · exact Or.inl ⟨ternary,reserve,neighbor⟩

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem aQphase (z : Nat) : aQ z%32=17 := by
  unfold aQ
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem payPlain (rem : OutsideQ) (i : Nat) (odd : i%2=1)
    (ternary : ¬3 ∣ i+1) (reserve : ¬8192 ∣ i+1)
    (no15 : i%32≠15) (no45 : i%196608≠45) (no17 : i%32≠17)
    (no103 : i%128≠103) : Transfer i := by
  rcases eligibleOrTransfer odd ternary reserve with eligible | paid
  · by_cases direct : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i direct
    · refine rem i odd eligible no15 direct (noCylinder45 no45) no103 ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · exact fun z eq => no17 (by rw [eq]; exact aQphase z)
  · exact paid

private theorem pathConv {x y k o B : Nat} {w : String}
    (path : Path x k y o B w) : Converges x ↔ Converges y := by
  simpa only [path.1] using (converges_shift x k).symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

private theorem bridge {a b k o B : Nat} {w : String}
    (left : Converges (X a) ↔ Converges (X b))
    (right : Path (Y b) k (Y a) o B w) (paid : Transfer b) : Transfer a :=
  fun hx => (pathConv right).mp (paid (left.mp hx))

private theorem transfer103 (rem : OutsideQ) (j : Nat)
    (ternary : ¬3 ∣ CollatzResidualBase0Rank0Phase103.a j+1) :
    Transfer (CollatzResidualBase0Rank0Phase103.a j) := by
  let b := CollatzResidualBase0Rank0Phase103.b j
  have bTernary : ¬3 ∣ b+1 := by
    rintro ⟨k,eq⟩
    apply ternary
    unfold b CollatzResidualBase0Rank0Phase103.b at eq
    unfold CollatzResidualBase0Rank0Phase103.a
    exact ⟨2*k,by omega⟩
  have paid := payPlain rem b
    (by unfold b CollatzResidualBase0Rank0Phase103.b; omega) bTernary
    (by rintro ⟨k,eq⟩; unfold b CollatzResidualBase0Rank0Phase103.b at eq; omega)
    (by unfold b CollatzResidualBase0Rank0Phase103.b; omega)
    (by unfold b CollatzResidualBase0Rank0Phase103.b; omega)
    (by unfold b CollatzResidualBase0Rank0Phase103.b; omega)
    (by unfold b CollatzResidualBase0Rank0Phase103.b; omega)
  open CollatzResidualBase0Rank0Phase103 in
  exact fun hx => (meeting (bY j) (aY j)).mp (paid ((meeting (aX j) (bX j)).mp hx))

private theorem transferFirst (rem : OutsideQ) (q : Nat) (nonzero : q%3≠0) :
    Transfer (Base0K1FirstCut.a q) := by
  let b := Base0K1FirstCut.b q
  have paid := payPlain rem b
    (by unfold b Base0K1FirstCut.b; omega)
    (Base0K1FirstCut.bEligible q nonzero).1 (Base0K1FirstCut.bEligible q nonzero).2.1
    (by unfold b Base0K1FirstCut.b; omega)
    (by unfold b Base0K1FirstCut.b; omega)
    (by unfold b Base0K1FirstCut.b; omega)
    (by unfold b Base0K1FirstCut.b; omega)
  exact bridge (meeting (Base0K1FirstCut.aX q) (Base0K1FirstCut.bX q))
    (Base0K1FirstCut.bY q) paid

private theorem transferQ0 (rem : OutsideQ) (j : Nat) : Transfer (Base0K1Q0.a j) := by
  have paid := payPlain rem (Base0K1Q0.u j)
    (by unfold Base0K1Q0.u; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q0.u at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q0.u at eq; omega)
    (by unfold Base0K1Q0.u; omega)
    (by unfold Base0K1Q0.u; omega)
    (by unfold Base0K1Q0.u; omega)
    (by unfold Base0K1Q0.u; omega)
  intro hx
  have auxX := (meeting (Base0K1Q0.aX j) (Base0K1Q0.uX j)).mp hx
  exact (meeting (Base0K1Q0.uY j) (Base0K1Q0.aY j)).mp (paid auxX)

private theorem transferQ3 (rem : OutsideQ) (j : Nat) : Transfer (Base0K1Q3.a j) := by
  have paid := payPlain rem (Base0K1Q3.u j)
    (by unfold Base0K1Q3.u; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q3.u at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q3.u at eq; omega)
    (by unfold Base0K1Q3.u; omega)
    (by unfold Base0K1Q3.u; omega)
    (by unfold Base0K1Q3.u; omega)
    (by unfold Base0K1Q3.u; omega)
  intro hx
  have auxX := (meeting (Base0K1Q3.aX j) (Base0K1Q3.uX j)).mp hx
  exact (meeting (Base0K1Q3.uY j) (Base0K1Q3.aY j)).mp (paid auxX)

private theorem transferQ6 (rem : OutsideQ) (j : Nat) : Transfer (Base0K1Q6.a j) := by
  have paid := payPlain rem (Base0K1Q6.u j)
    (by unfold Base0K1Q6.u; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q6.u at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q6.u at eq; omega)
    (by unfold Base0K1Q6.u; omega)
    (by unfold Base0K1Q6.u; omega)
    (by unfold Base0K1Q6.u; omega)
    (by unfold Base0K1Q6.u; omega)
  intro hx
  have auxX := (meeting (Base0K1Q6.aX j) (Base0K1Q6.uX j)).mp hx
  exact (meeting (Base0K1Q6.uY j) (Base0K1Q6.aY j)).mp (paid auxX)

private theorem transferQ9 (rem : OutsideQ) (j : Nat) : Transfer (Base0K1Q9.a j) := by
  have paid := payPlain rem (Base0K1Q9.b j)
    (by unfold Base0K1Q9.b; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q9.b at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0K1Q9.b at eq; omega)
    (by unfold Base0K1Q9.b; omega)
    (by unfold Base0K1Q9.b; omega)
    (by unfold Base0K1Q9.b; omega)
    (by unfold Base0K1Q9.b; omega)
  intro hx
  have auxX := (meeting (Base0K1Q9.aX j) (Base0K1Q9.bX j)).mp hx
  exact (meeting (Base0K1Q9.bY j) (Base0K1Q9.aY j)).mp (paid auxX)

private theorem transferReserve (rem : OutsideQ) (j : Nat) : Transfer (Base0Reserve15.a j) := by
  have p1 := payPlain rem (Base0Reserve15.b1 j)
    (by unfold Base0Reserve15.b1; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Reserve15.b1 at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Reserve15.b1 at eq; omega)
    (by unfold Base0Reserve15.b1; omega)
    (by unfold Base0Reserve15.b1; omega)
    (by unfold Base0Reserve15.b1; omega)
    (by unfold Base0Reserve15.b1; omega)
  have p2 := payPlain rem (Base0Reserve15.b2 j)
    (by unfold Base0Reserve15.b2; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Reserve15.b2 at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Reserve15.b2 at eq; omega)
    (by unfold Base0Reserve15.b2; omega)
    (by unfold Base0Reserve15.b2; omega)
    (by unfold Base0Reserve15.b2; omega)
    (by unfold Base0Reserve15.b2; omega)
  have p3 := payPlain rem (Base0Reserve15.b3 j)
    (by unfold Base0Reserve15.b3; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Reserve15.b3 at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Reserve15.b3 at eq; omega)
    (by unfold Base0Reserve15.b3; omega)
    (by unfold Base0Reserve15.b3; omega)
    (by unfold Base0Reserve15.b3; omega)
    (by unfold Base0Reserve15.b3; omega)
  intro hx
  have h1 := p1 ((meeting (Base0Reserve15.aX j) (Base0Reserve15.b1X j)).mp hx)
  have h2 := p2 ((meeting (Base0Reserve15.b1Y j) (Base0Reserve15.b2X j)).mp h1)
  have h3 := p3 ((meeting (Base0Reserve15.b2Y j) (Base0Reserve15.b3X j)).mp h2)
  exact (meeting (Base0Reserve15.b3YZero j) (Base0Reserve15.aY j)).mp h3

private theorem transfer58 (rem : OutsideQ) (j : Nat) : Transfer (Base0Corte58Q12.a58 j) := by
  have paid := payPlain rem (Base0Corte58Q12.b58 j)
    (by unfold Base0Corte58Q12.b58; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Corte58Q12.b58 at eq; omega)
    (by rintro ⟨k,eq⟩; unfold Base0Corte58Q12.b58 at eq; omega)
    (by unfold Base0Corte58Q12.b58; omega)
    (by unfold Base0Corte58Q12.b58; omega)
    (by unfold Base0Corte58Q12.b58; omega)
    (by unfold Base0Corte58Q12.b58; omega)
  intro hx
  have auxX := (meeting (Base0Corte58Q12.c58_0_0 j) (Base0Corte58Q12.c58_0_1 j)).mp hx
  exact (meeting (Base0Corte58Q12.c58_1_0 j) (Base0Corte58Q12.c58_1_1 j)).mp (paid auxX)

private theorem highInReserve {q n d : Nat} (entry : 687+729*q=2^(18+n)*d) :
    Base0Reserve15.Removed (Base0K1L15.a q) := by
  have high : 32768 ∣ 687+729*q := by
    refine ⟨8*2^n*d,?_⟩
    rw [entry, Nat.pow_add]
    change 262144*2^n*d = 32768*(8*2^n*d)
    rw [show (262144 : Nat)=32768*8 by decide]
    ac_rfl
  obtain ⟨j,rfl⟩ := (Base0Reserve15.reserve15_iff q).mp high
  exact ⟨j,(Base0Reserve15.aIndex j).symm⟩

theorem underOutside (rem : OutsideQ) : CleanOdd := by
  intro i odd ternary dyadic no15 no45 noQ
  rcases eligibleOrTransfer odd ternary dyadic with eligible | paid
  · by_cases direct : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i direct
    by_cases phase103 : i%128=103
    · have eq : i=CollatzResidualBase0Rank0Phase103.a (i/128) := by
        unfold CollatzResidualBase0Rank0Phase103.a
        omega
      rw [eq] at ternary ⊢
      exact transfer103 rem _ ternary
    by_cases first : Base0K1FirstCut.Retired i
    · rcases first with ⟨q,nonzero,rfl⟩
      exact transferFirst rem q nonzero
    by_cases q0 : Base0K1Q0.Removed i
    · rcases q0 with ⟨j,rfl⟩
      exact transferQ0 rem j
    by_cases q3 : Base0K1Q3.Removed i
    · rcases q3 with ⟨j,rfl⟩
      exact transferQ3 rem j
    by_cases q6 : Base0K1Q6.Removed i
    · rcases q6 with ⟨j,rfl⟩
      exact transferQ6 rem j
    by_cases q9 : Base0K1Q9.Removed i
    · rcases q9 with ⟨j,rfl⟩
      exact transferQ9 rem j
    by_cases reserve : Base0Reserve15.Removed i
    · rcases reserve with ⟨j,rfl⟩
      exact transferReserve rem j
    by_cases cut58 : Base0Corte58Q12.Removed58 i
    · rcases cut58 with ⟨j,_,rfl⟩
      exact transfer58 rem j
    refine rem i odd eligible no15 direct (noCylinder45 no45) phase103 first q0 q3 q6
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ q9 reserve cut58 ?_ ?_ ?_ ?_ noQ
    · rintro ⟨q,n,d,M,rfl,good⟩
      exact reserve (highInReserve good.2.2.1)
    · rintro ⟨q,n,d,t,h,δ,rfl,good⟩
      exact reserve (highInReserve good.1.2.2.1)
    · rintro ⟨q,n,d,t,h,δ,rfl,good⟩
      exact reserve (highInReserve good.1.2.2.1)
    · rintro ⟨q,n,d,t,h,δ,rfl,good⟩
      exact reserve (highInReserve good.1.2.2.1)
    · rintro ⟨q,n,d,t,h,δ,rfl,good⟩
      exact reserve (highInReserve good.1.2.2.1)
    · rintro ⟨q,n,d,t,h,δ,rfl,good⟩
      exact reserve (highInReserve good.1.2.2.1)
    · rintro ⟨q,n,d,t,h,δ,rfl,good⟩
      exact reserve (highInReserve good.1.2.2.1)
    · rintro (⟨j,eq⟩ | ⟨j,eq⟩)
      · exact noQ _ (eq.trans (Base0Corte58Q12.a13FromQ j))
      · exact noQ _ (eq.trans (Base0Corte58Q12.a12FromQ j))
    · rintro ⟨z,eq,_⟩
      exact noQ z eq
    · rintro ⟨j,eq⟩
      exact noQ _ (eq.trans (Base0Q12H4RPos.aIndex j))
    · rintro ⟨j,h,u,k,eq,_⟩
      exact noQ _ (eq.trans (Base0Q12H3_52.aIndex j))
  · exact paid

end Base0Q12H3Leaves
