import A2HalfAdaptive

namespace CollatzCharacterBridge.A2PairFiveHigh

open A2Header (Physical)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 160000

def pairStart (k u : Nat) : Nat := 2^(3*k+1)*u-5
def pairEnd (k u : Nat) : Nat := 2*3^(2*k)*u-5
def pairCost (k : Nat) : Nat := 5*(3^(2*k)-2^(3*k))
def originalCost (k : Nat) : Nat := 3^2*pairCost (k+1)+2^(3*(k+1))*35
def sourceCost (k : Nat) : Nat := 3^4*pairCost k+2^(3*k)*395

private theorem binary_le_ternary (k : Nat) : 2^(3*k)≤3^(2*k) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem at_end_ge (k u : Nat) : 2^(3*k+1)*u≤2*3^(2*k)*u := by
  calc
    _ = (2*2^(3*k))*u := by rw [Nat.pow_succ,Nat.mul_comm (2^(3*k)) 2]
    _ ≤ _ := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 2 (binary_le_ternary k))

/-- Exact pair book for the already certified physical pair prefix. -/
theorem pair_segment (k u : Nat) (uPos : 0<u) (large : 5<2^(3*k+1)*u) :
    Segment (pairStart k u) (pairEnd k u) (2*k) (3*k) (pairCost k) := by
  refine ⟨A2Header.pairs_physical k u uPos, ?_⟩
  have hle := binary_le_ternary k
  have hEnd := Nat.lt_of_lt_of_le large (at_end_ge k u)
  have h1 : pairStart k u+5=2^(3*k+1)*u := by unfold pairStart; omega
  have h2 : pairEnd k u+5=2*3^(2*k)*u := by unfold pairEnd; omega
  have h3 : 2^(3*k)*(2*3^(2*k)*u)=3^(2*k)*(2^(3*k+1)*u) := by
    rw [Nat.pow_succ]
    ac_rfl
  have book : 2^(3*k)*(pairEnd k u+5)=3^(2*k)*(pairStart k u+5) := by rw [h1,h2,h3]
  simp only [Nat.mul_add] at book
  unfold pairCost
  omega

private theorem edge {x y a : Nat} (hx : 0<x) (xo : x%2=1) (hy : 0<y) (yo : y%2=1)
    (ha : 0<a) (factor : 3*x+1=2^a*y) : Segment x y 1 a 1 :=
  ⟨Physical.edge hx xo hy yo ha factor,factor.symm⟩

private theorem fixed_prefix (m : Nat) :
    Segment (229+256*m) (49+54*m) 3 7 89 := by
  have a : Segment (229+256*m) (43+48*m) 1 4 1 :=
    edge (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)
  have b : Segment (43+48*m) (65+72*m) 1 1 1 :=
    edge (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)
  have c : Segment (65+72*m) (49+54*m) 1 2 1 :=
    edge (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)
  exact compose (compose a b) c

private theorem residue {S Z L : Nat} (affine : 27*S+121=32*Z)
    (divisible : 3*Z+1=8*L) : S%256=229 := by
  have modZ : Z%8=5 := by omega
  have congruence : 513*S+2299=256*(19*(Z/8)+11)+224 := by omega
  clear affine divisible modZ
  omega

private theorem phase_values (m : Nat) :
    9*(229+256*m)+40=2101+2304*m ∧
    27*(229+256*m)+121=32*(197+216*m) := ⟨by omega,by omega⟩

private theorem phase_of_factors {S Y Z R f : Nat} (relation : Y=9*S+40)
    (h5 : 3*Y+1=32*Z) (high : 3≤f) (last : 3*Z+1=2^f*R) :
    ∃ m, S=229+256*m ∧ Y=2101+2304*m ∧ Z=197+216*m := by
  have power8 : 2^f=8*2^(f-3) := by
    calc
      _ = 2^(3+(f-3)) := congrArg (2^·) (by omega)
      _ = _ := by rw [Nat.pow_add]
  have divisible : 3*Z+1=8*(2^(f-3)*R) := by rw [last,power8,Nat.mul_assoc]
  have affine : 27*S+121=32*Z := by omega
  have modS := residue affine divisible
  let m := S/256
  have hS : S=229+256*m := by
    simpa only [m,modS] using (Nat.mod_add_div S 256).symm
  have ⟨hy,hz⟩ := phase_values m
  refine ⟨m,hS,relation.trans ?_,?_⟩
  · rw [hS]; exact hy
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(32:Nat))
    exact affine.symm.trans (by rw [hS]; exact hz)

/-- The two physical exits and their four-return source tail share the
actual terminal. There is no condition on the final valuation above three. -/
theorem tail_five_high {S Y Z R f : Nat} (relation : Y=9*S+40)
    (h5 : 3*Y+1=32*Z) (high : 3≤f) (last : 3*Z+1=2^f*R)
    (ro : R%2=1) : Segment Y R 2 (5+f) 35 ∧ Segment S R 4 (5+f) 395 := by
  obtain ⟨m,rfl,rfl,rfl⟩ := phase_of_factors relation h5 high last
  clear relation
  have sync : 3*(197+216*m)+1=4*(3*(49+54*m)+1) := by omega
  have power4 : 2^f=4*2^(f-2) := by
    calc
      _ = 2^(2+(f-2)) := congrArg (2^·) (by omega)
      _ = _ := by rw [Nat.pow_add]
  have finish : 3*(49+54*m)+1=2^(f-2)*R := by
    have same : 4*(3*(49+54*m)+1)=4*(2^(f-2)*R) := by rw [←sync,last,power4,Nat.mul_assoc]
    omega
  have p : Segment (2101+2304*m) (197+216*m) 1 5 1 :=
    edge (by omega) (by omega) (by omega) (by omega) (by decide) h5
  have q : Segment (197+216*m) R 1 f 1 := edge (by omega) (by omega) (by omega) ro (by omega) last
  have d := edge (by omega) (by omega) (by omega) ro (by omega) finish
  refine ⟨compose p q, ?_⟩
  have out := compose (fixed_prefix m) d
  simpa only [show 7+(f-2)=5+f by omega] using out

/-- Compose the repeated-pair capture with the original paid history. The
strict source bound concerns the entry E and the original N. -/
theorem history_capture {N E j s B k u f : Nat}
    (history : Segment N E j s B) (large : 40<E) (height : E<8*N+35)
    (reserve : E+5=2^(3*(k+1)+1)*u) (high : 3≤f)
    (five : 3*orbit E (2*(k+1))+1=32*orbit E (2*(k+1)+1))
    (last : 3*orbit E (2*(k+1)+1)+1=2^f*orbit E (2*(k+1)+2)) :
    ∃ w R, 0<w ∧ w%2=1 ∧ w<N ∧ E=8*w+35 ∧
      Segment N R (j+(2*(k+1)+2)) (s+(3*(k+1)+(5+f)))
        (3^(2*(k+1)+2)*B+2^s*originalCost k) ∧
      Segment w R (2*k+4) (3*k+(5+f)) (sourceCost k) := by
  let w := pairStart k u
  let S := pairEnd k u
  let Y := pairEnd (k+1) u
  have pow8 : 2^(3*(k+1)+1)*u=8*(2^(3*k+1)*u) := by
    rw [show 3*(k+1)+1=(3*k+1)+3 by omega,Nat.pow_add]
    change (2^(3*k+1)*8)*u=8*(2^(3*k+1)*u)
    ac_rfl
  have reserve8 := reserve.trans pow8
  have fu : 0<u := by
    by_cases hz : u=0
    · simp only [hz,Nat.mul_zero] at reserve
      omega
    · omega
  have wbase : 5<2^(3*k+1)*u := by omega
  have eform : E=pairStart (k+1) u := by unfold pairStart; omega
  have wform : w+5=2^(3*k+1)*u := by dsimp [w,pairStart]; omega
  have align : E=8*w+35 := by omega
  have mul_even : 2^(3*k+1)*u=2*(2^(3*k)*u) := by rw [Nat.pow_succ]; ac_rfl
  have wo : w%2=1 := by omega
  have eo : E%2=1 := by omega
  have so : Segment w S (2*k) (3*k) (pairCost k) := pair_segment k u fu wbase
  have oo : Segment E Y (2*(k+1)) (3*(k+1)) (pairCost (k+1)) := by
    rw [eform]
    exact pair_segment (k+1) u fu (by omega)
  have power9 : 2*3^(2*(k+1))*u=9*(2*3^(2*k)*u) := by
    rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add]
    change 2*(3^(2*k)*9)*u=9*(2*3^(2*k)*u)
    ac_rfl
  have Sbig := Nat.lt_of_lt_of_le wbase (at_end_ge k u)
  have relation : Y=9*S+40 := by unfold Y S pairEnd; omega
  rw [A2Header.physical_endpoint oo.physical] at five
  have tlast : 3*orbit E (2*(k+1)+1)+1=2^f*orbit E (2*(k+1)+2) := last
  obtain ⟨ot,st⟩ := tail_five_high relation five high tlast (orbit_odd E eo _)
  have finalO := compose history (compose oo ot)
  have finalS := compose so st
  exact ⟨w,_,by omega,wo,by omega,align,finalO,finalS⟩

theorem closes_under_IH {N E j s B k u f : Nat}
    (history : Segment N E j s B) (large : 40<E) (height : E<8*N+35)
    (reserve : E+5=2^(3*(k+1)+1)*u) (high : 3≤f)
    (five : 3*orbit E (2*(k+1))+1=32*orbit E (2*(k+1)+1))
    (last : 3*orbit E (2*(k+1)+1)+1=2^f*orbit E (2*(k+1)+2))
    (IH : ∀ w : Nat, 0<w → w%2=1 → w<N → ∃ n, orbit w n=1) :
    ∃ n, orbit N n=1 := by
  obtain ⟨w,_,hp,ho,hw,_,original,source⟩ := history_capture history large height reserve high five last
  obtain ⟨n,hn⟩ := IH w hp ho hw
  have meet := (A2Header.physical_endpoint original.physical).trans
    (A2Header.physical_endpoint source.physical).symm
  have stay (a : Nat) : orbit 1 a=1 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      change step (orbit 1 a)=1
      rw [ih]
      change oddPart 4=1
      exact (oddPart_quadruple 1).trans (oddPart_of_odd (by decide))
  refine ⟨j+(2*(k+1)+2)+n,?_⟩
  rw [orbit_add,meet,←orbit_add,Nat.add_comm (2*k+4) n,orbit_add,hn,stay]

end CollatzCharacterBridge.A2PairFiveHigh
