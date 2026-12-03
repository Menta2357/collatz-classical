import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.CogenticTruncation

open A2Header (Physical)
open StagedCylinder (Segment)
open A2SecondSwitchWordCompiler (ValWord total cost compile_word)

/-- Every physical prefix has at least one division per return. Its
    shifted linear bound allows for the excess divisions. -/
theorem physical_bound {x y k s : Nat} (path : Physical x k s y) :
    k≤s ∧ 2^s*(y+1)≤3^k*(x+2^(s-k)) := by
  induction path with
  | refl x => simp
  | @edge x a y _ _ _ _ positive factor =>
    refine ⟨by omega,?_⟩
    have powPos : 0<2^(a-1) := Nat.pow_pos (by decide)
    have powEq : 2^a=2^(a-1)*2 := by
      rw [← Nat.pow_succ, show (a-1).succ=a by omega]
    rw [Nat.mul_add,Nat.mul_one,← factor,powEq,Nat.pow_one,Nat.mul_add]
    omega
  | @append x y z k s l t _ _ first second =>
    have clocks : k+l≤s+t := by omega
    have diff : s+t-(k+l)=(s-k)+(t-l) := by omega
    have scale : 2^s≤3^k*2^(s-k) := by
      calc
        2^s = 2^k*2^(s-k) := by rw [← Nat.pow_add,show k+(s-k)=s by omega]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
    have powPos : 0<2^(t-l) := Nat.pow_pos (by decide)
    have extra : 2^(s-k)+2^(s-k)*(2^(t-l)-1)=2^(s-k)*2^(t-l) := calc
      _ = 2^(s-k)*(1+(2^(t-l)-1)) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := congrArg (2^(s-k)*·) (by omega)
    have intermediate : 2^s*(y+2^(t-l))≤3^k*(x+2^(s-k)*2^(t-l)) := calc
      _ = 2^s*(y+1)+2^s*(2^(t-l)-1) := by rw [← Nat.mul_add]; congr 1; omega
      _ ≤ 3^k*(x+2^(s-k))+(3^k*2^(s-k))*(2^(t-l)-1) :=
        Nat.add_le_add first.2 (Nat.mul_le_mul_right _ scale)
      _ = _ := by
        rw [Nat.mul_assoc,← Nat.mul_add,Nat.add_assoc,extra]
    refine ⟨clocks,?_⟩
    rw [diff,Nat.pow_add 2,Nat.pow_add 2,Nat.pow_add 3]
    calc
      (2^s*2^t)*(z+1) = 2^s*(2^t*(z+1)) := Nat.mul_assoc _ _ _
      _ ≤ 2^s*(3^l*(y+2^(t-l))) := Nat.mul_le_mul_left _ second.2
      _ = 3^l*(2^s*(y+2^(t-l))) := by ac_rfl
      _ ≤ 3^l*(3^k*(x+2^(s-k)*2^(t-l))) := Nat.mul_le_mul_left _ intermediate
      _ = _ := by ac_rfl

private theorem onesCost (k : Nat) :
    total (List.replicate k 1)=k ∧ cost (List.replicate k 1)+2^k=3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [List.replicate_succ,List.length_replicate,total,cost,ih.1,Nat.pow_succ]
    omega

/-- Ternary divisibility supplies the exact source of a word of ones.
    The physical height bound identifies that source with the binary
    truncation of the original starting point. -/
theorem truncate {x y k s C : Nat} (path : Segment x y k s C)
    (oddY : y%2=1) (reserve : 3^k ∣ y+1) :
    let w := x/2^(s-k)
    w=2^k*((y+1)/3^k)-1 ∧ 0<w ∧ w%2=1 ∧
      Segment w y k k (3^k-2^k) := by
  let u := (y+1)/3^k
  let D := 2^(s-k)
  let w := 2^k*u-1
  have uy : 3^k*u=y+1 := Nat.mul_div_cancel' reserve
  have oddPow : 3^k%2=1 := by rw [Nat.pow_mod]; simp
  have parity := congrArg (· % 2) uy
  change (3^k*u)%2=(y+1)%2 at parity
  rw [Nat.mul_mod,oddPow,Nat.one_mul,Nat.mod_mod] at parity
  have evenU : u%2=0 := parity.trans (by omega)
  have uBound : 2≤u := by
    have nonzero : u≠0 := by intro zero; rw [zero,Nat.mul_zero] at uy; omega
    have notOne : u≠1 := by intro one; rw [one] at evenU; contradiction
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨nonzero,notOne⟩
  have powLower : 1≤2^k := Nat.pow_pos (by decide)
  have uProd : 2≤2^k*u := by
    have := Nat.mul_le_mul_right u powLower
    omega
  have wNext : w+1=2^k*u := by dsimp [w]; omega
  have wOdd : w%2=1 := by
    have evenProd : (2^k*u)%2=0 := by rw [Nat.mul_mod,evenU,Nat.mul_zero]
    omega
  have wPos : 0<w := by omega
  have dyadic : 2^s=D*2^k := by
    have clocks := (physical_bound path.physical).1
    dsimp [D]
    rw [← Nat.pow_add,show (s-k)+k=s by omega]
  have aligned : 2^s*(y+1)=3^k*(D*(w+1)) := by
    rw [dyadic,← uy,wNext]
    ac_rfl
  have ternaryPos : 0<3^k := Nat.pow_pos (by decide)
  have dPos : 0<D := Nat.pow_pos (by decide)
  have upper : D*(w+1)≤x+D := by
    have bound := (physical_bound path.physical).2
    change 2^s*(y+1)≤3^k*(x+D) at bound
    rw [aligned] at bound
    exact Nat.le_of_mul_le_mul_left bound ternaryPos
  have lower : x<D*(w+1) := by
    have pos : 0<2^s := Nat.pow_pos (by decide)
    have bound : 3^k*x<2^s*(y+1) := by
      rw [Nat.mul_add,Nat.mul_one,path.book]
      omega
    rw [aligned] at bound
    exact Nat.lt_of_mul_lt_mul_left bound
  have floorEq : x/D=w := by
    rw [Nat.mul_add,Nat.mul_one] at upper
    have le : w≤x/D := (Nat.le_div_iff_mul_le dPos).2 (by rw [Nat.mul_comm]; omega)
    have lt : x/D<w+1 := (Nat.div_lt_iff_lt_mul dPos).2 (by simpa [Nat.mul_comm] using lower)
    omega
  have onesBook := onesCost k
  have costEq : cost (List.replicate k 1)=3^k-2^k := by omega
  have affine : 2^k*(y+1)=3^k*(w+1) := by rw [← uy,wNext]; ac_rfl
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at affine
  have sourceBook : 2^k*y=3^k*w+cost (List.replicate k 1) := by omega
  have wordBook :
      2^total (List.replicate k 1)*y=3^(List.replicate k 1).length*w+
        cost (List.replicate k 1) := by simpa only [onesBook.1,List.length_replicate] using sourceBook
  have sourcePath := compile_word (List.replicate k 1) wPos wOdd (by omega) oddY
    (by intro a member; have h := List.eq_of_mem_replicate member; omega) wordBook
  change x/D=2^k*u-1 ∧ 0<x/D ∧ (x/D)%2=1 ∧ Segment (x/D) y k k (3^k-2^k)
  rw [floorEq]
  exact ⟨rfl,wPos,wOdd,by simpa only [List.length_replicate,onesBook.1,costEq] using sourcePath⟩

/-- If the physical word uses an excess division, the same source is
    strictly below its own original starting point. -/
theorem paid {x y k s C : Nat} (path : Segment x y k s C)
    (oddY : y%2=1) (reserve : 3^k ∣ y+1) (excess : k<s) :
    let w := x/2^(s-k)
    0<w ∧ w%2=1 ∧ w<x ∧ Segment x y k s C ∧ Segment w y k k (3^k-2^k) := by
  obtain ⟨_,positive,odd,sourcePath⟩ := truncate path oddY reserve
  have hx : 0<x := by have := Nat.div_le_self x (2^(s-k)); omega
  have power : 2≤2^(s-k) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤s-k)
  exact ⟨positive,odd,Nat.div_lt_self hx (by omega),path,sourcePath⟩

/-- The strict price is measured against the original seed, even when
    the suffix starts above it. -/
theorem price_iff (N x k s : Nat) : x/2^(s-k)<N ↔ x<2^(s-k)*N := by
  have pos : 0<2^(s-k) := Nat.pow_pos (by decide)
  simpa only [Nat.mul_comm] using
    (Nat.div_lt_iff_lt_mul (x := x) (y := N) pos)

theorem paid_with_history {N x y j q B k s C : Nat}
    (history : Segment N x j q B) (path : Segment x y k s C)
    (oddY : y%2=1) (reserve : 3^k ∣ y+1) (price : x<2^(s-k)*N) :
    let w := x/2^(s-k)
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N y (j+k) (q+s) (3^k*B+2^q*C) ∧ Segment w y k k (3^k-2^k) ∧
      orbit N (j+k)=orbit w k := by
  obtain ⟨_,positive,odd,sourcePath⟩ := truncate path oddY reserve
  have original := StagedCylinder.compose history path
  exact ⟨positive,odd,(price_iff N x k s).2 price,original,sourcePath,
    (A2Header.physical_endpoint original.physical).trans
      (A2Header.physical_endpoint sourcePath.physical).symm⟩

end CollatzCharacterBridge.CogenticTruncation
