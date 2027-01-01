import TailWallCommon27High30
import NexoRegionBridge
namespace WallWeightedRegionStepsV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def budget (N outer : Nat) : Prop := 8*2^36*(N+1)<newRank outer
def AllLower (outer : Nat) : Prop := ∀ n,newRank n<newRank outer→Transfer n

theorem halve (x : Nat) : Converges (2*x) ↔ Converges x := by
  have E := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) x
  dsimp only [Prog.at] at E
  simp only [Nat.zero_add,Nat.one_mul] at E
  have H := (converges_shift (2*x) 1).symm
  rwa [E] at H

theorem oddStep (x : Nat) : Converges (2*x+1) ↔ Converges (3*x+2) := by
  have E := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) x
  dsimp only [Prog.at] at E
  have H := (converges_shift (2*x+1) 1).symm
  rw [show 2*x+1=1+2*x by omega,E,show 2+3*x=3*x+2 by omega] at H
  rw [show 1+2*x=2*x+1 by omega] at H
  exact H

theorem smallPrice (N outer i : Nat) (B : budget N outer) (hi : i<4*(N+1)) :
    newRank i<newRank outer := by
  have W : newRank i≤2^36*(2*i+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound i)
  have L := Nat.mul_le_mul_left (2^36) (show 2*i+1≤8*(N+1) by omega)
  rw [←Nat.mul_assoc,show (2:Nat)^36*8=8*2^36 by decide] at L
  exact Nat.lt_of_le_of_lt (Nat.le_trans W L) B

theorem evenPrice (N outer i : Nat) (B : budget N outer)
    (he : i%2=0) (hi : 2*i+1≤342*(N+1)) : newRank i<newRank outer := by
  have W := TailWallMod3GapR0.rawEven i he
  have L := Nat.mul_le_mul_right (N+1) (show 342≤8*2^36 by decide)
  exact Nat.lt_of_le_of_lt (Nat.le_trans W (Nat.le_trans hi L)) B

private theorem ratio (a : Nat) (h : a≤12) : 3^a≤130*2^a := by
  let k := 12-a
  have E : 12=a+k := by unfold k;omega
  have p := Nat.pow_le_pow_left (by decide : 2≤3) k
  have C : 3^12≤130*2^12 := by decide
  rw [E,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc] at C
  have L := Nat.le_trans (Nat.mul_le_mul_left (3^a) p) C
  exact Nat.le_of_mul_le_mul_right L (Nat.pow_pos (by decide))

theorem short (N outer n r d : Nat) (B : budget N outer) (all : AllLower outer)
    (hn : n≤N) (ph : n%4=3) (hd : 0<d) (od : d%2=1)
    (e : n+1=2^(r+1)*d) (hr : r+1≤12) (previous : Converges (n-1)) : Converges n := by
  have ep : n+1=2*(2^r*d) := by rw [e,Nat.pow_succ];ac_rfl
  have rp : 0<r := by
    by_cases h : r=0
    · simp [h] at ep
      omega
    · omega
  let x := 2^r*d-1
  have ex : n=2*x+1 := by unfold x;omega
  have prevEq : n-1=2*x := by omega
  have cx : Converges x := (halve x).mp (by rwa [←prevEq])
  rw [ex]
  apply (oddStep x).mpr
  let U := 3^r*d
  have odd : U%2=1 := by unfold U;rw [Nat.mul_mod,od,Nat.pow_mod];simp
  have m3 : U%3=0 := by
    obtain ⟨z,hz⟩ : ∃ z,r=z+1 := ⟨r-1,by omega⟩
    unfold U
    rw [hz,Nat.pow_succ,show 3^z*3*d=3*(3^z*d) by ac_rfl]
    omega
  let q := U/4
  have cases : U%4=3 ∨ U%4=1 := by omega
  rcases cases with H|H
  · have eq : U=4*q+3 := by unfold q;omega
    obtain ⟨L,R⟩ := TailTerminalPlusTwo.direct r d q hd eq
    change orbit x (r+2)=3*q+2 at L
    change orbit (3*x+2) (r+2)=3*q+2 at R
    have hc := (converges_shift x (r+2)).mpr cx
    rw [L] at hc
    exact (converges_shift (3*x+2) (r+2)).mp (by rwa [R])
  · have eq : U=4*q+1 := by unfold q;omega
    let i := q/3
    have qi : q=3*i+2 := by unfold i;omega
    have C : 36*i+27=3^(r+1)*d := by
      rw [Nat.pow_succ,show 3^r*3*d=3*(3^r*d) by ac_rfl]
      change 36*i+27=3*U
      omega
    have L := Nat.mul_le_mul_right d (ratio (r+1) hr)
    rw [Nat.mul_assoc,←e,←C] at L
    have hi : i<4*(N+1) := by omega
    have pay := all i (smallPrice N outer i B hi)
    obtain ⟨A,B'⟩ := TailTerminalPlusTwo.ret r d q hd eq
    change orbit x (r+2)=q at A
    change orbit (3*x+2) (r+2)=9*q+2 at B'
    have hc := (converges_shift x (r+2)).mpr cx
    rw [A,qi] at hc
    have hy := pay hc
    change Converges (27*i+20) at hy
    apply (converges_shift (3*x+2) (r+2)).mp
    rw [B',qi,show 9*(3*i+2)+2=27*i+20 by omega]
    exact hy

theorem bridge (N outer u k : Nat) (B : budget N outer) (all : AllLower outer)
    (hu : u≤2*N+1) (phase : u%3=1) (hk : 0<k)
    (shape : u+1=8192*k) (source : Converges (512*k-1)) : Converges u := by
  let t := (256*(u+1)-116)/3
  have label : 3*t+116=256*(u+1) := by unfold t;omega
  have he : t%2=0 := by omega
  have size : 2*t+1≤342*(N+1) := by omega
  have pay := all t (evenPrice N outer t B he size)
  have xEq : 3*t+2=2^21*k-114 := by omega
  obtain ⟨main,aux⟩ := CollatzCharacterBridge.NexoRegionBridge.meeting_books hk
  have reached := (converges_shift (512*k-1) 9).mpr source
  rw [aux.1,←main.1,←xEq] at reached
  have hx : Converges (3*t+2) := (converges_shift (3*t+2) 21).mp reached
  have hy := pay hx
  have ⟨original,partner⟩ := CollatzCharacterBridge.NexoRegionBridge.right_books hk shape label
  change Converges (27*t+20) at hy
  have back := (converges_shift (27*t+20) 10).mpr hy
  have J : orbit (27*t+20) 10=18432*k-1 := partner.1
  rw [J,←original.1] at back
  exact (converges_shift u 2).mp back

theorem evenLift (N outer n : Nat) (B : budget N outer) (all : AllLower outer)
    (hn : n≤N) (phase : n%4=3) (three : n%3=0)
    (next : Converges (2*n+1)) : Converges n := by
  let t := 4*n/3
  have integral : 3*t=4*n := by unfold t;omega
  have he : t%2=0 := by omega
  have size : 2*t+1≤342*(N+1) := by omega
  have source : 3*t+2=2*(2*n+1) := by omega
  have hX : Converges (3*t+2) := by rw [source]; exact (halve _).mpr next
  have hY := all t (evenPrice N outer t B he size) hX
  change Converges (27*t+20) at hY
  let v := n/4
  have E : n=3+4*v := by unfold v;omega
  have H := meet_sound ⟨3,4⟩ 2 ⟨8,9⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at H
  rw [←E] at H
  have target : 27*t+20=16*(8+9*v) := by omega
  rw [target] at hY
  have J := meet_sound ⟨0,16⟩ 4 ⟨0,1⟩ 0 (by decide +kernel) (8+9*v)
  dsimp only [Prog.at] at J
  simp only [Nat.zero_add,Nat.one_mul] at J
  have hc := (converges_shift (16*(8+9*v)) 4).mpr hY
  rw [J,←H] at hc
  exact (converges_shift n 2).mp hc
end WallWeightedRegionStepsV2
