import OddCRT
namespace Incoming
open TerrasClock (orbit oddCount orbit_add oddCount_add)
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 16384

theorem late {z r t v : Nat} (high : 3≤r) (mod : 2^r%9=1) (run : z+1=2^r*t)
    (tail : 3^r*t=1+2^r*v) :
    0<orbit z (r+r) ∧ orbit z (r+r)<z ∧ Win z (r+r) 0 1 := by
  have rp : 0<r := by omega
  have peak := MCMinimum.oddRun r z t run
  have turn : orbit z r=2^r*v := by omega
  have endpt : orbit z (r+r)=v := by rw [orbit_add,turn,(MCMinimum.pad _ _).1]
  have count : oddCount z (r+r)=r := by
    rw [oddCount_add,MCycle.allOdd run _ (Nat.le_refl _),turn,(MCMinimum.pad _ _).2,Nat.add_zero]
  have h3 : 3 ∣ 3^r*t := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 rp) _
  rw [tail] at h3
  have v3 := Nat.mod_eq_zero_of_dvd h3
  rw [Nat.add_mod,Nat.mul_mod,show 2^r%3=1 by omega,Nat.one_mul] at v3
  have diff : 3^r<2^(r+r) := by
    rw [Nat.pow_add,←Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have tp : 0<t := by
    by_cases zero : t=0
    · rw [zero,Nat.mul_zero] at tail;omega
    omega
  have lt : v<z := by
    have gap : ∀ a : Nat, 3^(a+3)+2^(a+3) ≤ 2^((a+3)+(a+3)) := by
      intro a
      induction a with
      | zero => decide
      | succ a ih =>
        rw [show a+1+3=a+3+1 by omega, show a+3+1+(a+3+1)=a+3+(a+3)+2 by omega,
          Nat.pow_add 2 (a+3+(a+3)),Nat.pow_succ 3 (a+3),Nat.pow_succ 2 (a+3)]
        omega
    have le := Nat.mul_le_mul_right t (gap (r-3))
    rw [show r-3+3=r by omega,Nat.add_mul,tail,Nat.pow_add,Nat.mul_assoc] at le
    have gt := Nat.le_mul_of_pos_right (2^r) tp
    have est : 2^r*(v+1)<2^r*(2^r*t) := by
      rw [Nat.mul_add _ v,Nat.mul_one]
      omega
    have := Nat.lt_of_mul_lt_mul_left est
    omega
  refine ⟨by omega,by omega,by decide,?_,?_⟩
  · rw [endpt,Nat.pow_zero,Nat.one_mul,Nat.pow_one]
    omega
  · rw [count]
    omega

theorem label {a : Nat} (h : MCycle.survive a) : ∃ c, Initial c ∧ a%9+1=c := by
  refine ⟨a%9+1,?_,rfl⟩
  unfold Initial
  unfold MCycle.survive at h
  omega

/-- All shifts and all depths d, not just a bounded test set. These are
    local examples, with a genuine later drop, not component minima. -/
theorem arbitraryPrefix {a : Nat} (ha : MCycle.survive a) (cut : Nat) :
    ∃ r z, cut≤r ∧ MCycle.B≤z ∧ z%36=a%36 ∧ z%16=15 ∧
      (∀ j, j≤r → oddCount z j=j) ∧ Prefix z r ∧
      0<orbit z (r+r) ∧ orbit z (r+r)<z ∧ Win z (r+r) 0 1 := by
  let r := 6*(cut+171)
  have high : 1022≤r := by unfold r;omega
  have mod : 2^r%9=1 := sixEven _
  obtain ⟨c,init,e⟩ := label ha
  obtain ⟨t,v,tp,res,sz,turn,ok⟩ := chooseTail (by omega : 0<r) mod init
  have big := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) high)
    (Nat.le_mul_of_pos_right (2^r) tp)
  let z := 2^r*t-1
  have run : z+1=2^r*t := by unfold z;omega
  have low : 16 ∣ z+1 := by
    rw [run]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 4≤r)) t
  have rem : (z+1)%9=c := by
    rw [run,Nat.mul_mod,mod,res,Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨r,z,by unfold r;omega,by unfold MCycle.B;omega,?_,by omega,
    MCycle.allOdd run,fullPrefix run sz ok,late (by omega) mod run turn⟩
  unfold MCycle.survive at ha
  omega
end Incoming
