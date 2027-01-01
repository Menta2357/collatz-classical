import IncomingBase

namespace Incoming
open TerrasClock (orbit oddCount shortcut)
open MCycle (Excess)
set_option maxHeartbeats 2400000

def FirstShape (z j l : Nat) : Prop :=
  j=0 ∨
    (2≤j ∧ orbit z (j-2)%2=0 ∧ orbit z (j-1)%2=0 ∧ l=0) ∨
    (0<j ∧ orbit z (j-1)%2=1 ∧ 0<l ∧ l%2=0)

theorem oddStart {z : Nat} (ex : Excess z) : z%2=1 := by
  by_cases odd : z%2=1
  · exact odd
  have h := ex 1 (by decide)
  rw [oddCount,show orbit z 0=z from rfl,if_neg odd] at h
  change 2 < 1 at h;omega

theorem before {z : Nat} (ex : Excess z) (n : Nat) : 2^n≤3^oddCount z n := by
  cases n with
  | zero => exact Nat.le_refl 1
  | succ k => exact Nat.le_of_lt (ex _ (by omega))

theorem stepOdd {z n d : Nat} (odd : orbit z n%2=1) (ex : Excess z)
    (w : Win z (n+1) 0 d) : Win z n 0 (d-1) := by
  obtain ⟨pos,dv,lt⟩ := w
  rw [Nat.add_zero,oddCount,if_pos odd,Nat.pow_succ 3,Nat.pow_succ 2 n] at lt
  have high : 1<d := by
    by_cases small : d=1
    · have h := before ex n
      rw [small] at lt
      omega
    omega
  have eq := TerrasClock.shortcut_odd odd
  rw [orbit,Nat.pow_zero,Nat.one_mul] at dv
  have back : 2*(shortcut (orbit z n)+1)=3*(orbit z n+1) := by omega
  have divis := Nat.dvd_mul_left_of_dvd dv 2
  rw [back,show d=d-1+1 by omega,Nat.pow_succ'] at divis
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.pow_zero,Nat.one_mul]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) divis
  · rw [show d=d-1+1 by omega,Nat.pow_succ 2 (d-1),Nat.pow_succ 3 (d-1),
        Nat.mul_mul_mul_comm (2^(d-1)),Nat.mul_mul_mul_comm (2^n)] at lt
    rw [Nat.add_zero]
    omega

theorem stepEven {z n d l : Nat} (even : orbit z n%2=0)
    (w : Win z (n+1) (l+1) d) : Win z n l d := by
  obtain ⟨pos,dv,lt⟩ := w
  have back : 2*orbit z (n+1)=orbit z n := by
    rw [orbit]; unfold shortcut; rw [if_neg (by omega)];omega
  rw [Nat.pow_succ,Nat.mul_assoc,back] at dv
  rw [oddCount,if_neg (by omega),Nat.add_zero,←Nat.add_assoc,Nat.pow_succ,
      Nat.pow_succ 2 n,Nat.mul_right_comm (2^(d+l)),Nat.mul_right_comm (2^n)] at lt
  exact ⟨pos,dv,by simp only [Nat.add_zero] at lt;omega⟩

theorem firstShape {z j l d : Nat} (ex : Excess z) (w : Win z j l d)
    (first : ∀ i, i<j → ∀ u v, ¬Win z i u v) : FirstShape z j l := by
  cases j with
  | zero => exact Or.inl rfl
  | succ n =>
    have dvd : 3 ∣ 2^l*orbit z (n+1)+1 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 3 w.1) w.2.1
    by_cases odd : orbit z n%2=1
    · have lp : 0<l := by
        cases l with
        | zero => exact False.elim (first n (by omega) 0 _ (stepOdd odd ex w))
        | succ k => omega
      refine Or.inr (Or.inr ⟨by omega,by simpa using odd,lp,?_⟩)
      have mod : orbit z (n+1)%3=2 := by
        rw [orbit]; have := TerrasClock.shortcut_odd odd; omega
      have eq := Nat.mod_eq_zero_of_dvd dvd
      have dbl : 2^l%3=2^(l%2)%3 := by
        conv => lhs; rw [←Nat.mod_add_div l 2,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,
          Nat.pow_mod (2^2),show 2^2%3=1 by decide,Nat.one_pow]
        simp
      rw [Nat.add_mod,Nat.mul_mod,mod,dbl] at eq
      by_cases even : l%2=0
      · exact even
      rw [show l%2=1 by omega] at eq
      omega
    · have even : orbit z n%2=0 := by omega
      have lz : l=0 := by
        cases l with
        | zero => rfl
        | succ k => exact False.elim (first n (by omega) k _ (stepEven even w))
      have np : 0<n := by
        cases n with
        | zero => exact False.elim (by have := oddStart ex; change z%2=0 at even;omega)
        | succ k => omega
      refine Or.inr (Or.inl ⟨by omega,?_,by simpa using even,lz⟩)
      have back : 2*orbit z (n+1)=orbit z n := by
        rw [orbit]; unfold shortcut; rw [if_neg odd];omega
      rw [lz,Nat.pow_zero,Nat.one_mul] at dvd
      have one : orbit z n%3=1 := by omega
      cases n with
      | zero => omega
      | succ k =>
        rw [show k+1+1-2=k by omega]
        by_cases lo : orbit z k%2=1
        · rw [orbit] at one
          have := TerrasClock.shortcut_odd lo
          omega
        omega

theorem reduceWin {z j l d : Nat} (ex : Excess z) (win : Win z j l d) :
    ∃ k u v, k≤j ∧ FirstShape z k u ∧ Win z k u v := by
  induction j using Nat.strongRecOn generalizing l d with
  | ind j ih =>
    by_cases earlier : ∃ k u v, k<j ∧ Win z k u v
    · obtain ⟨k,u,v,lt,w⟩ := earlier
      obtain ⟨s,a,b,le,x,y⟩ := ih k lt w
      exact ⟨s,a,b,by omega,x,y⟩
    exact ⟨j,l,d,Nat.le_refl _,firstShape ex win (fun i lt u v w => earlier ⟨i,u,v,lt,w⟩),win⟩

end Incoming
