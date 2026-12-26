import WallWeightedRegionTrim3Steps
namespace WallWeightedRegionTrim3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open WallWeightedRegionTrim3Pay (budget AllLower)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem bounded (N outer : Nat) (B : budget N outer) (all : AllLower outer) :
    ∀ n : Nat, 0<n→n≤N→Converges n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro positive bound
    have earlier : ∀ m<n,0<m→Converges m := fun m lt pos => ih m lt pos (by omega)
    by_cases one : n=1
    · subst n
      exact ⟨0,rfl⟩
    by_cases even : n%2=0
    · rw [show n=2*(n/2) by omega]
      exact (WallWeightedRegionStepsV2.halve _).mpr (earlier _ (by omega) (by omega))
    by_cases ph1 : n%4=1
    · let v := n/4
      have e : n=1+4*v := by unfold v;omega
      have L := meet_sound ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) v
      dsimp only [Prog.at] at L
      have hx := earlier (1+3*v) (by omega) (by omega)
      apply (converges_shift n 2).mp
      rwa [e,L]
    have ph : n%4=3 := by omega
    by_cases m3 : n%3=2
    · let m := (2*n-1)/3
      have eq : 3*m+1=2*n := by unfold m;omega
      have odd : m%2=1 := by omega
      let v := m/2
      have ex : m=2*v+1 := by unfold v;omega
      have E : 3*v+2=n := by omega
      have h := earlier m (by omega) (by omega)
      rw [ex] at h
      rw [←E]
      exact (WallWeightedRegionStepsV2.oddStep v).mp h
    obtain ⟨a,d,hd,od,eq⟩ := TailTerminalReverseTwoRouter.factor2 (n+1) (by omega)
    by_cases low : a≤12
    · have ap : 0<a := by
        by_cases zz : a=0
        · rw [zz,Nat.pow_zero,Nat.one_mul] at eq
          omega
        · omega
      obtain ⟨r,h⟩ : ∃ r,a=r+1 := ⟨a-1,by omega⟩
      rw [h] at eq
      exact WallWeightedRegionTrim3Steps.short N outer n r d B all bound ph hd od eq (by omega)
        (earlier (n-1) (by omega) (by omega))
    · have high : 13≤a := by omega
      let k := 2^(a-13)*d
      have shape : n+1=8192*k := by
        unfold k
        rw [eq,show (2:Nat)^a=2^13*2^(a-13) by rw [←Nat.pow_add]; congr 1;omega,Nat.mul_assoc]
      have kp : 0<k := by omega
      by_cases phase : n%3=1
      · exact WallWeightedRegionTrim3Steps.bridge N outer n k B all (by omega) phase kp shape
          (earlier (512*k-1) (by omega) (by omega))
      · have zero : n%3=0 := by omega
        apply WallWeightedRegionTrim3Steps.evenLift N outer n B all bound ph zero
        exact WallWeightedRegionTrim3Steps.bridge N outer (2*n+1) (2*k) B all (by omega)
          (by omega) (by omega) (by omega) (earlier (512*(2*k)-1) (by omega) (by omega))
end WallWeightedRegionTrim3
