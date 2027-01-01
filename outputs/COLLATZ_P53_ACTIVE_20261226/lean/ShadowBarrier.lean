import SignatureChain
namespace ShadowBarrier
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def RealPoint (K w : Nat) := w < 2^K ∧ ∃ v : Nat, m w+8=9*(2^K*v)

theorem liftOdd (A D K : Nat) (odd : D%2=1) :
    ∃ w v : Nat, w<2^K ∧ A+D*w=2^K*v := by
  induction K with
  | zero => exact ⟨0,A,by decide,by simp⟩
  | succ K ih =>
    obtain ⟨w,v,hw,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨w,v/2,by omega,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨w+2^K,(v+D)/2,by omega,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.mul_comm D (2^K)]

theorem existsPoint (K : Nat) : ∃ w, RealPoint K w := by
  obtain ⟨w,v,hw,hv⟩ := liftOdd 1814953429575787426211297 2153693963075557766310747 K (by decide)
  exact ⟨w,hw,v,by unfold m; omega⟩

theorem cancelOdd {D x : Nat} (odd : D%2=1) (k : Nat) (h : 2^k ∣ D*x) : 2^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨v,hv⟩ := h
    rw [Nat.pow_succ',Nat.mul_assoc] at hv
    have e : x%2=0 := by
      have hh : D*x%2=0 := by omega
      rw [Nat.mul_mod,odd] at hh
      omega
    let y := x/2
    have hy : x=2*y := by unfold y; omega
    rw [hy,show D*(2*y)=2*(D*y) by ac_rfl] at hv
    obtain ⟨u,hu⟩ := ih (x:=y) ⟨v,by omega⟩
    exact ⟨u,by rw [Nat.pow_succ',Nat.mul_assoc,← hu,← hy]⟩

theorem ordered {K w z : Nat} (hw : RealPoint K w) (hz : RealPoint K z) (le : w≤z) : w=z := by
  obtain ⟨_,u,hu⟩ := hw
  obtain ⟨lt,v,hv⟩ := hz
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le le
  have div : 2^K ∣ 19383245667680019896796723*x := by
    refine ⟨9*v-9*u,?_⟩
    rw [Nat.mul_sub,show 2^K*(9*v)=9*(2^K*v) by ac_rfl,
      show 2^K*(9*u)=9*(2^K*u) by ac_rfl]
    unfold m at hu hv
    omega
  have dx := cancelOdd (by decide) K div
  by_cases e : x=0
  · omega
  · have := Nat.le_of_dvd (show 0<x by omega) dx
    omega

theorem unique {K w z : Nat} (hw : RealPoint K w) (hz : RealPoint K z) : w=z := by
  rcases Nat.le_total w z with h|h
  · exact ordered hw hz h
  · exact (ordered hz hw h).symm

theorem forceZero {K w H B : Nat} (hk : 60≤K) (p : RealPoint K w) (h : m w=1+4^H*B) : H=0 := by
  obtain ⟨_,v,e⟩ := p
  cases K with
  | zero => omega
  | succ K =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    cases H with
    | zero => rfl
    | succ H => rw [Nat.pow_succ',Nat.mul_assoc] at h;omega

theorem budget {K w x k t : Nat} (p : RealPoint K w) (ht : 0<t)
    (e : m w=x+2^k*(9*t)) : k<K+82 := by
  have le := Nat.mul_le_mul_left (2^k) (show 9≤9*t by omega)
  have hw := p.1
  have h : 2^k < 2^(K+82) := by
    rw [Nat.pow_add]
    unfold m at e
    omega
  exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_lt h (Nat.pow_le_pow_right (by decide) bad))

theorem oddRun {x u : Nat} (n : Nat) (e : x+1=2^n*u) :
    orbit x n+1=3^n*u := by
  induction n generalizing x u with
  | zero => simpa [orbit] using e
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    rw [Nat.add_comm n 1,orbit_add]
    have h : orbit x 1+1=2^n*(3*u) := by
      simp only [orbit,shortcut,if_pos (show x%2=1 by omega)]
      rw [show 2^n*(3*u)=3*(2^n*u) by ac_rfl]
      omega
    rw [ih h,Nat.add_comm 1 n,Nat.pow_succ,Nat.mul_assoc]

theorem endpoint {x n v : Nat} (e : x+8=9*(2^(n+3)*v)) :
    orbit x (n+3)+1=3^n*(9*v) := by
  rw [Nat.add_comm n 3,orbit_add]
  apply oddRun
  rw [Nat.pow_add,show 9*(2^n*2^3*v)=8*(2^n*(9*v)) by rw [show (2:Nat)^3=8 by decide];ac_rfl] at e
  have a0 : x%2≠1 := by omega
  have a1 : x/2%2≠1 := by omega
  have a2 : x/2/2%2≠1 := by omega
  simp only [orbit,shortcut,if_neg a0,if_neg a1,if_neg a2]
  omega

theorem smallOrbit {x : Nat} (hx : x≤2) (n : Nat) : orbit x n≤2 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [orbit_add]
    simp only [orbit,shortcut]
    split <;> omega

theorem halves (x n : Nat) : x≤2^n*orbit x n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have step : orbit x n≤2*orbit (orbit x n) 1 := by
      simp only [orbit,shortcut]
      split <;> omega
    rw [orbit_add,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ step)

theorem noHit {K w x k t : Nat} (hk : 60≤K) (p : RealPoint K w)
    (low : 12≤k) (ht : 0<t) (e : m w=x+2^k*(9*t)) :
    ∀ l≤k, orbit x l≠1 := by
  have cap := budget p ht e
  let N := min K k
  have nK : N≤K := Nat.min_le_left _ _
  have nk : N≤k := Nat.min_le_right _ _
  have lo : 12≤N := by unfold N;omega
  obtain ⟨_,v,hv⟩ := p
  have mult : 2^N*9 ∣ x+8 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le nK
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le nk
    refine ⟨2^a*v-2^b*t,?_⟩
    rw [Nat.mul_sub,show 2^N*9*(2^a*v)=9*(2^K*v) by rw [ha,Nat.pow_add];ac_rfl,
        show 2^N*9*(2^b*t)=2^k*(9*t) by rw [hb,Nat.pow_add];ac_rfl]
    omega
  obtain ⟨u,hu⟩ := mult
  have pos : 0<u := by
    by_cases hz : u=0
    · rw [hz,Nat.mul_zero] at hu;omega
    · omega
  let n := N-3
  have en : N=n+3 := by unfold n;omega
  have hit : orbit x N+1=3^n*(9*u) := by
    rw [en]
    apply endpoint
    rw [← en,hu]
    ac_rfl
  have large : 2^(k-N)*2<orbit x N := by
    have lower := Nat.mul_le_mul_left (3^n) (show 9≤9*u by omega)
    by_cases le : k≤K
    · have eq : k-N=0 := by unfold N;omega
      rw [eq]
      have hp : 0<3^n := Nat.pow_pos (by decide)
      omega
    · have up : 2^(k-N)≤2^82 := Nat.pow_le_pow_right (by decide) (by unfold N;omega)
      have down : 3^57≤3^n := Nat.pow_le_pow_right (by decide) (by unfold n N;omega)
      omega
  intro l hl bad
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  have small : orbit x k≤2 := by rw [hj,orbit_add,bad]; exact smallOrbit (by decide) _
  have big := halves (orbit x N) (k-N)
  rw [← orbit_add,Nat.add_sub_of_le nk] at big
  exact Nat.not_le_of_lt large (Nat.le_trans big (Nat.mul_le_mul_left _ small))

theorem barrier {K w : Nat} (hk : 60≤K) (p : RealPoint K w) :
    LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
    ∀ H B r k t, ShadowSignature.Data w H B r k t → 12≤k → 0<t →
      H=0 ∧ k<K+82 ∧ ∀ l≤k, orbit (1+9*r) l≠1 := by
  have f := Rest28Mixed.fresh w
  refine ⟨f.1,f.2,?_⟩
  rintro H B r k t ⟨hm,hy⟩ low ht
  have h := forceZero hk p hm
  subst H
  simp only [Nat.pow_zero,Nat.one_mul] at hm hy
  have eq := hm.trans hy
  unfold ShadowSignature.y at eq
  exact ⟨rfl,budget p ht eq,noHit hk p low ht eq⟩

theorem unbounded (b : Nat) : ∃ K w, 60≤K ∧ b<w ∧ RealPoint K w := by
  let K := 60+m b+8
  obtain ⟨w,p⟩ := existsPoint K
  refine ⟨K,w,by unfold K;omega,?_,p⟩
  obtain ⟨v,hv⟩ := p.2
  have pos : 0<v := by
    by_cases hz : v=0
    · rw [hz,Nat.mul_zero] at hv;omega
    · omega
  have lt : K<2^K := Nat.lt_two_pow_self
  have le := Nat.mul_le_mul_left (2^K) (show 1≤v from pos)
  have bigger : m b<m w := by unfold K at lt le hv;omega
  unfold m at bigger
  omega
-- Explicit padding and precision hypotheses, never inferred from an existential transfer.
theorem blocksEntry {K w H B r k t l R f pads : Nat}
    (hk : 60≤K) (p : RealPoint K w) (data : ShadowSignature.Data w H B r k t)
    (low : 12≤k) (ht : 0<t) (clocks : R+f=l+2*pads) (precision : R+f≤k) :
    orbit (1+9*r) l≠1 := by
  obtain ⟨_,_,miss⟩ := (barrier hk p).2.2 H B r k t data low ht
  exact miss l (by omega)
end ShadowBarrier
