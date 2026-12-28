import Q19Exact
namespace Positive2Admit
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
def dyad : Nat := 2^20
def center (k : Bool) : Nat := if k then 187 else 135
def base (k : Bool) : Nat := center k
def tri (k : Bool) : Nat := if k then 25 else 0
def Guard (k : Bool) (a d : Nat) : Prop :=
  a%dyad=base k ∧ a%27=tri k ∧ dyad ∣ d ∧ 27 ∣ d
def good (k : Bool) (p : Nat × Nat) : Prop :=
  (∃ u : Nat, u≤20 ∧ 2^u ∣ p.1 ∧ base k%(2^u) ≠ p.2%(2^u)) ∨
  (3 ∣ p.1 ∧ tri k%3≠p.2%3) ∨ (27 ∣ p.1 ∧ tri k≠p.2%27)
def test (k : Bool) (p : Nat × Nat) : Bool :=
  (List.range 21).any (fun u => decide (2^u ∣ p.1 ∧ base k%(2^u) ≠ p.2%(2^u))) ||
  decide ((3 ∣ p.1 ∧ tri k%3≠p.2%3) ∨ (27 ∣ p.1 ∧ tri k≠p.2%27))
theorem testSound {k : Bool} {p : Nat × Nat} (h : test k p = true) : good k p := by
  simp only [test,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,List.mem_range] at h
  rcases h with ⟨u,hu,hd,hne⟩|h
  · exact Or.inl ⟨u,by omega,hd,hne⟩
  · exact Or.inr h
theorem reduce {a d k m r : Nat} (hd : k ∣ d) (hm : k ∣ m) (h : a%k ≠ r%k) :
    a % Nat.gcd d m ≠ r % Nat.gcd d m := by
  intro e
  have ee := congrArg (fun x : Nat => x%k) e
  change a % Nat.gcd d m % k = r % Nat.gcd d m % k at ee
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_gcd hd hm),Nat.mod_mod_of_dvd _ (Nat.dvd_gcd hd hm)] at ee
  exact h ee
theorem avoidTest {k : Bool} {a d : Nat} (h : Guard k a d) (p : Nat × Nat) (hp : test k p=true) :
    a%Nat.gcd d p.1 ≠ p.2%Nat.gcd d p.1 := by
  obtain ⟨ha,h27,hd,hD⟩ := h
  rcases testSound hp with ⟨u,hu,hm,hne⟩|⟨hm,hne⟩|⟨hm,hne⟩
  · have hdiv : 2^u ∣ dyad := Nat.pow_dvd_pow 2 hu
    apply reduce (Nat.dvd_trans hdiv hd) hm
    rw [←Nat.mod_mod_of_dvd a hdiv,ha]
    exact hne
  · apply reduce (Nat.dvd_trans (show 3∣27 by decide) hD) hm
    rw [←Nat.mod_mod_of_dvd a (show 3∣27 by decide),h27]
    exact hne
  · apply reduce hD hm
    rw [h27]
    exact hne
theorem avoidPair {k : Bool} {a d m r : Nat} (h : Guard k a d) (hp : test k (m,r)=true) :
    a % Nat.gcd d m ≠ r % Nat.gcd d m := avoidTest h (m,r) hp
theorem allMasks (k : Bool) : GapSeven205Compose.masks.all (test k) = true := by cases k <;> decide +kernel
theorem oldMasks (k : Bool) : PortNightSeparation.oldRows.all (fun z => test k (z.2,z.1)) = true := by cases k <;> decide +kernel
theorem sepMasks (k : Bool) : Q19Exact.rows.all (fun z => test k (z.2,z.1)) = true := by cases k <;> decide +kernel
theorem gateMasks (k : Bool) : JointGate92V7Last22Guard.gateRows.all (fun z => test k (z.2,z.1)) = true := by cases k <;> decide +kernel
theorem weightMasks (k : Bool) : P53Balance.weights522.all (fun z => test k (z.m,z.r)) = true := by cases k <;> decide +kernel
theorem flex {k : Bool} {a d : Nat} (h : Guard k a d) (pos : 0<a) : GapSkewFast103.AffineFlex a d := by
  unfold GapSkewFast103.AffineFlex
  refine ⟨pos,?_⟩
  repeat' apply And.intro
  all_goals exact avoidPair h (by cases k <;> decide +kernel)
theorem off {k : Bool} {p : Phase85Unweighted.Prog} (h : Guard k p.a p.d) : Q19Exact.off p := by
  unfold Q19Exact.off Q19Exact.neq
  repeat' apply And.intro
  all_goals exact avoidPair h (by cases k <;> decide +kernel)
theorem checkLeaf {k : Bool} {p : Phase85Unweighted.Prog} (h : Guard k p.a p.d) (pos : 0<p.a) :
    Q19Exact.checkLeaf p := by
  unfold Q19Exact.checkLeaf
  refine ⟨flex h pos,?_,avoidPair h (by cases k <;> decide +kernel),off h,?_,avoidPair h (by cases k <;> decide +kernel)⟩
  · apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (avoidTest h z (List.all_eq_true.mp (allMasks k) z hz))
  · unfold Mask167.clean
    apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (Or.inl (avoidTest h (z.2,z.1) (List.all_eq_true.mp (oldMasks k) z hz)))
theorem separate {k : Bool} {p : Phase85Unweighted.Prog} (h : Guard k p.a p.d) : Q19Exact.separate p := by
  unfold Q19Exact.separate
  apply List.all_eq_true.mpr
  intro z hz
  exact decide_eq_true (avoidTest h (z.2,z.1) (List.all_eq_true.mp (sepMasks k) z hz))
theorem gate {k : Bool} {p : Phase85Unweighted.Prog} (h : Guard k p.a p.d) : JointGate92V7Last22Guard.AvoidGate p.a p.d := by
  apply List.all_eq_true.mpr
  intro z hz
  exact decide_eq_true (avoidTest h (z.2,z.1) (List.all_eq_true.mp (gateMasks k) z hz))
theorem noWeights (k : Bool) (ss : List AutoRank.Sector) (a d : Nat)
    (h : Guard k a d) (valid : ss.all (fun z => test k (z.m,z.r))=true) : AutoRank.high ss a d = 1 := by
  induction ss with
  | nil => rfl
  | cons z zs ih =>
    have hz := avoidTest h (z.m,z.r) (List.all_eq_true.mp valid z (by simp))
    have zf : decide (a%Nat.gcd d z.m=z.r%Nat.gcd d z.m)=false := decide_eq_false hz
    have vs : zs.all (fun z => test k (z.m,z.r))=true := by
      apply List.all_eq_true.mpr
      intro x hx
      exact List.all_eq_true.mp valid x (by simp [hx])
    unfold AutoRank.high at *
    simp [AutoRank.bound,zf,ih vs]
theorem weight {k : Bool} {a d : Nat} (h : Guard k a d) : AutoRank.high P53Balance.weights522 a d = 1 :=
  noWeights k _ _ _ h (weightMasks k)
theorem rank {k : Bool} {a d A D : Nat} (h : Guard k a d)
    (h0 : 4096*(2*a+1)<729*(2*A+1))
    (h1 : 4096*d≤729*D) : AutoRank.check P53Balance.weights522 ⟨A,D,a,d⟩=true := by
  have low : 1≤AutoRank.low P53Balance.weights522 A D := AutoRank.baseBound _ _
  have f0 := Nat.mul_le_mul_right (2*A+1) low
  have f1 := Nat.mul_le_mul_right (2*D) low
  simp only [Nat.one_mul] at f0 f1
  simp only [AutoRank.check,weight h,Nat.one_mul,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact Nat.lt_of_lt_of_le h0 (Nat.mul_le_mul_left 729 f0)
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 729 f1)
    omega
theorem pointPaid (k : Bool) (A j : Nat) (G : Guard k j 0) (pos : 0<j)
    (bound : 4096*(2*j+1)<729*(2*A+1)) (get : Get A) : Transfer j := by
  let p : Phase85Unweighted.Prog := ⟨j,0⟩
  have r : AutoRank.check weights522 ⟨A,0,p.a,p.d⟩=true := rank G bound (by simp [p])
  have down : NewDown A (p.at 0) := by
    have H := AutoRank.sound weights522 ⟨A,0,p.a,p.d⟩ r 0
    simpa [NewDown,P53Balance.newRank,Phase85Unweighted.Prog.at] using H
  have h1 : Q19Exact.neq p 167 := avoidPair G (by cases k <;> decide +kernel)
  have h2 : Q19Exact.neq p 1021 := avoidPair G (by cases k <;> decide +kernel)
  have T := Q19Exact.payExact (p:=p) (w:=0) (checkLeaf G pos) (separate G) down
    ⟨Q19Exact.notPhase 0 h1,Q19Exact.notPhase 0 h2⟩ (gate G) get
  simpa [p,Phase85Unweighted.Prog.at] using T
theorem guardFrom (k : Bool) (j : Nat)
    (h : j%dyad=base k) (t : j%27=tri k) : Guard k j 0 :=
  ⟨h,t,Nat.dvd_zero _,Nat.dvd_zero _⟩
#print axioms checkLeaf
#print axioms pointPaid
#print axioms guardFrom
end Positive2Admit
