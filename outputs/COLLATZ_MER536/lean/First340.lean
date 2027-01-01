import R370XArmShortOddRun

namespace First340
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)
open R370GlobalLeastHard (Joined Hard joinedTransfer)
open R370RegionNineSixteenths (regionNineSixteenths)
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
open R370XArmDyadicPredecessor (evenRun)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- Both minima below use the ordinary order on all natural indices.
def FirstHard (h : Nat) := Hard h ∧ ∀ j<h, ¬Hard j
def FirstFail (i : Nat) := (¬Transfer i) ∧ ∀ j<i, Transfer j

theorem order {h i : Nat} (H : FirstHard h) (I : FirstFail i) : h≤i := by
  classical
  by_contra! hi
  exact I.1 (joinedTransfer i (not_not.mp (H.2 i hi)))

theorem exactBridge {h i : Nat} (H : FirstHard h) (I : FirstFail i) :
    h=i ↔ Converges (X h) := by
  constructor
  · intro eq
    subst i
    by_contra no
    exact I.1 (fun good => (no good).elim)
  · intro cx
    have le := order H I
    by_contra neq
    have lt : h<i := by omega
    have cy := I.2 h lt cx
    obtain ⟨a,ha⟩ := cx
    obtain ⟨b,hb⟩ := cy
    exact H.1 ⟨a,b,ha.trans hb.symm⟩

theorem contact {h i p : Nat} (H : FirstHard h) (I : FirstFail i)
    (join : Joined (X h) p) (paid : Converges p) : h=i := by
  apply (exactBridge H I).mpr
  obtain ⟨s,t,eq⟩ := join
  apply (converges_shift _ s).mp
  rw [eq]
  exact (converges_shift _ t).mpr paid

theorem viaY {h i k : Nat} (H : FirstHard h) (I : FirstFail i) (lh : k<h)
    (join : Joined (X h) (Y k)) (paid : Converges (X k)) : h=i :=
  contact H I join (I.2 k (lt_of_lt_of_le lh (order H I)) paid)

theorem seven {h i : Nat} (H : FirstHard h) (I : FirstFail i)
    (v : Nat) (eq : h=7+32*v) :
    orbit (X h) 5=Y (3*v) ∧ h=i := by
  have en : X h+1=2^3*(3+12*v) := by unfold X; omega
  have oe := oddRun_endpoint en
  have step : orbit (X h) 3=2^2*Y (3*v) := by unfold Y; omega
  have join : orbit (X h) 5=Y (3*v) := by
    rw [show (5:Nat)=3+2 by decide,orbit_add,step,evenRun]
  exact ⟨join,viaY H I (k:=3*v) (by omega) ⟨5,0,join⟩
    (regionNineSixteenths h H.2 _ (by unfold X; omega) (by unfold X; omega))⟩

theorem short {h i : Nat} (H : FirstHard h) (I : FirstFail i)
    (r : (h+1)%128≠0) : h=i := by
  apply (exactBridge H I).mpr
  by_cases large : 2≤h
  · exact R370XArmShortOddRun.shortGuard h large r H.2
  have z : h=0 ∨ h=1 := by omega
  rcases z with rfl|rfl
  · exact ⟨1,by decide⟩
  · exact ⟨4,by decide⟩

theorem firstExit {h i m u : Nat} (H : FirstHard h) (I : FirstFail i)
    (large : 2≤h) (entry : h+1=2^m*u) (ph : (3^m*u)%4=3) : h=i :=
  (exactBridge H I).mpr (R370XArmAdaptiveOddRun.armX h m u large entry ph H.2)

-- For the other exit the terminal can be reached after any further
-- number of even steps allowed by the actual divisibility.
theorem secondExit {h m u b v : Nat} (entry : h+1=2^m*u)
    (hb : 2≤b) (line : 9*(3^m*u)=2^b*v+1) :
    orbit (X h) (m+b)=v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  have e : X h+1=2^m*(3*u) := by
    unfold X
    rw [show 2^m*(3*u)=3*(2^m*u) by ac_rfl,←entry]
    omega
  have a := oddRun_endpoint e
  rw [show 3^m*(3*u)=3*(3^m*u) by ac_rfl] at a
  rw [pow_add,Nat.mul_assoc (2^2) (2^d) v] at line
  norm_num only [Nat.reducePow] at line
  have ev := shortcut_even (x:=orbit (X h) m) (by omega)
  have od := shortcut_odd (x:=shortcut (orbit (X h) m)) (by omega)
  have e2 : orbit (X h) (m+2)=2^d*v := by
    rw [orbit_add]
    change shortcut (shortcut (orbit (X h) m))=_
    omega
  rw [←Nat.add_assoc,orbit_add (X h) (m+2),e2,evenRun]

-- This is a genuine preimage. Its cost is measured at h, never at the
-- possibly much larger temporary index (3^m*u-9)/12.
theorem paidExit {h i m u b v a z : Nat} (H : FirstHard h) (I : FirstFail i)
    (entry : h+1=2^m*u) (hb : 2≤b) (line : 9*(3^m*u)=2^b*v+1)
    (div : v+1=3^a*z) (pos : 1<2^a*z) (price : 9*(2^a*z)≤16*h) :
    h=i := by
  let p := 2^a*z-1
  have ep : p+1=2^a*z := by unfold p; omega
  have val := oddRun_endpoint ep
  have eq : orbit p a=v := by omega
  exact contact H I (p:=p) ⟨m+b,a,(secondExit entry hb line).trans eq.symm⟩
    (regionNineSixteenths h H.2 p (by omega) (by omega))

theorem sixPower (l : Nat) : ∃ t : Nat, 2^(6*l)=9*t+1 := by
  induction l with
  | zero => exact ⟨0,by decide⟩
  | succ l ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨64*t+7,?_⟩
    rw [Nat.mul_succ,pow_add,ht]
    omega

theorem six {h i m u l v : Nat} (H : FirstHard h) (I : FirstFail i)
    (entry : h+1=2^m*u) (hl : 1≤l)
    (line : 9*(3^m*u)=2^(6*l)*v+1) (price : v<4*h) : h=i := by
  obtain ⟨t,ht⟩ := sixPower l
  have book := line
  rw [ht,Nat.add_mul,Nat.mul_assoc 9,one_mul] at book
  let z := 3^m*u-t*v
  have div : v+1=3^2*z := by unfold z; omega
  exact paidExit H I entry (by omega) line div (by omega) (by omega)

-- Any odd slope has an inverse modulo any power of two.
theorem liftUnit (c b : Nat) (odd : c%2=1) :
    ∃ u v : Nat, c*u=2^b*v+1 := by
  induction b with
  | zero => exact ⟨1,c-1,by simp only [pow_zero,mul_one,one_mul]; omega⟩
  | succ b ih =>
    obtain ⟨u,v,e⟩ := ih
    by_cases par : v%2=0
    · refine ⟨u,v/2,?_⟩
      rw [pow_succ,Nat.mul_assoc,show 2*(v/2)=v by omega,e]
    · refine ⟨u+2^b,(v+c)/2,?_⟩
      rw [pow_succ,Nat.mul_assoc,show 2*((v+c)/2)=v+c by omega,
        Nat.mul_add c,Nat.mul_add (2^b),Nat.mul_comm c (2^b),e]
      omega

def rate (m l : Nat) := 9*3^m ≤ (4*(2^m-1))*2^(6*l)

theorem adequate (m : Nat) (hm : 1≤m) : rate m m := by
  have a : 9*3^m ≤ 2^(6*m) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m=0
      · subst m; decide
      have g := ih (by omega)
      have step : (2:Nat)^(6*m+6)=2^(6*m)*2^6 := by rw [pow_add]
      rw [Nat.mul_succ,step,pow_succ 3]
      omega
  have p := Nat.lt_two_pow_self (n:=m)
  unfold rate
  exact a.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem family (m l : Nat) (hl : 1≤l) (hr : rate m l) :
    ∃ u₀ : Nat, ∀ t : Nat, let u := u₀+2^(6*l)*t
      u%2=1 ∧ ∀ h i : Nat, h+1=2^m*u → FirstHard h → FirstFail i → h=i := by
  obtain ⟨u₀,v₀,e⟩ := liftUnit (9*3^m) (6*l)
    (by rw [Nat.mul_mod,Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide)
  refine ⟨u₀,?_⟩
  intro t
  let u := u₀+2^(6*l)*t
  let v := v₀+9*3^m*t
  have line : 9*(3^m*u)=2^(6*l)*v+1 := by
    unfold u v
    rw [← Nat.mul_assoc,Nat.mul_add (9*3^m),e]
    ring
  have parity : u%2=1 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1≤6*l by omega)
    have ev := line
    rw [hd,pow_add,Nat.mul_assoc (2^1) (2^d) v] at ev
    by_contra! no
    have eu : u=2*(u/2) := by omega
    have f : 9*(3^m*u)=2*(9*(3^m*(u/2))) := by
      conv_lhs => rw [eu]
      ring
    omega
  refine ⟨parity,?_⟩
  intro h i entry H I
  change h+1=2^m*u at entry
  apply six H I entry hl line
  unfold rate at hr
  have cost := Nat.mul_le_mul_right u hr
  rw [Nat.mul_assoc 9, Nat.mul_assoc (4*(2^m-1)),Nat.mul_left_comm (4*(2^m-1))] at cost
  have cap : 4*(2^m-1)*u≤4*h := by
    have p := Nat.lt_two_pow_self (n:=m)
    have g : (2^m-1)*u+u=2^m*u := by
      rw [show (2^m-1)*u+u=(2^m-1+1)*u by ring, show 2^m-1+1=2^m by omega]
    rw [Nat.mul_assoc]
    omega
  have lim := Nat.mul_le_mul_left (2^(6*l)) cap
  have strict : 2^(6*l)*v < 2^(6*l)*(4*h) := by omega
  exact Nat.lt_of_mul_lt_mul_left strict

-- A second contact in the other residue mod 8. Here the step after
-- EO is odd. The relation below forces these parities.
theorem thirdExit {h m u c w : Nat} (entry : h+1=2^m*u)
    (hc : 3≤c) (line : 27*(3^m*u)+1=2^c*w) :
    orbit (X h) (m+c)=w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add,Nat.mul_assoc (2^3) (2^d) w] at line
  norm_num only [Nat.reducePow] at line
  let v := (9*(3^m*u)-1)/4
  have eq : 9*(3^m*u)=2^2*v+1 := by unfold v; omega
  have cut := secondExit entry (by decide : 2≤2) eq
  have o := shortcut_odd (x:=v) (by omega)
  have f : orbit v 1=2^d*w := by change shortcut v=_; omega
  rw [←Nat.add_assoc,orbit_add (X h) (m+3) d,show m+3=m+2+1 by omega,
    orbit_add (X h) (m+2) 1,cut,f,evenRun]

theorem ninePower (l : Nat) : ∃ t : Nat, 2^(9+18*l)+1=27*t := by
  induction l with
  | zero => exact ⟨19,by decide⟩
  | succ l ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨262144*t-9709,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc,show 2^(9+18*l+18)=(2:Nat)^(9+18*l)*2^18 by rw [pow_add]]
    omega

theorem nine {h i m u l w : Nat} (H : FirstHard h) (I : FirstFail i)
    (entry : h+1=2^m*u) (line : 27*(3^m*u)+1=2^(9+18*l)*w)
    (price : w<6*h) : h=i := by
  obtain ⟨t,ht⟩ := ninePower l
  let z := t*w-3^m*u
  have key := congrArg (fun x : Nat => x*w) ht
  change (2^(9+18*l)+1)*w=(27*t)*w at key
  rw [Nat.add_mul,one_mul,Nat.mul_assoc 27] at key
  have div : w+1=3^3*z := by unfold z; omega
  let p := 2^3*z-1
  have ep : p+1=2^3*z := by unfold p; omega
  have val := oddRun_endpoint ep
  have eq : orbit p 3=w := by omega
  exact contact H I (p:=p) ⟨m+(9+18*l),3,(thirdExit entry (by omega) line).trans eq.symm⟩
    (regionNineSixteenths h H.2 p (by omega) (by omega))

theorem residual {h i m u : Nat} (H : FirstHard h) (I : FirstFail i)
    (neq : h≠i) (entry : h+1=2^m*u) (odd : u%2=1) :
    7≤m ∧ (3^m*u)%4=1 ∧
      (∀ l v : Nat, 1≤l → 9*(3^m*u)=2^(6*l)*v+1 → 4*h≤v) ∧
      (∀ l w : Nat, 27*(3^m*u)+1=2^(9+18*l)*w → 6*h≤w) := by
  have large : 2≤h := by
    by_contra! no
    exact neq (short H I (by omega))
  have mh : 7≤m := by
    by_contra! small
    by_cases zero : m=0
    · rw [zero,pow_zero,one_mul] at entry
      exact neq (short H I (by omega))
    exact neq ((exactBridge H I).mpr
      (R370XArmShortOddRun.armShort h m u large (by omega) (by omega) entry odd H.2))
  have oo : (3^m*u)%2=1 := by
    rw [Nat.mul_mod,odd,Nat.pow_mod,show 3%2=1 by decide,one_pow]; decide
  have ph : (3^m*u)%4≠3 := fun e => neq (firstExit H I large entry e)
  refine ⟨mh,by omega,?_,?_⟩
  · intro l v pos line
    exact Nat.le_of_not_gt (fun cheap => neq (six H I entry pos line cheap))
  · intro l w line
    exact Nat.le_of_not_gt (fun cheap => neq (nine H I entry line cheap))

-- A different minimum forces an actual failure at the computed index j.
-- No use of Transfer j is allowed unless the order supplies it.
theorem forcedFailure {h i m u : Nat} (H : FirstHard h) (I : FirstFail i)
    (neq : h≠i) (entry : h+1=2^m*u) (odd : u%2=1) :
    ∃ j : Nat, h<i ∧ i≤j ∧ 3^m*u=12*j+9 ∧
      orbit h (m+2)=X j ∧ orbit (X h) (m+2)=Y j ∧
      Converges (X j) ∧ ¬Converges (Y j) ∧ ¬Transfer j := by
  obtain ⟨mh,ph,_,_⟩ := residual H I neq entry odd
  have large : 2≤h := by
    by_contra! no
    exact neq (short H I (by omega))
  have dm : 3^m*u%3=0 := by
    obtain ⟨a,rfl⟩ : ∃a,m=a+1 := ⟨m-1,by omega⟩
    rw [pow_succ, Nat.mul_assoc,show 3^a*(3*u)=3*(3^a*u) by ac_rfl]
    omega
  let j := (3^m*u-9)/12
  have ej : 3^m*u=12*j+9 := by unfold j; omega
  have eh : orbit h (m+2)=X j := by
    have e := oddRun_endpoint entry
    have v : orbit h m=2^2*X j := by unfold X; omega
    rw [orbit_add,v,evenRun]
  have ey : orbit (X h) (m+2)=Y j :=
    secondExit entry (by decide : 2≤2) (by unfold Y; omega)
  have xc : Converges (X j) := by
    rw [←eh]
    exact (converges_shift h (m+2)).mpr
      (regionNineSixteenths h H.2 h (by omega) (by omega))
  have yn : ¬Converges (Y j) := by
    intro cy
    exact neq (contact H I (p:=Y j) ⟨m+2,0,ey⟩ cy)
  have bad : ¬Transfer j := fun tr => yn (tr xc)
  have le := order H I
  exact ⟨j,by omega,Nat.le_of_not_gt (fun lt => bad (I.2 j lt)),ej,eh,ey,xc,yn,bad⟩

theorem oddPredecessor (h : Nat) : Converges (2*h+1) ↔ Converges (X h) := by
  have odd := shortcut_odd (x:=2*h+1) (by omega)
  have f : orbit (2*h+1) 1=X h := by change shortcut (2*h+1)=X h; unfold X; omega
  rw [←f]
  exact (converges_shift (2*h+1) 1).symm

-- A least positive counterexample would then lie in a short explicit interval.
theorem window {h i N : Nat} (H : FirstHard h) (I : FirstFail i)
    (neq : h≠i) (pos : 0<N) (bad : ¬Converges N)
    (minimal : ∀ n : Nat, 0<n → n<N → Converges n) :
    16*h<9*(N+1) ∧ N≤2*h+1 ∧ N%256=255 := by
  have lower : 16*h<9*(N+1) := by
    by_contra! no
    exact bad (regionNineSixteenths h H.2 N pos no)
  have upper : N≤2*h+1 := by
    by_contra! no
    exact neq ((exactBridge H I).mpr ((oddPredecessor h).mp
      (minimal _ (by omega) no)))
  have odd : N%2=1 := by
    by_contra! no
    have e := shortcut_even (x:=N) (by omega)
    apply bad
    apply (converges_shift N 1).mp
    change Converges (shortcut N)
    exact minimal _ (by omega) (by omega)
  let k := N/2
  have nk : N=2*k+1 := by unfold k; omega
  have le : k≤h := by omega
  have large : 2≤k := by
    by_contra! small
    have cut : k=0 ∨ k=1 := by omega
    apply bad
    apply (show Converges (X k) → Converges N by
      intro c; exact nk.symm ▸ (oddPredecessor k).mpr c)
    rcases cut with a | a
    · rw [a]; exact ⟨1,by decide⟩
    · rw [a]; exact ⟨4,by decide⟩
  refine ⟨lower,upper,?_⟩
  by_contra! no
  have cx := R370XArmShortOddRun.shortGuard k large (by omega)
    (fun j lt => H.2 j (lt_of_lt_of_le lt le))
  exact bad (nk.symm ▸ (oddPredecessor k).mpr cx)

end First340
