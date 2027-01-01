import K2Composite

namespace K2Live322Fresh
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut oddCount orbit_add)
open K2Composite (L)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

-- Shift both clocks by the slack of the larger one. Only the two
-- boundary edges of the clock square need residue comparisons.
def miss (u c : Nat) : Nat → Bool
  | 0 => decide (u%524288 ≠ c%524288)
  | n+1 => decide (u%524288 ≠ c%524288) && miss u (shortcut c) n

theorem miss_sound (u c n : Nat) (ok : miss u c n = true) (k : Nat) (hk : k≤n) :
    u%524288 ≠ orbit c k%524288 := by
  induction n generalizing c k with
  | zero =>
    have : k=0 := by omega
    subst k
    exact of_decide_eq_true ok
  | succ n ih =>
    rw [miss,Bool.and_eq_true] at ok
    cases k with
    | zero => exact of_decide_eq_true ok.1
    | succ k =>
      rw [Nat.add_comm k 1,orbit_add]
      exact ih _ ok.2 k (by omega)

theorem mod_lift (a b k : Nat) (hk : k≤360) :
    orbit (a+2^379*b) k%524288 = orbit a k%524288 := by
  have e : (2:Nat)^379*b=2^k*(524288*(2^(360-k)*b)) := by
    change 2^379*b=2^k*(2^19*(2^(360-k)*b))
    rw [← Nat.mul_assoc (2^19),← pow_add,← Nat.mul_assoc,← pow_add,
        show k+(19+(360-k))=379 by omega]
  rw [e,(R370Cut149.liftOrbit k a _).2,
      Nat.mul_left_comm (3^oddCount a k) 524288,Nat.add_mul_mod_self_left]

theorem edge (a b u v l m : Nat) (le : m≤l) (hl : l≤360)
    (ok : miss (orbit a 360) b 360 = true) :
    orbit (a+2^379*u) l ≠ orbit (b+2^379*v) m := by
  intro eq
  have h := congrArg (fun z => orbit z (360-l)) eq
  change orbit (orbit (a+2^379*u) l) (360-l) =
    orbit (orbit (b+2^379*v) m) (360-l) at h
  rw [← orbit_add,← orbit_add,Nat.add_sub_of_le hl] at h
  have hm : m+(360-l)≤360 := by omega
  apply miss_sound _ _ _ ok _ hm
  rw [← mod_lift a u 360 (by decide),← mod_lift b v _ hm,h]

def clearAt (a : Nat) : Bool :=
  miss (orbit (X a) 360) (Y a) 360 && miss (orbit (Y a) 360) (X a) 360

theorem separated (a b : Nat) (ok : clearAt a=true) :
    ¬ R370Async360.Meet 360 (a+2^379*b) := by
  rw [clearAt,Bool.and_eq_true] at ok
  rintro ⟨l,m,hl,hm,eq⟩
  have ax : X (a+2^379*b)=X a+2^379*(3*b) := by unfold X; ring
  have ay : Y (a+2^379*b)=Y a+2^379*(27*b) := by unfold Y; ring
  rw [ax,ay] at eq
  rcases Nat.le_total m l with e|e
  · exact edge _ _ _ _ _ _ e hl ok.1 eq
  · exact edge _ _ _ _ _ _ e hm ok.2 eq.symm

def V (n : Nat) := 1+2^257*n

theorem before (n : Nat) :
    LiveNow (K2Delayed.I (V n)) ∧ ¬K2Composite.Old (K2Delayed.I (V n)) := by
  have cert : clearAt (K2Delayed.I 1)=true := by decide +kernel
  have e : K2Delayed.I (V n)=K2Delayed.I 1+2^379*(2^11*3^13*n) := by
    unfold K2Delayed.I K2Delayed.D V
    ring
  have nm : ¬R370Async360.Meet 360 (K2Delayed.I (V n)) := by
    rw [e]
    exact separated _ _ cert
  apply (R370Async360.residual_iff _).mpr
  refine ⟨(R370GlobalSync160.residual_iff _).mpr ⟨?_,fun eq=>nm ⟨160,160,by decide,by decide,eq⟩⟩,nm⟩
  have ne : orbit (X (K2Delayed.I (V n))) 149 ≠ orbit (Y (K2Delayed.I (V n))) 149 :=
    fun eq=>nm ⟨149,149,by decide,by decide,eq⟩
  rw [K2Delayed.origin] at ne ⊢
  refine ⟨K2LocalHistory.live _,?_⟩
  rintro (old|⟨v,hv,g⟩)
  · have off : V n%512≠382 := by
      have e512 : (2:Nat)^257=512*2^248 := by decide +kernel
      unfold V
      rw [e512,Nat.mul_assoc,Nat.add_mul_mod_self_left]
      decide
    exact off ((R370Cut149.oldIff (V n)).mp old)
  · have eq : V n=v := R370Cut149.injective hv
    subst v
    exact ne g.1.1

theorem common (n : Nat) : ¬R370Async360.Meet 360 (L .w (V n)) := by
  have cert : clearAt (L .w 1)=true := by decide +kernel
  have e : L .w (V n)=L .w 1+2^379*(387420489*n) := by
    simp only [L,K2Composite.step,V]
    ring
  rw [e]
  exact separated _ _ cert

theorem family (n : Nat) :
    LiveNow (K2Delayed.I (V n)) ∧ ¬K2Composite.Next (K2Delayed.I (V n)) := by
  obtain ⟨l,o⟩ := before n
  refine ⟨l,?_⟩
  rintro (old|⟨_,_,v,r,eq,paid⟩)
  · exact o old
  · rw [K2Delayed.origin,K2Delayed.origin] at eq
    have same : V n=v := R370Cut149.injective eq
    subst v
    exact common n paid.1

-- Definitionally the I t in R370Live322Sync438, without importing that build.
theorem fresh (t : Nat) :
    LiveNow (K2Delayed.I (1+2^257*(268591935800872+2^48*t))) ∧
    ¬K2Composite.Next (K2Delayed.I (1+2^257*(268591935800872+2^48*t))) :=
  family (268591935800872+2^48*t)

end K2Live322Fresh
