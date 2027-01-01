import LastEvenCover
import NexoR7
namespace NexoR7Cover
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19PairHeight (d T low high)
open Q19AsyncRestore (W cut atCut)
open Q19Second (org u)
open Rest28Triple (Get)
open LastEvenCover (A B priceEq)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Suffix (s : Nat) : Prop :=
  s%51539607552=11244224804 ∨ s%51539607552=51330586232 ∨ s%51539607552=28636191140 ∨ s%51539607552=17182945016
instance (s : Nat) : Decidable (Suffix s) := by unfold Suffix; infer_instance

theorem suffixBridge (s org : Nat) (g : Suffix s) (ho : 174*s≤org)
    (get : Get org) : Converges (s-6) → Converges s := by
  unfold Suffix at g
  rcases g with h|h|h|h
  · have eq : s=11244224804+51539607552*(s/51539607552) := by
      have hh := Nat.mod_add_div s 51539607552
      rw [h] at hh
      omega
    let q := 87845506+402653184*(s/51539607552)
    have eS : NexoR7.R36.S.at q=s := by dsimp [NexoR7.R36.S,Prog.at,q]; omega
    have eB : NexoR7.R36.B.at q=7115486012+32614907904*(s/51539607552) := by dsimp [NexoR7.R36.B,Prog.at,q]; omega
    have bg : LastEvenCommon.Guard (NexoR7.R36.B.at q) := by
      refine ⟨_,NexoGapSixSmall.Trail.stop _,?_,?_⟩
      · rw [eB]; omega
      · left; rw [eB]; omega
    have pay := NexoR7.R36.bridge q org bg (by rw [eS]; exact ho) get
    simpa only [eS] using pay
  · have eq : s=51330586232+51539607552*(s/51539607552) := by
      have hh := Nat.mod_add_div s 51539607552
      rw [h] at hh
      omega
    let q := 401020204+402653184*(s/51539607552)
    have eS : NexoR7.R120.S.at q=s := by dsimp [NexoR7.R120.S,Prog.at,q]; omega
    have eB : NexoR7.R120.B.at q=32482636604+32614907904*(s/51539607552) := by dsimp [NexoR7.R120.B,Prog.at,q]; omega
    have bg : LastEvenCommon.Guard (NexoR7.R120.B.at q) := by
      refine ⟨_,NexoGapSixSmall.Trail.stop _,?_,?_⟩
      · rw [eB]; omega
      · left; rw [eB]; omega
    have pay := NexoR7.R120.bridge q org bg (by rw [eS]; exact ho) get
    simpa only [eS] using pay
  · have eq : s=28636191140+51539607552*(s/51539607552) := by
      have hh := Nat.mod_add_div s 51539607552
      rw [h] at hh
      omega
    let q := 223720243+402653184*(s/51539607552)
    have eS : NexoR7.R36.S.at q=s := by dsimp [NexoR7.R36.S,Prog.at,q]; omega
    have eB : NexoR7.R36.B.at q=18121339709+32614907904*(s/51539607552) := by dsimp [NexoR7.R36.B,Prog.at,q]; omega
    have bg : LastEvenCommon.Guard (NexoR7.R36.B.at q) := by
      refine ⟨_,NexoGapSixSmall.Trail.stop _,?_,?_⟩
      · rw [eB]; omega
      · right; rw [eB]; omega
    have pay := NexoR7.R36.bridge q org bg (by rw [eS]; exact ho) get
    simpa only [eS] using pay
  · have eq : s=17182945016+51539607552*(s/51539607552) := by
      have hh := Nat.mod_add_div s 51539607552
      rw [h] at hh
      omega
    let q := 134241757+402653184*(s/51539607552)
    have eS : NexoR7.R120.S.at q=s := by dsimp [NexoR7.R120.S,Prog.at,q]; omega
    have eB : NexoR7.R120.B.at q=10873582397+32614907904*(s/51539607552) := by dsimp [NexoR7.R120.B,Prog.at,q]; omega
    have bg : LastEvenCommon.Guard (NexoR7.R120.B.at q) := by
      refine ⟨_,NexoGapSixSmall.Trail.stop _,?_,?_⟩
      · rw [eB]; omega
      · right; rw [eB]; omega
    have pay := NexoR7.R120.bridge q org bg (by rw [eS]; exact ho) get
    simpa only [eS] using pay

def Fits (v k : Nat) : Prop :=
  orbit (A.at v) k + 6 = orbit (B.at v) k ∧ Suffix (orbit (B.at v) k) ∧
  174*orbit (B.at v) k ≤ org (T v)
instance (v k : Nat) : Decidable (Fits v k) := by unfold Fits; infer_instance

theorem core (v k : Nat) (hit : Fits v k) (get : Get (org (T v))) :
    Converges (low.at v) → Converges (high.at v) := by
  obtain ⟨eq,g,hb⟩ := hit
  have a := shift_meet low 0 A 1 (by decide +kernel) v
  have b := shift_meet B 0 (xp W) 7 (by decide +kernel) v
  have c := shift_meet (yp W) 8 high 0 (by decide +kernel) v
  rw [xp_at] at b
  rw [yp_at] at c
  have mid := suffixBridge _ _ g hb get
  intro start
  have h := (converges_shift (A.at v) k).mpr (a start)
  have cutEq : orbit (B.at v) k - 6 = orbit (A.at v) k := by omega
  rw [cutEq] at mid
  exact c (Q19AsyncRestore.restore v get (b ((converges_shift (B.at v) k).mp (mid h))))

theorem transfer (v k : Nat) (hit : Fits v k) (get : Get (org (T v))) :
    Transfer (org (T v)) := Q19AsyncRestore.complete v get (core v k hit get)

theorem result (v k : Nat) (hit : Fits v k) :
    LiveNow (org (T v)) ∧ ¬K17FirstTwo.Candidate (org (T v)) ∧
    (Get (org (T v)) → Transfer (org (T v))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u (T v)))).1,
   (Rest28Mixed.fresh (Q19Mask.w (u (T v)))).2,transfer v k hit⟩

def Check (a b k s r : Nat) : Prop :=
  0<b ∧ 6≤s ∧ Suffix s ∧ r%51539607552=0 ∧
  174*s ≤ org (T a) ∧ 174*r ≤ Q19Second.D*(8*b) ∧
  meet (cut A a b) k ⟨s-6,r⟩ 0 = true ∧ meet (cut B a b) k ⟨s,r⟩ 0 = true
instance (a b k s r : Nat) : Decidable (Check a b k s r) := by unfold Check; infer_instance

theorem cylinder {a b k s r : Nat} (ok : Check a b k s r) (n : Nat) :
    Fits (a+b*n) k := by
  obtain ⟨_,hs,hm,hd,lo,hi,ha,hb⟩ := ok
  have x := meet_sound _ _ _ _ ha n
  have y := meet_sound _ _ _ _ hb n
  rw [atCut] at x y
  change orbit (A.at (a+b*n)) k = s-6+r*n at x
  change orbit (B.at (a+b*n)) k = s+r*n at y
  have eq : r*n=51539607552*(r/51539607552*n) := by
    have hm' := Nat.mod_add_div r 51539607552
    rw [hd,Nat.zero_add] at hm'
    rw [←Nat.mul_assoc,hm']
  have m : (s+r*n)%51539607552=s%51539607552 := by
    rw [eq,Nat.add_mul_mod_self_left]
  have budget := Nat.add_le_add lo (Nat.mul_le_mul_right n hi)
  rw [Nat.mul_assoc 174] at budget
  unfold Fits
  rw [x,y,priceEq,Nat.mul_add 174]
  refine ⟨by omega,?_,budget⟩
  unfold Suffix at hm ⊢
  simpa only [m] using hm

theorem all_indices {a b k s r : Nat} (ok : Check a b k s r) (n : Nat) :
    LiveNow (org (T (a+b*n))) ∧ ¬K17FirstTwo.Candidate (org (T (a+b*n))) ∧
    (Get (org (T (a+b*n))) → Transfer (org (T (a+b*n)))) :=
  result _ k (cylinder ok n)

#print axioms suffixBridge
#print axioms all_indices
end NexoR7Cover
