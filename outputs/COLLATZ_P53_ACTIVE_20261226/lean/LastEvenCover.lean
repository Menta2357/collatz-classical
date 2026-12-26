import LastEvenCommon

namespace LastEvenCover
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19PairHeight (d T low high)
open Q19AsyncRestore (W cut atCut)
open Q19Second (org u)
open Rest28Triple (Get)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def A : Prog := ⟨18*d.a-1,18*d.d⟩
def B : Prog := ⟨18*d.a+1,18*d.d⟩

/-- Only orbit identities and arithmetic on the original index. -/
def Fits (v k : Nat) : Prop :=
  orbit (A.at v) k + 6 = orbit (B.at v) k ∧ orbit (B.at v) k%3=2 ∧
  (orbit (B.at v) k%134217728=1946428 ∨ orbit (B.at v) k%134217728=1946429) ∧
  174*orbit (B.at v) k ≤ org (T v)
instance (v k : Nat) : Decidable (Fits v k) := by unfold Fits; infer_instance

theorem at_meet (v k : Nat) (g : LastEvenCommon.Guard (orbit (B.at v) k))
    (eq : orbit (A.at v) k + 6 = orbit (B.at v) k)
    (hb : 174*orbit (B.at v) k ≤ org (T v))
    (get : Get (org (T v))) :
    Converges (low.at v) → Converges (high.at v) := by
  have a := shift_meet low 0 A 1 (by decide +kernel) v
  have b := shift_meet B 0 (xp W) 7 (by decide +kernel) v
  have c := shift_meet (yp W) 8 high 0 (by decide +kernel) v
  rw [xp_at] at b
  rw [yp_at] at c
  have mid := LastEvenCommon.bridge _ _ g hb get
  intro start
  have h := (converges_shift (A.at v) k).mpr (a start)
  have cutEq : orbit (B.at v) k - 6 = orbit (A.at v) k := by omega
  rw [cutEq] at mid
  exact c (Q19AsyncRestore.restore v get (b ((converges_shift (B.at v) k).mp (mid h))))

theorem core (v k : Nat) (hit : Fits v k) (get : Get (org (T v))) :
    Converges (low.at v) → Converges (high.at v) := by
  obtain ⟨eq,hm,hr,hb⟩ := hit
  exact at_meet v k ⟨_,NexoGapSixSmall.Trail.stop _,hm,hr⟩ eq hb get

theorem transfer (v k : Nat) (hit : Fits v k) (get : Get (org (T v))) :
    Transfer (org (T v)) := Q19AsyncRestore.complete v get (core v k hit get)

theorem result (v k : Nat) (hit : Fits v k) :
    LiveNow (org (T v)) ∧ ¬K17FirstTwo.Candidate (org (T v)) ∧
    (Get (org (T v)) → Transfer (org (T v))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u (T v)))).1,
   (Rest28Mixed.fresh (Q19Mask.w (u (T v)))).2,transfer v k hit⟩

/-- A finite certificate for all indices v = a + b*n. -/
def Check (a b k s r : Nat) : Prop :=
  0<b ∧ 6≤s ∧ s%3=2 ∧ (s%134217728=1946428 ∨ s%134217728=1946429) ∧
  r%402653184=0 ∧ 174*s ≤ org (T a) ∧ 174*r ≤ Q19Second.D*(8*b) ∧
  meet (cut A a b) k ⟨s-6,r⟩ 0 = true ∧ meet (cut B a b) k ⟨s,r⟩ 0 = true
instance (a b k s r : Nat) : Decidable (Check a b k s r) := by unfold Check; infer_instance

theorem priceEq (a b n : Nat) :
    org (T (a+b*n)) = org (T a) + Q19Second.D*(8*b)*n := by
  unfold org Q19Mask.org Q19Mask.w u T Q19Second.D Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem cylinder {a b k s r : Nat} (ok : Check a b k s r) (n : Nat) :
    Fits (a+b*n) k := by
  obtain ⟨_,hs,hm,hr,hd,lo,hi,ha,hb⟩ := ok
  have x := meet_sound _ _ _ _ ha n
  have y := meet_sound _ _ _ _ hb n
  rw [atCut] at x y
  change orbit (A.at (a+b*n)) k = s-6+r*n at x
  change orbit (B.at (a+b*n)) k = s+r*n at y
  have eq : r*n=402653184*(r/402653184*n) := by
    have hm' := Nat.mod_add_div r 402653184
    rw [hd,Nat.zero_add] at hm'
    rw [←Nat.mul_assoc,hm']
  have m3 : (s+r*n)%3=s%3 := by
    rw [eq,show 402653184=3*134217728 by decide,Nat.mul_assoc 3,Nat.add_mul_mod_self_left]
  have m2 : (s+r*n)%134217728=s%134217728 := by
    rw [eq,show 402653184=134217728*3 by decide,Nat.mul_assoc 134217728,Nat.add_mul_mod_self_left]
  have budget := Nat.add_le_add lo (Nat.mul_le_mul_right n hi)
  rw [Nat.mul_assoc 174] at budget
  unfold Fits
  rw [x,y,priceEq,Nat.mul_add 174,m3,m2]
  exact ⟨by omega,hm,hr,budget⟩

theorem all_indices {a b k s r : Nat} (ok : Check a b k s r) (n : Nat) :
    LiveNow (org (T (a+b*n))) ∧ ¬K17FirstTwo.Candidate (org (T (a+b*n))) ∧
    (Get (org (T (a+b*n))) → Transfer (org (T (a+b*n)))) :=
  result _ k (cylinder ok n)

/-- The suffix condition is structural. No bound on the length of Trail. -/
def Suffix (s : Nat) : Prop :=
  ∃ a b c e f : Nat, NexoGapSixSmall.Trail s a ∧ s%3=2 ∧ f%8=0 ∧
    ((a%32=28 ∧ 32*b=27*a+76) ∨ (a%32=29 ∧ 32*b=27*a+49)) ∧
    b%32=29 ∧ c%32=29 ∧ e%32=28 ∧
    32*c=27*b+49 ∧ 32*e=27*c+49 ∧ 32*(48*f+2)=27*e+76

private theorem residue (a f r : Nat) (small : r<134217728) (hf : f%8=0)
    (eq : 531441*a+1048576*(48*20552)=531441*r+1048576*(48*f)) :
    a%134217728=r := by
  have zz : a+134217728*(183061*a+46232849*7707) =
      r+134217728*(183061*r+46232849*3*(f/8)) := by omega
  have m := congrArg (fun x : Nat => x%134217728) zz
  change (a+134217728*(183061*a+46232849*7707))%134217728 =
      (r+134217728*(183061*r+46232849*3*(f/8)))%134217728 at m
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at m
  exact m

private theorem foldLink {x y z m n p q : Nat}
    (h : 32*z=27*y+q) (prior : m*y=n*x+p) :
    m*32*z=27*n*x+(27*p+m*q) := by
  rw [Nat.mul_assoc m 32, h, Nat.mul_add m, Nat.mul_left_comm m 27, prior,
      Nat.mul_add 27, ←Nat.mul_assoc 27, Nat.add_assoc]

private theorem joinFirst {a b f : Nat} (r p : Nat)
    (h : 32*b=27*a+p) (bf : 32768*(48*f+2)=19683*b+155881)
    (hr : 531441*r+(19683*p+32*155881)=1048576*(48*20552+2)) :
    531441*a+1048576*(48*20552)=531441*r+1048576*(48*f) := by
  have eq : 1048576*(48*f+2) = 531441*a+(19683*p+32*155881) := by
    calc 1048576*(48*f+2) = 32*(32768*(48*f+2)) := by rw [←Nat.mul_assoc]
         _ = _ := by
           rw [bf,Nat.mul_add 32,Nat.mul_left_comm 32 19683,h,Nat.mul_add 19683,
               ←Nat.mul_assoc 19683,Nat.add_assoc]
  clear h bf
  omega

theorem suffix_guard {s : Nat} (h : Suffix s) : LastEvenCommon.Guard s := by
  obtain ⟨a,b,c,e,f,tr,hs,hf,h1,_,_,_,h2,h3,h4⟩ := h
  refine ⟨a,tr,hs,?_⟩
  have be : 1024*e=729*b+2891 := foldLink h3 h2
  have bf : 32768*(48*f+2)=19683*b+155881 := foldLink h4 be
  clear h2 h3 h4 be
  rcases h1 with ⟨_,x⟩|⟨_,x⟩
  · exact .inl (residue a f 1946428 (by decide) hf (joinFirst 1946428 76 x bf (by decide)))
  · exact .inr (residue a f 1946429 (by decide) hf (joinFirst 1946429 49 x bf (by decide)))

theorem from_suffix (v k : Nat) (g : Suffix (orbit (B.at v) k))
    (eq : orbit (A.at v) k + 6 = orbit (B.at v) k)
    (hb : 174*orbit (B.at v) k ≤ org (T v))
    (get : Get (org (T v))) : Transfer (org (T v)) := by
  exact Q19AsyncRestore.complete v get (at_meet v k (suffix_guard g) eq hb get)
end LastEvenCover
