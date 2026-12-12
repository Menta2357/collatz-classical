import K2DoubleShadow46
import K2LongParameter

namespace K2DoubleShadow46R5

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Variable620

def a (s : Nat) := 2259 + 8192*s
def u (s : Nat) := 82903337907320 + 300578991243264*s
def p (s : Nat) := 3278891782467 + 11888133931008*s
def q (s : Nat) := 738583682491 + 2677850419968*s
def terminal (s : Nat) := 2103232439594 + 7625597484987*s

theorem original (s : Nat) :
    K2DoubleShadow46.t (a s) = 144605 + 524288*s ∧
    u s = Base65K2.originalIndex (K2DoubleShadow46.t (a s)) ∧
    Y (u s) = K2DoubleShadow46.y (a s) := by
  have ht : K2DoubleShadow46.t (a s) = 144605 + 524288*s := by
    unfold K2DoubleShadow46.t a
    omega
  have hi := Base65K2.inputValue (K2DoubleShadow46.t (a s))
  rw [ht] at hi
  unfold Y at hi
  refine ⟨ht, ?_, ?_⟩
  · rw [ht]
    unfold u
    omega
  · unfold Y u K2DoubleShadow46.y a
    omega

theorem phase185 (s : Nat) :
    K2DoubleShadow46.x (a s)+1 = 2^5*q s ∧ q s%2=1 ∧
    K2DoubleShadow46.g 5 (q s)%256=185 ∧
    K2DoubleShadow46.finish 5 (q s)=terminal s := by
  have phase : (27*q s)%256=185 := by unfold q; omega
  have prephase : (27*q s-1+1)%256=185 := by unfold q; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K2DoubleShadow46.x a q
    simp only [Nat.reducePow]
    omega
  · unfold q
    omega
  · simpa only [K2DoubleShadow46.g, Nat.reduceSub, Nat.reducePow] using phase
  · unfold K2DoubleShadow46.finish K2DoubleShadow46.g K2DoubleShadow46.z
    simp only [Nat.reduceSub, Nat.reducePow, prephase, if_true]
    unfold q terminal
    omega

set_option maxHeartbeats 600000 in
theorem exactParameter (j w : Nat) :
    K2DoubleShadow46.x j+1=2^5*w ∧ w%2=1 ∧ K2DoubleShadow46.g 5 w%256=185 ↔
      ∃ s, j=a s ∧ w=q s := by
  constructor
  · rintro ⟨entry, _, guard⟩
    have hg : (27*w)%256=185 := by
      simpa only [K2DoubleShadow46.g, Nat.reduceSub, Nat.reducePow] using guard
    have hq : (19*(27*w))%256=(19*185)%256 := by
      calc
        _ = ((19%256)*((27*w)%256))%256 := Nat.mul_mod ..
        _ = ((19%256)*(185%256))%256 := by rw [hg]
        _ = _ := (Nat.mul_mod ..).symm
    rw [show 19*(27*w)=256*(2*w)+w by omega, Nat.mul_add_mod] at hq
    have hq' : w%256=187 := hq
    have hxm : (K2DoubleShadow46.x j+1)%8192=5984 := by
      rw [entry, show w=256*(w/256)+187 by omega]
      rw [show 2^5*(256*(w/256)+187)=8192*(w/256)+5984 by omega, Nat.mul_add_mod]
    have hx : (5591+4787*j)%8192=5984 := by
      rw [show K2DoubleShadow46.x j+1=8192*(578607+1276898*j)+(5591+4787*j) by
        unfold K2DoubleShadow46.x; omega, Nat.mul_add_mod] at hxm
      exact hxm
    have hm : (3195*(5591+4787*j))%8192=(3195*5984)%8192 := by
      calc
        _ = ((3195%8192)*((5591+4787*j)%8192))%8192 := Nat.mul_mod ..
        _ = ((3195%8192)*(5984%8192))%8192 := by rw [hx]
        _ = _ := (Nat.mul_mod ..).symm
    rw [show 3195*(5591+4787*j)=8192*(2180+1867*j)+(4685+j) by omega,
        Nat.mul_add_mod] at hm
    change (4685+j)%8192=6944 at hm
    have hj : j%8192=2259 := by
      clear entry guard hg hq hq' hxm hx
      omega
    have hja : j=a (j/8192) := by
      clear entry guard hg hq hq' hxm hx hm
      unfold a
      omega
    refine ⟨j/8192, hja, ?_⟩
    rw [hja] at entry
    have eq := (phase185 (j/8192)).1
    clear guard hg hq hq' hxm hx hm hj hja
    omega
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨(phase185 s).1, (phase185 s).2.1, (phase185 s).2.2.1⟩

theorem origin (s : Nat) : LowRank (u s) ∧ Eligible65 (u s) := by
  rw [show u s=308+324*(255874499713+927712935936*s) by unfold u; omega]
  exact rankOne65Eligible _

theorem disjoint (s : Nat) :
    (¬ ∃ j, u s = K2Transfer16.u j) ∧
    (¬ ∃ h, u s = K2D12LowResidual.u h) ∧
    (¬ ∃ t, t%4096=3293 ∧ u s=Base65K2.originalIndex t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, h⟩
    unfold u K2Transfer16.u at h
    omega
  · rintro ⟨j, h⟩
    rw [K2D12LowResidual.u_value] at h
    unfold u at h
    omega
  · intro h
    obtain ⟨j, h⟩ := (K2LongParameter.family_iff_parameter (u s)).mpr h
    unfold u K2LongLowResidual.U at h
    omega

theorem auxiliary (s : Nat) : p s < u s ∧ LowRank (p s) ∧ Eligible0 (p s) := by
  have rank : (p s+2)%2=1 := by unfold p; omega
  have four : p s%4=3 := by unfold p; omega
  have three : (p s+1)%3=1 := by unfold p; omega
  have eight : (p s+1)%8=4 := by unfold p; omega
  refine ⟨by unfold p u; omega, ⟨0,p s+2,by decide,rank,by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨k, h⟩
    omega
  · rintro ⟨k, h⟩
    omega
  · rintro (⟨j,_,_,h,_,_⟩ | ⟨j,_,_,h,_,_⟩) <;> omega

theorem sourcePrice (s : Nat) :
    Y (p s) < K2DoubleShadow46.m (a s) ∧ K2DoubleShadow46.m (a s) < Y (u s) := by
  unfold Y p K2DoubleShadow46.m a u
  omega

theorem pathM (s : Nat) :
    Path (K2DoubleShadow46.m (a s)) 21 (terminal s) 7 1257280
      "EEEEEEOEOOOOOEEEEEEEO" := by
  have base : Path 2016825842321984 21 2103232439594 7 1257280
      "EEEEEEOEOOOOOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show K2DoubleShadow46.m (a s) = 2016825842321984+2^21*(3486784401*s) by
        unfold K2DoubleShadow46.m a; omega,
      show terminal s = 2103232439594+3^7*(3486784401*s) by unfold terminal; omega]
  exact liftPath base _

theorem pathY (s : Nat) :
    Path (Y (u s)) 37 (terminal s) 17 82874051788
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEEEOOOEE" := by
  have base : Path 2238390123497660 37 2103232439594 17 82874051788
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (u s) = 2238390123497660+2^37*(59049*s) by unfold Y u; omega,
      show terminal s = 2103232439594+3^17*(59049*s) by unfold terminal; omega]
  exact liftPath base _

theorem pathX (s : Nat) :
    Path (X (u s)) 11 (X (p s)) 4 2422 "EOEEEEOEOEO" := by
  have base : Path 248710013721962 11 9836675347403 4 2422 "EOEEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (u s) = 248710013721962+2^11*(440301256704*s) by unfold X u; omega,
      show X (p s) = 9836675347403+3^4*(440301256704*s) by unfold X p; omega]
  exact liftPath base _

theorem pathAux (s : Nat) :
    Path (Y (p s)) 26 (terminal s) 13 20434049
      "OEEEOOOEOOOOOOOEEEOEEEEOEE" := by
  have base : Path 88530078126629 26 2103232439594 13 20434049
      "OEEEOOOEOOOOOOOEEEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (p s) = 88530078126629+2^26*(4782969*s) by unfold Y p; omega,
      show terminal s = 2103232439594+3^13*(4782969*s) by unfold terminal; omega]
  exact liftPath base _

theorem transferOfSmaller (s : Nat)
    (smaller : ∀ i, i < u s → LowRank i → Eligible0 i → Transfer i) :
    Transfer (u s) := by
  intro hx
  obtain ⟨lt, rank, eligible⟩ := auxiliary s
  have hp := (converges_shift _ 11).mpr hx
  rw [(pathX s).1] at hp
  have hf := (converges_shift _ 26).mpr (smaller _ lt rank eligible hp)
  rw [(pathAux s).1, ← (pathY s).1] at hf
  exact (converges_shift _ 37).mp hf

theorem transferOfLow0 (base : LowResidual0) (s : Nat) : Transfer (u s) :=
  transferOfSmaller s (fun i _ => base i)

theorem transferOfParameter (base : LowResidual0) (t : Nat)
    (phase : t%524288=144605) : Transfer (Base65K2.originalIndex t) := by
  have ht := (original (t/524288)).1
  have h : t=K2DoubleShadow46.t (a (t/524288)) := by omega
  rw [h, ← (original (t/524288)).2.1]
  exact transferOfLow0 base _

end K2DoubleShadow46R5
