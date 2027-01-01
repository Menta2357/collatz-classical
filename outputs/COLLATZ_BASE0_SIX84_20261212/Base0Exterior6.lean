import CollatzResidualBase0Inversion95

namespace Base0Exterior6

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def a (j : Nat) := 6+96*j
def u (j : Nat) := 1+24*j
def L (j : Nat) := 290+4096*j
def t (j : Nat) := 34+512*j
def v (j : Nat) := 40+576*j
def r (j : Nat) := 5+81*j
def s (j : Nat) := 23+324*j

def Outside6 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬CollatzResidualBase0Inversion95.Nexo i →
    ¬CollatzResidualBase0Inversion95.Monks i →
    ¬(∃ j, i=6+96*j) → Transfer i

private theorem fromOutside (rem : Outside6) {i : Nat}
    (low : LowRank i) (eligible : Eligible0 i)
    (no6 : i%32≠6) (no15 : i%32≠15)
    (no20 : i%32≠20) (no28 : i%32≠28) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · apply rem i low eligible
    · exact fun hit => no28 (support32 hit)
    · exact no15
    · exact direct
    · rintro ⟨k,eq⟩
      apply no20
      rw [eq]
      omega
    · rintro ⟨k,eq⟩
      apply no20
      rw [eq]
      omega
    · rintro ⟨k,eq⟩
      apply no6
      rw [eq]
      omega

private theorem prefix_not6 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (hit : i%32=6) : False := by
  cases pre <;> omega

theorem a_notDirect (j : Nat) : ¬Base0Direct27.Direct (a j) := by
  rintro ⟨_,_,_,_,pre,_,_,_⟩
  exact prefix_not6 pre (by unfold a; omega)

theorem fresh (j : Nat) :
    LowRank (a j) ∧ Eligible0 (a j) ∧ ¬Removed (a j) ∧
    a j%32≠15 ∧ ¬Base0Direct27.Direct (a j) ∧
    ¬CollatzResidualBase0Inversion95.Nexo (a j) ∧
    ¬CollatzResidualBase0Inversion95.Monks (a j) ∧
    (∃ k, a j=6+96*k) := by
  have outside := CollatzResidualBase0Inversion95.six_outside j
  refine ⟨⟨3,1+12*j,by decide,by omega,by unfold a; omega⟩, ?_, ?_, ?_,
    a_notDirect j, outside.1, outside.2, ⟨j,rfl⟩⟩
  · refine ⟨by unfold a; omega,by unfold a; omega,?_⟩
    unfold a
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · intro hit
    have phase := support32 hit
    unfold a at phase
    omega
  · unfold a
    omega

theorem u_transfer (rem : Outside6) (j : Nat) : Transfer (u j) := by
  apply fromOutside rem
  · exact ⟨0,3+24*j,by decide,by omega,by unfold u; omega⟩
  · refine ⟨by unfold u; omega,by unfold u; omega,?_⟩
    unfold u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,d,eq,book,_⟩)
    · omega
    · have even : 81*b+25 = 32*(4^k*d) := by
        calc
          81*b+25 = 32*4^k*d := book
          _ = 32*(4^k*d) := by ac_rfl
      omega
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega

theorem L_transfer (rem : Outside6) (j : Nat) (phase : j%3≠0) : Transfer (L j) := by
  apply fromOutside rem
  · exact ⟨2,73+1024*j,by decide,by omega,by unfold L; omega⟩
  · refine ⟨by unfold L; omega,by unfold L; omega,?_⟩
    unfold L
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold L; omega
  · unfold L; omega
  · unfold L; omega
  · unfold L; omega

theorem t_transfer (rem : Outside6) (j : Nat) (phase : j%3≠2) : Transfer (t j) := by
  apply fromOutside rem
  · exact ⟨2,9+128*j,by decide,by omega,by unfold t; omega⟩
  · refine ⟨by unfold t; omega,by unfold t; omega,?_⟩
    unfold t
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold t; omega
  · unfold t; omega
  · unfold t; omega
  · unfold t; omega

theorem v_transfer (rem : Outside6) (j : Nat) : Transfer (v j) := by
  apply fromOutside rem
  · exact ⟨1,21+288*j,by decide,by omega,by unfold v; omega⟩
  · refine ⟨by unfold v; omega,by unfold v; omega,?_⟩
    unfold v
    rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,_,_,eq,_,_⟩)
    · have even : 9*b+1 = 2*(4^k*d) := by
        calc
          9*b+1 = 2*4^k*d := book
          _ = 2*(4^k*d) := by ac_rfl
      omega
    · omega
  · unfold v; omega
  · unfold v; omega
  · unfold v; omega
  · unfold v; omega

theorem xa_xu (j : Nat) : Path (X (a j)) 2 (X (u j)) 0 0 "EE" := by
  have book : Path 20 2 5 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (a j) = 20+288*j by unfold X a; omega,
      show X (u j) = 5+72*j by unfold X u; omega]
  exact liftAffine (z:=72) book (by decide) (by decide) j

theorem xL_yu (j : Nat) : Path (X (L j)) 9 (Y (u j)) 3 520 "EEEOEEOEO" := by
  have book : Path 872 9 47 3 520 "EEEOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (L j) = 872+12288*j by unfold X L; omega,
      show Y (u j) = 47+648*j by unfold Y u; omega]
  exact liftAffine (z:=24) book (by decide) (by decide) j

theorem xL_xs (j : Nat) : Path (X (L j)) 10 (X (s j)) 4 2072 "EEEOEEOEOO" := by
  have book : Path 872 10 71 4 2072 "EEEOEEOEOO" := by
    unfold Path; decide +kernel
  rw [show X (L j) = 872+12288*j by unfold X L; omega,
      show X (s j) = 71+972*j by unfold X s; omega]
  exact liftAffine (z:=12) book (by decide) (by decide) j

theorem yL_s (j : Nat) : Path (Y (L j)) 10 (s j) 1 2 "EOEEEEEEEE" := by
  have book : Path 7850 10 23 1 2 "EOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (L j) = 7850+110592*j by unfold Y L; omega,
      show s j = 23+324*j by unfold s; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem xv_s (j : Nat) : Path (X (v j)) 4 (s j) 1 2 "EOEE" := by
  have book : Path 122 4 23 1 2 "EOEE" := by
    unfold Path; decide +kernel
  rw [show X (v j) = 122+1728*j by unfold X v; omega,
      show s j = 23+324*j by unfold s; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem xt_xa (j : Nat) : Path (X (t j)) 4 (X (a j)) 1 8 "EEEO" := by
  have book : Path 104 4 20 1 8 "EEEO" := by
    unfold Path; decide +kernel
  rw [show X (t j) = 104+1536*j by unfold X t; omega,
      show X (a j) = 20+288*j by unfold X a; omega]
  exact liftAffine (z:=96) book (by decide) (by decide) j

theorem yt_xr (j : Nat) : Path (Y (t j)) 9 (X (r j)) 2 262 "EOEEEEEEO" := by
  have book : Path 938 9 17 2 262 "EOEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (t j) = 938+13824*j by unfold Y t; omega,
      show X (r j) = 17+243*j by unfold X r; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem xv_xxr (j : Nat) : Path (X (v j)) 6 (X (X (r j))) 3 98 "EOEEOO" := by
  have book : Path 122 6 53 3 98 "EOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (v j) = 122+1728*j by unfold X v; omega,
      show X (X (r j)) = 53+729*j by unfold X r; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem yv_yr (j : Nat) : Path (Y (v j)) 6 (Y (r j)) 2 20 "EEOOEE" := by
  have book : Path 1100 6 155 2 20 "EEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (v j) = 1100+15552*j by unfold Y v; omega,
      show Y (r j) = 155+2187*j by unfold Y r; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem ya_yr (j : Nat) : Path (Y (a j)) 5 (Y (r j)) 3 46 "EOOEO" := by
  have book : Path 182 5 155 3 46 "EOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (a j) = 182+2592*j by unfold Y a; omega,
      show Y (r j) = 155+2187*j by unfold Y r; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem dyadicFactor (n : Nat) (positive : 0<n) :
    ∃ h c : Nat, c%2=1 ∧ n=2^h*c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,odd,by simp⟩
    · obtain ⟨h,c,hc,eq⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨h+1,c,hc,?_⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2*(2^h*c) := by rw [eq]
        _ = 2^(h+1)*c := by rw [Nat.pow_succ]; ac_rfl

private theorem phaseEither (h c : Nat) (odd : c%2=1) :
    (3^(h+2)*c)%4=3 ∨ (3^h*(3*c))%4=3 := by
  have powodd : (3^h)%2=1 := by simp [Nat.pow_mod]
  have dodd : (3^h*c)%2=1 := by
    rw [Nat.mul_mod, powodd, odd]
  have eqA : 3^(h+2)*c = 9*(3^h*c) := by
    rw [Nat.pow_add, show (3:Nat)^2=9 by decide]
    ac_rfl
  have eqB : 3^h*(3*c) = 3*(3^h*c) := by ac_rfl
  rw [eqA, eqB]
  omega

private theorem suffixConverges {x h c : Nat}
    (entry : x+1=2^h*c) (odd : c%2=1) (phase : (3^h*c)%4=3) :
    Converges (3*x+2) ↔ Converges x := by
  obtain ⟨large,small⟩ := Base0Direct27.suffixBooks entry odd phase
  constructor
  · intro hx
    have reached := (converges_shift _ (h+2)).mpr hx
    rw [large.1] at reached
    exact (converges_shift _ (h+2)).mp (by rwa [small.1])
  · intro hx
    have reached := (converges_shift _ (h+2)).mpr hx
    rw [small.1] at reached
    exact (converges_shift _ (h+2)).mp (by rwa [large.1])

private theorem xL_from_u (rem : Outside6) (j : Nat)
    (hx : Converges (X (a j))) : Converges (X (L j)) := by
  have atU := (converges_shift _ 2).mpr hx
  rw [(xa_xu j).1] at atU
  have atYU := u_transfer rem j atU
  exact (converges_shift _ 9).mp (by rwa [(xL_yu j).1])

private theorem finish_from_L (rem : Outside6) (j : Nat)
    (hL : Transfer (L j)) (hxL : Converges (X (L j))) :
    Converges (Y (a j)) := by
  have atYL := hL hxL
  have reachedS := (converges_shift _ 10).mpr atYL
  rw [(yL_s j).1] at reachedS
  have hxV : Converges (X (v j)) :=
    (converges_shift _ 4).mp (by rwa [(xv_s j).1])
  have atYV := v_transfer rem j hxV
  have reachedR := (converges_shift _ 6).mpr atYV
  rw [(yv_yr j).1] at reachedR
  exact (converges_shift _ 5).mp (by rwa [(ya_yr j).1])

private theorem L_direct (j h c : Nat)
    (entryD : 6+81*j=2^h*c) (odd : c%2=1)
    (phase : (3^(h+2)*c)%4=3) : Transfer (L j) := by
  have entryS : s j+1=2^(h+2)*c := by
    calc
      s j+1 = 4*(6+81*j) := by unfold s; omega
      _ = 4*(2^h*c) := by rw [entryD]
      _ = 2^(h+2)*c := by
        rw [Nat.pow_add, show (2:Nat)^2=4 by decide]
        ac_rfl
  intro hx
  have reached := (converges_shift _ 10).mpr hx
  rw [(xL_xs j).1] at reached
  change Converges (3*s j+2) at reached
  have hs : Converges (s j) :=
    (suffixConverges entryS odd phase).mp reached
  exact (converges_shift _ 10).mp (by rwa [(yL_s j).1])

private theorem xR_from_t (rem : Outside6) (j : Nat) (phase : j%3≠2)
    (hx : Converges (X (a j))) : Converges (X (r j)) := by
  have hxt : Converges (X (t j)) :=
    (converges_shift _ 4).mp (by rwa [(xt_xa j).1])
  have hyt := t_transfer rem j phase hxt
  have reached := (converges_shift _ 9).mpr hyt
  rwa [(yt_xr j).1] at reached

private theorem finish_from_r (rem : Outside6) (j h c : Nat)
    (entryD : 6+81*j=2^h*c) (odd : c%2=1)
    (phase : (3^h*(3*c))%4=3)
    (hxR : Converges (X (r j))) : Converges (Y (a j)) := by
  have entryXR : X (r j)+1=2^h*(3*c) := by
    calc
      X (r j)+1 = 3*(6+81*j) := by unfold X r; omega
      _ = 3*(2^h*c) := by rw [entryD]
      _ = 2^h*(3*c) := by ac_rfl
  have odd3 : (3*c)%2=1 := by omega
  have hxxr := (suffixConverges entryXR odd3 phase).mpr hxR
  change Converges (X (X (r j))) at hxxr
  have hxV : Converges (X (v j)) :=
    (converges_shift _ 6).mp (by rwa [(xv_xxr j).1])
  have atYV := v_transfer rem j hxV
  have reachedR := (converges_shift _ 6).mpr atYV
  rw [(yv_yr j).1] at reachedR
  exact (converges_shift _ 5).mp (by rwa [(ya_yr j).1])

theorem transfer (rem : Outside6) (j : Nat) : Transfer (a j) := by
  intro hx
  by_cases goodL : j%3≠0
  · exact finish_from_L rem j (L_transfer rem j goodL) (xL_from_u rem j hx)
  have zero : j%3=0 := by omega
  obtain ⟨h,c,odd,entryD⟩ := dyadicFactor (6+81*j) (by omega)
  rcases phaseEither h c odd with first | second
  · exact finish_from_L rem j (L_direct j h c entryD odd first)
      (xL_from_u rem j hx)
  · exact finish_from_r rem j h c entryD odd second
      (xR_from_t rem j (by omega) hx)

theorem transfer_class (rem : Outside6) (i : Nat)
    (member : ∃ j, i=6+96*j) : Transfer i := by
  obtain ⟨j,rfl⟩ := member
  exact transfer rem j

end Base0Exterior6
