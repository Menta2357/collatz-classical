import CollatzResidualBase0Rank0A11855
namespace A1563History
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open Base0Direct27 (Book oddCost oddPrefix)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def seed (t : Nat) := 1358689062181189147+3541774862152233910272*t
def w (t : Nat) := 9327801864199177+24315330918113857602*t

theorem fromPath {x j z s B : Nat} {w : String}
    (p : Path x j z s B w) : Book x j z s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

theorem compose {x y z j k s t B D : Nat}
    (p : Book x j y s B) (q : Book y k z t D) :
    Book x (j+k) z (s+t) (3^t*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy], by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩


theorem hx69 (t : Nat) :
    Path (X (seed t)) 69 (2187*w t-7) 45 190135173274683475077655 "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEOEEEEOOOOOEEEOOOOOOOOOEOOOEOOEOOEO" := by
  have base : Path 4076067186543567443 69 20399902677003600092 45 190135173274683475077655 "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEOEEEEOOOOOEEEOOOOOOOOOEOOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show X (seed t)=4076067186543567443+10625324586456701730816*t by unfold X seed; omega,
      show 2187*w t-7=20399902677003600092+53177628717915006575574*t by unfold w; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem hy69 (t : Nat) :
    Path (Y (seed t)) 69 (w t) 36 88527997262188084355 "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEEEOOOOOOOOEOEEEEOOOOOOEEOEOEEEEEEE" := by
  have base : Path 36684604678892106989 69 9327801864199177 36 88527997262188084355 "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEEEOOOOOOOOEOEEEEOOOOOOEEOEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (seed t)=36684604678892106989+95627921278110315577344*t by unfold Y seed; omega,
      show w t=9327801864199177+24315330918113857602*t by unfold w; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem first38 (t : Nat) (ht : 0<t) :
    Path (2187*(2^38*t-1)-7) 38 (3^24*t-1) 17 8455610678 "EOOOEEOOEEEEEOOOOOOEOOEEOOEEOEEOEEEEEE" := by
  have base : Path 601157982484334 38 282429536480 17 8455610678 "EOOOEEOOEEEEEOOOOOOEOOEEOOEEOEEOEEEEEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show 2187*(2^38*(j+1)-1)-7=601157982484334+601157982486528*j by simp only [Nat.reducePow]; omega,
      show 3^24*(j+1)-1=282429536480+282429536481*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem hi82 (t : Nat) (ht : 0<t) :
    Path (3^14*(2^82*t-1)-1) 82 (3^55*t-34) 41 10035336014526988481916974 "EOOEEEOOEEEEOOOEOEEEOEOOEEOOOOEOEEOEOEEEOOEOEOOEEOEOEOOOOOOEEEEOEOEOEEOEEOOOEOOOEE" := by
  have base : Path 23129018874065453156460890883206 82 174449211009120179071170473 41 10035336014526988481916974 "EOOEEEOOEEEEOOOEOEEEOEOOEEOOOOEOEEOEOEEEOOEOEOOEEOEOEOOOOOOEEEEOEOEOEEOEEOOOEOOOEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show 3^14*(2^82*(j+1)-1)-1=23129018874065453156460890883206+23129018874065453156460895666176*j by simp only [Nat.reducePow]; omega,
      show 3^55*(j+1)-34=174449211009120179071170473+174449211009120179071170507*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem hi78 (t : Nat) (ht : 0<t) :
    Path (3^14*(2^78*t-1)-1) 78 (3^53*t-61) 39 947130971112078001503806 "EOOEEEOOEEEEOOOEOEEEOEOOEEOOOOEOEEOEOEEEOOEOEOOEEOEOEOOOOOOEEEEOEOEOEEOEEOOOEO" := by
  have base : Path 1445563679629090822278801196166 78 19383245667680019896796662 39 947130971112078001503806 "EOOEEEOOEEEEOOOEOEEEOEOOEEOOOOEOEEOEOEEEOOEOEOOEEOEOEOOOOOOEEEEOEOEOEEOEEOOOEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show 3^14*(2^78*(j+1)-1)-1=1445563679629090822278801196166+1445563679629090822278805979136*j by simp only [Nat.reducePow]; omega,
      show 3^53*(j+1)-61=19383245667680019896796662+19383245667680019896796723*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem cycle11 (t : Nat) (ht : 0<t) :
    Path (2^11*t-34) 11 (3^7*t-34) 7 4726 "EOOOOEOOOEE" := by
  have base : Path 2014 11 2153 7 4726 "EOOOOEOOOEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show 2^11*(j+1)-34=2014+2048*j by simp only [Nat.reducePow]; omega,
      show 3^7*(j+1)-34=2153+2187*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1) base (by decide) (by decide) j
/-- Exact additive composition of two books. -/
def join (j b o c : Nat) := 3^o*b+2^j*c

theorem half (t : Nat) : Book (2*t) 1 t 0 0 := by
  have p : Path 0 1 0 0 0 "E" := by unfold Path; decide +kernel
  simpa only [Nat.zero_add, Nat.pow_zero, Nat.pow_one, Nat.one_mul] using
    fromPath (Base0Variable620.liftPath p t)

theorem low (k z : Nat) (hz : 0<z) :
    Book (2^(k+1)*z-2) (k+1) (3^k*z-1) k (2*oddCost k) := by
  have h := compose (half (2^k*z-1)) (fromPath (oddPrefix k z hz))
  rw [show 2^(k+1)*z-2=2*(2^k*z-1) by
        rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]; omega]
  rw [Nat.add_comm 1 k] at h
  simpa only [Nat.zero_add, Nat.mul_zero, Nat.pow_one] using h

def cycleCost : Nat → Nat
 | 0 => 0
 | J+1 => join 11 4726 (7*J) (cycleCost J)

theorem turns (J c : Nat) (hc : 0<c) :
    Book (2^(11*J)*c-34) (11*J) (3^(7*J)*c-34) (7*J) (cycleCost J) := by
  induction J generalizing c with
  | zero => simp [Book, orbit, oddCount, additive, cycleCost]
  | succ J ih =>
    have p := fromPath (cycle11 (2^(11*J)*c) (Nat.mul_pos (Nat.pow_pos (by decide)) hc))
    have q := ih (3^7*c) (Nat.mul_pos (by decide) hc)
    rw [show 2^(11*J)*(3^7*c) = 3^7*(2^(11*J)*c) by ac_rfl] at q
    have result := compose p q
    rw [show 2^(11*(J+1))*c=2^11*(2^(11*J)*c) by
          rw [show 11*(J+1)=11+11*J by omega, Nat.pow_add, Nat.mul_assoc],
        show 3^(7*(J+1))*c=3^(7*J)*(3^7*c) by
          rw [show 7*(J+1)=7*J+7 by omega, Nat.pow_add, Nat.mul_assoc],
        show 11*(J+1)=11+11*J by omega, show 7*(J+1)=7+7*J by omega]
    exact result

def xCost (r : Nat) :=
  join 69 190135173274683475077655 (17+(r-38))
    (join 38 8455610678 (r-38) (oddCost (r-38)))

def yCost (r : Nat) := join 69 88527997262188084355 r (oddCost r)

theorem originalX (t r d : Nat) (hr : 38≤r) (hd : 0<d) (hw : w t+1=2^r*d) :
    Book (X (seed t)) (69+r) (3^(r-14)*d-1) (45+(17+(r-38))) (xCost r) := by
  have p := fromPath (hx69 t)
  have link : w t=2^38*(2^(r-38)*d)-1 := by
    have hh : 2^r*d=2^38*(2^(r-38)*d) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show 38+(r-38)=r by omega]
    omega
  rw [link] at p
  have f := fromPath (first38 (2^(r-38)*d) (Nat.mul_pos (Nat.pow_pos (by decide)) hd))
  have g := fromPath (oddPrefix (r-38) (3^24*d) (Nat.mul_pos (by decide) hd))
  rw [show 2^(r-38)*(3^24*d)=3^24*(2^(r-38)*d) by ac_rfl,
      show 3^(r-38)*(3^24*d)=3^(r-14)*d by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show r-38+24=r-14 by omega]] at g
  have result := compose p (compose f g)
  rw [show 38+(r-38)=r by omega] at result
  exact result

theorem originalY (t r d : Nat) (hd : 0<d) (hw : w t+1=2^r*d) :
    Book (Y (seed t)) (69+r) (3^r*d-1) (36+r) (yCost r) := by
  have p := fromPath (hy69 t)
  rw [show w t=2^r*d-1 by omega] at p
  exact compose p (fromPath (oddPrefix r d hd))

def highCost (J : Nat) := join 82 10035336014526988481916974 (7*J) (cycleCost J)

theorem high (J z : Nat) (hz : 0<z) :
    Book (3^14*(2^(82+11*J)*z-1)-1) (82+11*J) (3^(55+7*J)*z-34)
      (41+7*J) (highCost J) := by
  have p := fromPath (hi82 (2^(11*J)*z) (Nat.mul_pos (Nat.pow_pos (by decide)) hz))
  have q := turns J (3^55*z) (Nat.mul_pos (by decide) hz)
  rw [show 2^(11*J)*(3^55*z)=3^55*(2^(11*J)*z) by ac_rfl,
      show 3^(7*J)*(3^55*z)=3^(55+7*J)*z by rw [Nat.pow_add]; ac_rfl] at q
  rw [Nat.pow_add 2 82, Nat.mul_assoc (2^82)]
  exact compose p q

end A1563History
