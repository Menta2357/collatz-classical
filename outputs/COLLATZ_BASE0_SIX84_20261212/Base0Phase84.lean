import CollatzResidualBase0Inversion95

namespace Base0Phase84

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Inversion95 (Nexo Monks)
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 240000

def Outside : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → Transfer i

private theorem meet {x y z j k s t costX costY : Nat} {wordX wordY : String}
    (left : Path x j z s costX wordX) (right : Path y k z t costY wordY) :
    Converges x ↔ Converges y := by
  have hx := converges_shift x j
  have hy := converges_shift y k
  rw [left.1] at hx
  rw [right.1] at hy
  exact hx.symm.trans hy

private theorem transport {a u v : Nat}
    (left : Converges (X a) ↔ Converges (X u))
    (middle : Converges (Y u) ↔ Converges (X v))
    (right : Converges (Y v) ↔ Converges (Y a))
    (hu : Transfer u) (hv : Transfer v) : Transfer a :=
  fun ha => right.mp (hv (middle.mp (hu (left.mp ha))))

private theorem pay (outside : Outside) {i : Nat} (low : LowRank i)
    (eligible : Eligible0 i) (no6 : i%32≠6) (no15 : i%32≠15)
    (no20 : i%32≠20) (no28 : i%32≠28) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · refine outside i low eligible (fun h => no28 (support32 h)) no15 direct ?_ ?_ ?_ ?_
    · rintro ⟨t, eq⟩
      exact no20 (by omega)
    · rintro ⟨t, eq⟩
      exact no20 (by omega)
    · rintro ⟨t, eq⟩
      exact no6 (by omega)
    · intro eq
      exact no20 (by omega)

private theorem rankZero {i : Nat} (odd : i%2=1) : LowRank i :=
  ⟨0, i+2, by decide, by omega, by simp⟩

private theorem noNeighborsThree {i : Nat} (three : i%4=3) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega

private theorem noNeighborsFive {i : Nat} (five : i%32=5) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,d,eq,guard,_⟩)
  · omega
  · rw [Nat.mul_assoc] at guard
    omega

theorem normalReserve (j : Nat) : 8192 ∣ 63+96*j+1 ↔ j%256=170 := by
  constructor
  · rintro ⟨d, hd⟩
    have eq : 256*(1+2*j)+(j+86)=256*(171*d) := by omega
    have reduced : (256*(1+2*j)+(j+86))%256=(256*(171*d))%256 :=
      congrArg (fun n : Nat => n%256) eq
    rw [Nat.mul_add_mod_self_left, Nat.mul_mod_right] at reduced
    omega
  · intro h
    exact ⟨2+3*(j/256), by omega⟩

-- Affine books from LIBROS.json, in its given order.
theorem regularAX (j : Nat) :
    Path (X (84+128*j)) 2 (191+288*j) 1 2 "EO" := by
  have book : Path 254 2 191 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (84+128*j) = 254+384*j by unfold X; omega]
  exact liftAffine (z:=96) book (by decide) (by decide) j

theorem regularVX (j : Nat) :
    Path (X (339+512*j)) 4 (1721+2592*j) 3 23 "OOEO" := by
  have book : Path 1019 4 1721 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (339+512*j) = 1019+1536*j by unfold X; omega]
  exact liftAffine (z:=96) book (by decide) (by decide) j

theorem regularVY (j : Nat) :
    Path (Y (339+512*j)) 7 (215+324*j) 1 1 "OEEEEEE" := by
  have book : Path 9173 7 215 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (339+512*j) = 9173+13824*j by unfold Y; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem regularAY (j : Nat) :
    Path (Y (84+128*j)) 5 (215+324*j) 1 16 "EEEEO" := by
  have book : Path 2288 5 215 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show Y (84+128*j) = 2288+3456*j by unfold Y; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem exceptionAX (j : Nat) :
    Path (X (21844+32768*j)) 5 (165887+248832*j) 4 130 "EOOOO" := by
  have book : Path 65534 5 165887 4 130 "EOOOO" := by unfold Path; decide +kernel
  rw [show X (21844+32768*j) = 65534+98304*j by unfold X; omega]
  exact liftAffine (z:=3072) book (by decide) (by decide) j

theorem exceptionUX (j : Nat) :
    Path (X (4194277+6291456*j)) 11 (165887+248832*j) 3 85 "OEOEEEOEEEE" := by
  have book : Path 12582833 11 165887 3 85 "OEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (4194277+6291456*j) = 12582833+18874368*j by unfold X; omega]
  exact liftAffine (z:=9216) book (by decide) (by decide) j

theorem exceptionUY (j : Nat) :
    Path (Y (4194277+6291456*j)) 13 (1119737+1679616*j) 4 85 "OOEOOEEEEEEEE" := by
  have book : Path 113245499 13 1119737 4 85 "OOEOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4194277+6291456*j) = 113245499+169869312*j by unfold Y; omega]
  exact liftAffine (z:=20736) book (by decide) (by decide) j

theorem exceptionVX (j : Nat) :
    Path (X (524283+786432*j)) 10 (1119737+1679616*j) 6 2309 "OOEEOEOOEO" := by
  have book : Path 1572851 10 1119737 6 2309 "OOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (524283+786432*j) = 1572851+2359296*j by unfold X; omega]
  exact liftAffine (z:=2304) book (by decide) (by decide) j

theorem exceptionVY (j : Nat) :
    Path (Y (524283+786432*j)) 10 (124415+186624*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 14155661 10 124415 2 11 "OEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (524283+786432*j) = 14155661+21233664*j by unfold Y; omega]
  exact liftAffine (z:=20736) book (by decide) (by decide) j

theorem exceptionAY (j : Nat) :
    Path (Y (21844+32768*j)) 7 (124415+186624*j) 3 304 "EEEEOOO" := by
  have book : Path 589808 7 124415 3 304 "EEEEOOO" := by unfold Path; decide +kernel
  rw [show Y (21844+32768*j) = 589808+884736*j by unfold Y; omega]
  exact liftAffine (z:=6912) book (by decide) (by decide) j

private theorem regularU (outside : Outside) (j : Nat) (branch : j%256≠170) :
    Transfer (63+96*j) := by
  apply pay outside (rankZero (by omega))
  · exact ⟨by omega, fun h => branch ((normalReserve j).mp h), noNeighborsThree (by omega)⟩
  all_goals omega

private theorem regularV (outside : Outside) (j : Nat) (ternary : ¬3 ∣ 84+128*j+1) :
    Transfer (339+512*j) := by
  apply pay outside (rankZero (by omega))
  · refine ⟨?_, by omega, noNeighborsThree (by omega)⟩
    intro h
    apply ternary
    obtain ⟨d, eq⟩ := h
    have ge : 85+128*j≤d := by omega
    exact ⟨d-(85+128*j), by omega⟩
  all_goals omega

private theorem exceptionalU (outside : Outside) (k : Nat) :
    Transfer (4194277+6291456*k) := by
  apply pay outside (rankZero (by omega))
  · exact ⟨by omega, by omega, noNeighborsFive (by omega)⟩
  all_goals omega

private theorem exceptionalV (outside : Outside) (k : Nat) :
    Transfer (524283+786432*k) := by
  apply pay outside (rankZero (by omega))
  · exact ⟨by omega, by omega, noNeighborsThree (by omega)⟩
  all_goals omega

theorem regular (outside : Outside) (j : Nat) (branch : j%256≠170)
    (ternary : ¬3 ∣ 84+128*j+1) : Transfer (84+128*j) := by
  have uX : X (63+96*j)=191+288*j := by unfold X; omega
  have uY : Y (63+96*j)=1721+2592*j := by unfold Y; omega
  have left := (converges_shift (X (84+128*j)) 2).symm
  rw [(regularAX j).1, ← uX] at left
  have middle := converges_shift (X (339+512*j)) 4
  rw [(regularVX j).1, ← uY] at middle
  exact transport left middle (meet (regularVY j) (regularAY j))
    (regularU outside j branch) (regularV outside j ternary)

theorem exceptional (outside : Outside) (k : Nat) : Transfer (21844+32768*k) := by
  exact transport (meet (exceptionAX k) (exceptionUX k))
    (meet (exceptionUY k) (exceptionVX k)) (meet (exceptionVY k) (exceptionAY k))
    (exceptionalU outside k) (exceptionalV outside k)

theorem transfer (outside : Outside) (j : Nat) (ternary : ¬3 ∣ 84+128*j+1) :
    Transfer (84+128*j) := by
  by_cases branch : j%256=170
  · rw [show 84+128*j=21844+32768*(j/256) by omega]
    exact exceptional outside (j/256)
  · exact regular outside j branch ternary

theorem transferOfPhase (outside : Outside) (i : Nat) (phase : i%128=84)
    (ternary : ¬3 ∣ i+1) : Transfer i := by
  have eq : i=84+128*(i/128) := by omega
  rw [eq] at ternary ⊢
  exact transfer outside (i/128) ternary

private theorem prefix20 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (hit : i%32=20) :
    s=53+81*(i/32) := by
  cases pre <;> omega

theorem example3924NotDirect : ¬Base0Direct27.Direct 3924 := by
  rintro ⟨s, rev, h, c, pre, entry, odd, phase⟩
  have hs : s=9935 := prefix20 pre (by decide)
  have hlt : h<5 := by
    by_cases small : h<5
    · exact small
    · obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 2 (show 5≤h by omega)
      rw [hs, hd, Nat.mul_assoc] at entry
      omega
  have h4 : h=4 := by
    have finite : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
    rcases finite with h0 | h1 | h2 | h3 | h4
    · rw [hs, h0] at entry
      omega
    · rw [hs, h1] at entry
      omega
    · rw [hs, h2] at entry
      omega
    · rw [hs, h3] at entry
      omega
    · exact h4
  have hc : c=621 := by rw [hs, h4] at entry; omega
  rw [h4, hc] at phase
  exact (by decide : (3^4*621 : Nat)%4≠3) phase

theorem fresh3924 : LowRank 3924 ∧ Eligible0 3924 ∧ ¬Removed 3924 ∧
    (3924 : Nat)%32≠15 ∧ ¬Base0Direct27.Direct 3924 ∧ ¬Nexo 3924 ∧ ¬Monks 3924 ∧
    ¬(∃ j, 3924=6+96*j) ∧ (3924 : Nat)%128=84 := by
  obtain ⟨low, eligible, noNexo, noMonks⟩ := CollatzResidualBase0Inversion95.example3924
  refine ⟨low, eligible, ?_, by decide, example3924NotDirect, noNexo, noMonks, ?_, by decide⟩
  · intro removed
    have support := support32 removed
    omega
  · rintro ⟨j, eq⟩
    omega

end Base0Phase84
