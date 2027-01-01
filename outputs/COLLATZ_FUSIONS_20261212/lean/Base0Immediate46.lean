import Base0DRExit
namespace Base0Immediate46
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620 TerrasClock VecinosResiduals
def aux (j : Nat) := 41580+131072*j
def t (s : Nat) := 434796+524288*s
def d (j : Nat) := 44403+139968*j

theorem exactOrder (j : Nat) : B (aux j)+1=2^11*d j ∧ d j%2=1 := by unfold B aux d; omega

theorem auxX (s : Nat) : Path (X (a (aux s))) 17 (122904035+387420489*s) 11 175099 "OOOOOOOOOOOEEEEEE" := by
  have base : Path 90937343 17 122904035 11 175099 "OOOOOOOOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a (aux s))=90937343+2^17*(2187*s) by unfold X a aux; omega,
      show 122904035+387420489*s=122904035+3^11*(2187*s) by omega]
  exact liftPath base _

theorem auxY (s : Nat) : Path (Y (a (aux s))) 17 (122904035+387420489*s) 9 135733 "OEOOEOOEOOEEEOEEO" := by
  have base : Path 818436089 17 122904035 9 135733 "OEOOEOOEOOEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (a (aux s))=818436089+2^17*(19683*s) by unfold Y a aux; omega,
      show 122904035+387420489*s=122904035+3^9*(19683*s) by omega]
  exact liftPath base _

theorem fullX (s : Nat) : Path (X (w (t s))) 32 (963874127+1162261467*s) 16 5792792714 "EOOEOOEOOEOEEEOEEEEOOOOOEEEOOOEE" := by
  have base : Path 96170108918 32 963874127 16 5792792714 "EOOEOOEOOEOEEEOEEEEOOOOOEEEOOOEE" := by unfold Path; decide +kernel
  rw [show X (w (t s))=96170108918+2^32*(27*s) by unfold X w t; omega,
      show 963874127+1162261467*s=963874127+3^16*(27*s) by omega]
  exact liftPath base _

theorem fullY (s : Nat) : Path (Y (w (t s))) 32 (963874127+1162261467*s) 14 5783226776 "EEEOEEEEOOOEEOEOOEOOEOOEEEOEEOEO" := by
  have base : Path 865530980264 32 963874127 14 5783226776 "EEEOEEEEOOOEEOEOOEOOEOOEEEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t s))=865530980264+2^32*(243*s) by unfold Y w t; omega,
      show 963874127+1162261467*s=963874127+3^14*(243*s) by omega]
  exact liftPath base _

private theorem transferAt {i n z : Nat} (l : orbit (X i) n=z) (r : orbit (Y i) n=z) : Transfer i := by
  intro hx
  have h := (converges_shift _ n).mpr hx
  rw [l,← r] at h
  exact (converges_shift _ n).mp h

theorem auxiliary (j : Nat) : Transfer (a (aux j)) := transferAt (auxX j).1 (auxY j).1
theorem physical (s : Nat) : Transfer (w (t s)) := transferAt (fullX s).1 (fullY s).1

theorem mixed (j y nd nr n z : Nat)
    (route : MixedPairDR.Route (Base0Early620.J (G 11 (d j))) y nd nr)
    (exitRow : MixedPairDR.Exit y n z) : Transfer (w (aux j)) :=
  MixedPairDR.base0 _ _ _ _ _ _ _ _ (by unfold aux; omega) (by decide)
    (exactOrder j).1 (exactOrder j).2 route exitRow (auxiliary j)

theorem directCut (s : Nat) :
    t s=aux (3+4*s) ∧ Base0Early620.J (G 11 (d (3+4*s)))%64=46 := by
  unfold t aux Base0Early620.J G d
  constructor
  · omega
  · split <;> omega

theorem antecedents (s : Nat) : orbit (X (w (t s))) 32=orbit (X (a (t s))) 19 := by
  obtain ⟨e,mod⟩ := directCut s
  let j := 3+4*s
  let pivot := Base0Early620.J (G 11 (d j))
  have cut := Base0Early620.cut (aux j) 11 (d j) (by decide) (exactOrder j).1 (exactOrder j).2
  change orbit (X (w (aux j))) 26=pivot ∧ orbit (X (a (aux j))) 13=9*pivot+2 at cut
  have eq : pivot=46+64*(pivot/64) := by change pivot%64=46 at mod; omega
  obtain ⟨l,r⟩ := Base0Early620.row46 (pivot/64)
  rw [← eq] at l r
  rw [e,show 32=26+6 by decide,show 19=13+6 by decide,orbit_add,cut.1,l.1,orbit_add,cut.2,r.1]

theorem disjoint (s j : Nat) : w (t s)≠Base0DRExit.index j := by
  unfold Base0DRExit.index Base0DRExit.parameter w t; omega

theorem eligible (s : Nat) : LowRank (w (t s)) ∧ Eligible0 (w (t s)) := by
  have indexValue : w (t s)=32056702972+38654705664*s := by unfold w t; omega
  rw [indexValue]
  constructor
  · exact ⟨1,16028351487+19327352832*s,by decide,by omega,by omega⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      omega
    · rintro ⟨m, hm⟩
      omega
    · rintro (⟨b, k, c, atIndex, reserve, phase⟩ | ⟨b, _, _, atIndex, _, _⟩)
      · have residue : (9 * b + 1) % 64 = 56 := by omega
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at reserve phase
          omega
        | succ k =>
          have factor : 2 * 4 ^ (k + 1) * c = 8 * (4 ^ k * c) := by
            rw [Nat.pow_succ]
            change 2 * (4 ^ k * 4) * c = (2 * 4) * (4 ^ k * c)
            ac_rfl
          rw [factor] at reserve
          cases k with
          | zero =>
            simp at reserve phase
            omega
          | succ k =>
            have factor : 8 * (4 ^ (k + 1) * c) = 32 * (4 ^ k * c) := by
              rw [Nat.pow_succ]
              change 8 * ((4 ^ k * 4) * c) = (8 * 4) * (4 ^ k * c)
              ac_rfl
            rw [factor] at reserve
            omega
      · omega


end Base0Immediate46
