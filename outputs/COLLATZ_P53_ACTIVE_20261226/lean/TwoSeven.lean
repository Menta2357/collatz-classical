import EvenPair
namespace TwoSeven
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 800000000
set_option maxRecDepth 16384







def org (t : Nat) := Var167.org (3,4) t
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := EvenPair.Candidate i ∨ Extra i
def Union (i : Nat) := EvenPair.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact EvenPair.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (3,4) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d




def firstJ : Prog := ⟨235866094081789184211,269561249468963094528⟩
def lastJ : Prog := ⟨4029993341850569889765,4605706660848611622912⟩
def orig : Prog := ⟨84816023823013091780775,96932598327560852471808⟩
def mid : Prog := ⟨3545985770865295849,4052555153018976267⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((yp firstJ).at t) 33 = mid.at t ∧
    TerrasClock.orbit ((xp lastJ).at t) 26 = mid.at t ∧
    mid.at t < 31913871937787662637+36472996377170786403*t := by
  refine ⟨meet_sound (yp firstJ) 33 mid 0 (by decide +kernel) t,
    meet_sound (xp lastJ) 26 mid 0 (by decide +kernel) t,?_⟩
  dsimp [mid,Prog.at]
  omega
theorem route (t : Nat) (get : Get (org t)) : Transfer (org t) := by
  have jo : ¬Union (firstJ.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,firstJ] at hh
    omega
  have lo : ¬Union (lastJ.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,lastJ] at hh
    omega
  have jj := pay (p:=firstJ) (by decide +kernel) jo get
  have ll := pay (p:=lastJ) (by decide +kernel) lo get
  have a := shift_meet (xp orig) 51 (xp firstJ) 33 (by decide +kernel) t
  have b := shift_meet (yp firstJ) 33 (xp lastJ) 26 (by decide +kernel) t
  have c := shift_meet (yp lastJ) 26 (yp orig) 51 (by decide +kernel) t
  rw [xp_at,xp_at] at a
  rw [yp_at,xp_at] at b
  rw [yp_at,yp_at] at c
  rw [show org t = orig.at t by dsimp [org,Var167.org,Exit167.a,orig,Prog.at]; omega]
  exact fun h => c (ll (b (jj (a h))))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) :=
  (Leaf970.prior (3,4) t (by decide +kernel)).1
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬EvenPair.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬EvenPair.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))))))))
  · intro f
    apply EvenPair.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)|rr)|ss)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ff))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr gg)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr ii))))))
      · exact out (.inl (.inl (.inl (.inl (.inr kk)))))
      · exact out (.inl (.inl (.inl (.inr mm))))
      · exact out (.inl (.inl (.inr nn)))
      · exact out (.inl (.inr rr))
      · exact out (.inr ss)
    · exact f i l (fun z => z.elim o h)

theorem threeModFour (t : Nat) :
    LiveNow (Exit167.a (3+4*t)) ∧ Candidate (Exit167.a (3+4*t)) := by
  by_cases e : t%2=1
  · rw [show Exit167.a (3+4*t)=org (t/2) by dsimp [org,Var167.org,Exit167.a]; omega]
    exact ⟨fresh _, .inr ⟨_,rfl⟩⟩
  by_cases f : t%4=0
  · rw [show 3+4*t=3+16*(t/4) by omega]
    have h := EvenPair.allThree (t/4)
    exact ⟨h.1,.inl h.2⟩
  rw [show Exit167.a (3+4*t)=Rat167.org (t/4) by dsimp [Rat167.org,Var167.org,Exit167.a]; omega]
  exact ⟨Rat167.fresh _, .inl (.inl (.inl (.inl (.inr ⟨_,rfl⟩))))⟩
end TwoSeven
