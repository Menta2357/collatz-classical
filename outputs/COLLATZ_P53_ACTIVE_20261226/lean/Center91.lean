import TwoSeven
namespace Center91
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







def org (t : Nat) := Var167.org (0,2) t
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := TwoSeven.Candidate i ∨ Extra i
def Union (i : Nat) := TwoSeven.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact TwoSeven.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (0,2) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d




def firstJ : Prog := ⟨75814103205150442465,303256405652583481344⟩
def lastJ : Prog := ⟨1819538476923610619515,7278153735662003552256⟩
def orig : Prog := ⟨12116575077342452426919,48466299163780426235904⟩
def mid : Prog := ⟨3039416436606381890,12157665459056928801⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((yp firstJ).at t) 30 = mid.at t ∧
    TerrasClock.orbit ((xp lastJ).at t) 33 = mid.at t ∧
    mid.at t < 27354747929457437009+109418989131512359209*t := by
  refine ⟨meet_sound (yp firstJ) 30 mid 0 (by decide +kernel) t,
    meet_sound (xp lastJ) 33 mid 0 (by decide +kernel) t,?_⟩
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
  have a := shift_meet (xp orig) 50 (xp firstJ) 30 (by decide +kernel) t
  have b := shift_meet (yp firstJ) 30 (xp lastJ) 33 (by decide +kernel) t
  have c := shift_meet (yp lastJ) 33 (yp orig) 50 (by decide +kernel) t
  rw [xp_at,xp_at] at a
  rw [yp_at,xp_at] at b
  rw [yp_at,yp_at] at c
  rw [show org t = orig.at t by dsimp [org,Var167.org,Exit167.a,orig,Prog.at]; omega]
  exact fun h => c (ll (b (jj (a h))))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(1048576*(1+4*t)))).1
  rw [show LR167.a (2+81*(1048576*(1+4*t))) = org t by dsimp [org,Var167.org,Exit167.a,LR167.a]; omega] at f
  exact f
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬TwoSeven.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬TwoSeven.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))))))))))))))))))))))
  · intro f
    apply TwoSeven.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro (((((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)|rr)|ss)|tt)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ff)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr gg))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr ii)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr kk))))))
      · exact out (.inl (.inl (.inl (.inl (.inr mm)))))
      · exact out (.inl (.inl (.inl (.inr nn))))
      · exact out (.inl (.inl (.inr rr)))
      · exact out (.inl (.inr ss))
      · exact out (.inr tt)
    · exact f i l (fun z => z.elim o h)


theorem allOdd (t : Nat) :
    LiveNow (Exit167.a (1+2*t)) ∧ Candidate (Exit167.a (1+2*t)) := by
  by_cases e : t%2=0
  · rw [show Exit167.a (1+2*t)=org (t/2) by dsimp [org,Var167.org,Exit167.a]; omega]
    exact ⟨fresh _, .inr ⟨_,rfl⟩⟩
  rw [show 1+2*t=3+4*(t/2) by omega]
  have h := TwoSeven.threeModFour (t/2)
  exact ⟨h.1,.inl h.2⟩
end Center91
