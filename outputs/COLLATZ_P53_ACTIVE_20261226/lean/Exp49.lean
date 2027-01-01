import Center91
namespace Exp49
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







def org (t : Nat) := Exit167.a (2*t)
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := Center91.Candidate i ∨ Extra i
def Union (i : Nat) := Center91.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Center91.residue old
  · unfold org Exit167.a; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (0,1) p)
    (price : AutoRank.check weights522 ⟨286397345867943,24233149581890213117952,p.a,p.d⟩ = true)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi _
  subst i
  apply get _ l o out
  rw [show org t = 286397345867943+24233149581890213117952*t by dsimp [org,Exit167.a]; omega]
  exact AutoRank.sound weights522 ⟨286397345867943,24233149581890213117952,p.a,p.d⟩ price t




def firstJ : Prog := ⟨45927117179035,3886064995091016056832⟩
def lastJ : Prog := ⟨24192061723929,2046980738154938499072⟩
def orig : Prog := ⟨286397345867943,24233149581890213117952⟩
def mid : Prog := ⟨3879476083238,328256967394537077627⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((yp firstJ).at t) 21 = mid.at t ∧
    TerrasClock.orbit ((xp lastJ).at t) 28 = mid.at t ∧
    (1293158694413+109418989131512359209*t < mid.at t ∧ mid.at t < 11638428249719+984770902183611232881*t) := by
  refine ⟨meet_sound (yp firstJ) 21 mid 0 (by decide +kernel) t,
    meet_sound (xp lastJ) 28 mid 0 (by decide +kernel) t,?_⟩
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
  have jj := pay (p:=firstJ) (by decide +kernel) (by decide +kernel) jo get
  have ll := pay (p:=lastJ) (by decide +kernel) (by decide +kernel) lo get
  have a := shift_meet (xp orig) 49 (xp firstJ) 21 (by decide +kernel) t
  have b := shift_meet (yp firstJ) 21 (xp lastJ) 28 (by decide +kernel) t
  have c := shift_meet (yp lastJ) 28 (yp orig) 49 (by decide +kernel) t
  rw [xp_at,xp_at] at a
  rw [yp_at,xp_at] at b
  rw [yp_at,yp_at] at c
  rw [show org t = orig.at t by dsimp [org,Exit167.a,orig,Prog.at]; omega]
  exact fun h => c (ll (b (jj (a h))))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(1048576*(2*t)))).1
  rw [show LR167.a (2+81*(1048576*(2*t))) = org t by dsimp [org,Exit167.a,LR167.a]; omega] at f
  exact f
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Center91.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬Center91.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))))))))))
  · intro f
    apply Center91.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)|rr)|ss)|tt)|uu)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ff))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr gg)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ii))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr kk)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr mm))))))
      · exact out (.inl (.inl (.inl (.inl (.inr nn)))))
      · exact out (.inl (.inl (.inl (.inr rr))))
      · exact out (.inl (.inl (.inr ss)))
      · exact out (.inl (.inr tt))
      · exact out (.inr uu)
    · exact f i l (fun z => z.elim o h)



theorem allV (v : Nat) :
    LiveNow (Exit167.a v) ∧ Candidate (Exit167.a v) := by
  by_cases e : v%2=0
  · rw [show Exit167.a v=org (v/2) by dsimp [org,Exit167.a]; omega]
    exact ⟨fresh _, .inr ⟨_,rfl⟩⟩
  rw [show v=1+2*(v/2) by omega]
  have h := Center91.allOdd (v/2)
  exact ⟨h.1,.inl h.2⟩

theorem allPriced (v : Nat) : Below (Exit167.a v) → Transfer (Exit167.a v) := by
  by_cases e2r0 : v%2=0
  · rw [show Exit167.a v=org (v/2) by dsimp [org,Exit167.a]; omega]
    exact priced _
  by_cases e4r1 : v%4=1
  · rw [show Exit167.a v=Center91.org (v/4) by dsimp [Center91.org,Var167.org,Exit167.a]; omega]
    exact Center91.priced _
  by_cases e8r7 : v%8=7
  · rw [show Exit167.a v=TwoSeven.org (v/8) by dsimp [TwoSeven.org,Var167.org,Exit167.a]; omega]
    exact TwoSeven.priced _
  by_cases e16r11 : v%16=11
  · rw [show Exit167.a v=Rat167.org (v/16) by dsimp [Rat167.org,Var167.org,Exit167.a]; omega]
    exact Rat167.priced _
  by_cases e32r3 : v%32=3
  · rw [show Exit167.a v=EvenPair.org (v/32) by dsimp [EvenPair.org,Var167.org,Exit167.a]; omega]
    exact EvenPair.priced _
  by_cases e64r19 : v%64=19
  · rw [show Exit167.a v=Fold19.org (v/64) by dsimp [Fold19.org,Var167.org,Exit167.a]; omega]
    exact Fold19.priced _
  by_cases e64r51 : v%64=51
  · rw [show Exit167.a v=Fold51.org (v/64) by dsimp [Fold51.org,Var167.org,Exit167.a]; omega]
    exact Fold51.priced _
  omega
end Exp49
