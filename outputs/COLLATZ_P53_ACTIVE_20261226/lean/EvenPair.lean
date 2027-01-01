import Fold19
namespace EvenPair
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







def org (t : Nat) := Var167.org (1,16) t
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := Fold19.Candidate i ∨ Extra i
def Union (i : Nat) := Fold19.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Fold19.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (1,16) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d



def g : Prog := ⟨728637192320455158025,7772129990182032113664⟩
def m : Prog := ⟨30774090935705106230,328256967394537077627⟩
def high : Prog := ⟨92322272807115318692,984770902183611232881⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((xp g).at t) 22 = 3*m.at t+2 ∧
    TerrasClock.orbit ((yp g).at t) 22 = m.at t := by
  rw [show 3*m.at t+2=high.at t by dsimp [Prog.at,m,high]; omega]
  exact ⟨meet_sound (xp g) 22 high 0 (by decide +kernel) t,
    meet_sound (yp g) 22 m 0 (by decide +kernel) t⟩
theorem bridge (t : Nat) (get : Get (org t)) :
    Converges (high.at t) → Converges (m.at t) := by
  have go : ¬Union (g.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,g] at hh
    omega
  have gg := pay (p:=g) (by decide +kernel) go get
  have l := shift_meet high 0 (xp g) 22 (by decide +kernel) t
  have r := shift_meet (yp g) 22 m 0 (by decide +kernel) t
  rw [xp_at] at l
  rw [yp_at] at r
  exact fun a => r (gg (l a))
theorem route (t : Nat) (get : Get (org t)) : Transfer (org t) := by
  let p : Prog := ⟨2988372563486159290357,31875973759370105192448⟩
  let b : Prog := ⟨18236498332269692580,194522647344910860816⟩
  let c : Prog := ⟨164128484990427233226,1750703826104197747344⟩
  have po : ¬Union (p.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have pp := pay (p:=p) (by decide +kernel) po get
  have l := shift_meet (xp b) 4 high 0 (by decide +kernel) t
  have z := shift_meet m 0 (yp b) 4 (by decide +kernel) t
  have x := shift_meet (xp c) 3 (xp p) 69 (by decide +kernel) t
  have y := shift_meet (yp p) 69 (yp c) 3 (by decide +kernel) t
  rw [xp_at] at l
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [yp_at] at z
  apply Exit167.odd (1+16*t)
  · rw [show Exit167.b (1+16*t) = b.at t by dsimp [Exit167.b,b,Prog.at]; omega]
    exact fun h => z (bridge t get (l h))
  · rw [show Exit167.c (1+16*t) = c.at t by dsimp [Exit167.c,c,Prog.at]; omega]
    exact fun h => y (pp (x h))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) :=
  (Leaf970.prior (1,16) t (by decide +kernel)).1
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Fold19.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬Fold19.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))))))))))))))))))))
  · intro f
    apply Fold19.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro (((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)|rr)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr ff)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr gg))))))
      · exact out (.inl (.inl (.inl (.inl (.inr ii)))))
      · exact out (.inl (.inl (.inl (.inr kk))))
      · exact out (.inl (.inl (.inr mm)))
      · exact out (.inl (.inr nn))
      · exact out (.inr rr)
    · exact f i l (fun z => z.elim o h)
theorem allThree (t : Nat) :
    LiveNow (Exit167.a (3+16*t)) ∧ Candidate (Exit167.a (3+16*t)) := by
  by_cases e : t%2=0
  · rw [show Exit167.a (3+16*t)=org (t/2) by dsimp [org,Var167.org,Exit167.a]; omega]
    exact ⟨fresh _, .inr ⟨_,rfl⟩⟩
  by_cases f : t%4=1
  · rw [show Exit167.a (3+16*t)=Fold19.org (t/4) by dsimp [Fold19.org,Var167.org,Exit167.a]; omega]
    exact ⟨Fold19.fresh _, .inl (.inr ⟨_,rfl⟩)⟩
  rw [show Exit167.a (3+16*t)=Fold51.org (t/4) by dsimp [Fold51.org,Var167.org,Exit167.a]; omega]
  exact ⟨Fold51.fresh _, .inl (.inl (.inr ⟨_,rfl⟩))⟩
end EvenPair
