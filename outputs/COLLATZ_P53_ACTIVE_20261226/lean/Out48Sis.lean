import Out48Exp
namespace Out48Sis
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







def org (t : Nat) := 18174862472815005706407+24233149581890213117952*t
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := Out48Exp.Candidate i ∨ Extra i
def Union (i : Nat) := Out48Exp.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Out48Exp.residue old
  · unfold org; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (1,1) p)
    (price : AutoRank.check weights522 ⟨18174862472815005706407,24233149581890213117952,p.a,p.d⟩ = true)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi _
  subst i
  apply get _ l o out
  rw [show org t = 18174862472815005706407+24233149581890213117952*t by rfl]
  exact AutoRank.sound weights522 ⟨18174862472815005706407,24233149581890213117952,p.a,p.d⟩ price t




def firstJ : Prog := ⟨50542735071877056723,67390312367240773632⟩
def lastJ : Prog := ⟨511745192602755199413,682326912718312833024⟩
def orig : Prog := ⟨18174862472815005706407,24233149581890213117952⟩
def mid : Prog := ⟨6078832825317997322,8105110306037952534⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((yp firstJ).at t) 30 = mid.at t ∧
    TerrasClock.orbit ((xp lastJ).at t) 27 = mid.at t ∧
    (1+2*t < mid.at t ∧ mid.at t < 164128486283585927639+218837978263024718418*t) := by
  refine ⟨meet_sound (yp firstJ) 30 mid 0 (by decide +kernel) t,
    meet_sound (xp lastJ) 27 mid 0 (by decide +kernel) t,?_⟩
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
  have a := shift_meet (xp orig) 48 (xp firstJ) 30 (by decide +kernel) t
  have b := shift_meet (yp firstJ) 30 (xp lastJ) 27 (by decide +kernel) t
  have c := shift_meet (yp lastJ) 27 (yp orig) 48 (by decide +kernel) t
  rw [xp_at,xp_at] at a
  rw [yp_at,xp_at] at b
  rw [yp_at,yp_at] at c
  rw [show org t = orig.at t by rfl]
  exact fun h => c (ll (b (jj (a h))))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(1572864+2097152*t))).1
  rw [show LR167.a (2+81*(1572864+2097152*t)) = org t by dsimp [org,LR167.a]; omega] at f
  exact f
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Out48Exp.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬Out48Exp.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))))))))))))
  · intro f
    apply Out48Exp.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)|rr)|ss)|tt)|uu)|vv)|ww)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ff))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr gg)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ii))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr kk)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr mm))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr nn)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr rr))))))
      · exact out (.inl (.inl (.inl (.inl (.inr ss)))))
      · exact out (.inl (.inl (.inl (.inr tt))))
      · exact out (.inl (.inl (.inr uu)))
      · exact out (.inl (.inr vv))
      · exact out (.inr ww)
    · exact f i l (fun z => z.elim o h)




theorem disjoint (i : Nat) (hs : Extra i) : ¬Out48Exp.Extra i := by
  obtain ⟨u,rfl⟩ := hs
  rintro ⟨v,h⟩
  unfold org Out48Exp.org at h
  omega

theorem signature (t : Nat) : 3 * mid.at t = 18236498475953991960 + 24315330918113857602*t + 6 := by
  dsimp [mid,Prog.at]
  omega

theorem both (t : Nat) :
    let i := LR167.a (2+81*(524288+1048576*t))
    LiveNow i ∧ Candidate i ∧ (Below i → Transfer i) := by
  dsimp only
  by_cases e : t%2=0
  · rw [show LR167.a (2+81*(524288+1048576*t)) = Out48Exp.org (t/2) by unfold LR167.a Out48Exp.org; omega]
    exact ⟨Out48Exp.fresh _, .inl (.inr ⟨_,rfl⟩), Out48Exp.priced _⟩
  rw [show LR167.a (2+81*(524288+1048576*t)) = org (t/2) by unfold LR167.a org; omega]
  exact ⟨fresh _, .inr ⟨_,rfl⟩, priced _⟩
end Out48Sis
