import Fold51
namespace Fold19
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







def org (t : Nat) := Var167.org (9,32) t
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := Fold51.Candidate i ∨ Extra i
def Union (i : Nat) := Fold51.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Fold51.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (9,32) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d


def v : Prog := ⟨389805149265947290087,1313027869578148310508⟩
def u : Prog := ⟨1169415447797841870262,3939083608734444931524⟩
theorem books (t : Nat) :
    u.at t = 3*v.at t+1 ∧ v.at t%2=1 ∧
    TerrasClock.orbit (u.at t) 1 = TerrasClock.orbit (v.at t) 1 := by
  refine ⟨?_,?_,meet_sound u 1 v 1 (by decide +kernel) t⟩ <;> dsimp [u,v,Prog.at] <;> omega
theorem bridge (t : Nat) : Converges (u.at t) → Converges (v.at t) :=
  shift_meet u 1 v 1 (by decide +kernel) t
theorem route (t : Nat) (get : Get (org t)) : Transfer (org t) := by
  let j : Prog := ⟨5191539960837905116729,17487292477909572255744⟩
  let p : Prog := ⟨18926359443171211886581,63751947518740210384896⟩
  let b : Prog := ⟨115497822004725122988,389045294689821721632⟩
  let c : Prog := ⟨1039480398042526106898,3501407652208395494688⟩
  have jo : ¬Union (j.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,j] at hh
    omega
  have po : ¬Union (p.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have jj := pay (p:=j) (by decide +kernel) jo get
  have pp := pay (p:=p) (by decide +kernel) po get
  have l := shift_meet (xp b) 3 (xp j) 18 (by decide +kernel) t
  have r := shift_meet (yp j) 18 u 0 (by decide +kernel) t
  have z := shift_meet v 0 (yp b) 3 (by decide +kernel) t
  have x := shift_meet (xp c) 3 (xp p) 69 (by decide +kernel) t
  have y := shift_meet (yp p) 69 (yp c) 3 (by decide +kernel) t
  rw [xp_at,xp_at] at l x
  rw [yp_at,yp_at] at y
  rw [yp_at] at r z
  apply Exit167.odd (9+32*t)
  · rw [show Exit167.b (9+32*t) = b.at t by dsimp [Exit167.b,b,Prog.at]; omega]
    exact fun h => z (bridge t (r (jj (l h))))
  · rw [show Exit167.c (9+32*t) = c.at t by dsimp [Exit167.c,c,Prog.at]; omega]
    exact fun h => y (pp (x h))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) :=
  (Leaf970.prior (9,32) t (by decide +kernel)).1
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Fold51.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬Fold51.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))))))
  · intro f
    apply Fold51.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr ff))))))
      · exact out (.inl (.inl (.inl (.inl (.inr gg)))))
      · exact out (.inl (.inl (.inl (.inr ii))))
      · exact out (.inl (.inl (.inr kk)))
      · exact out (.inl (.inr mm))
      · exact out (.inr nn)
    · exact f i l (fun z => z.elim o h)
end Fold19
