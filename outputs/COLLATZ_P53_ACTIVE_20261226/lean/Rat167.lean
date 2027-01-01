import Q1Return
namespace Rat167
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




open MaskEight (mid hi)


def org (t : Nat) := Var167.org (5,8) t
def Extra (i : Nat) := ∃ t, i=org t
def Candidate (i : Nat) := Q1Return.Candidate i ∨ Extra i
def Union (i : Nat) := Q1Return.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Q1Return.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (5,8) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d

def center : Prog := ⟨3166423336137437850613,4605706660848611622912⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((xp center).at t) 26 = hi.at t ∧
    TerrasClock.orbit ((yp center).at t) 26 = mid.at t :=
  ⟨meet_sound (xp center) 26 hi 0 (by decide +kernel) t,
   meet_sound (yp center) 26 mid 0 (by decide +kernel) t⟩
theorem bridge (t : Nat) (get : Get (org t)) :
    Converges (hi.at t) → Converges (mid.at t) := by
  have co : ¬Union (center.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,center] at hh
    omega
  have cc := pay (p:=center) (by decide +kernel) co get
  have l := shift_meet hi 0 (xp center) 26 (by decide +kernel) t
  have r := shift_meet (yp center) 26 mid 0 (by decide +kernel) t
  rw [xp_at] at l
  rw [yp_at] at r
  exact fun h => r (cc (l h))
theorem route (t : Nat) (get : Get (org t)) : Transfer (org t) := by
  let j : Prog := ⟨3005628401099208584761,4371823119477393063936⟩
  let p : Prog := ⟨10957366003328685588469,15937986879685052596224⟩
  let b : Prog := ⟨66867160168497407784,97261323672455430408⟩
  let c : Prog := ⟨601804441516476670062,875351913052098873672⟩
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
  have r := shift_meet (yp j) 18 hi 0 (by decide +kernel) t
  have z := shift_meet mid 0 (yp b) 3 (by decide +kernel) t
  have x := shift_meet (xp c) 3 (xp p) 69 (by decide +kernel) t
  have y := shift_meet (yp p) 69 (yp c) 3 (by decide +kernel) t
  rw [xp_at,xp_at] at l x
  rw [yp_at,yp_at] at y
  rw [yp_at] at r z
  apply Exit167.odd (5+8*t)
  · rw [show Exit167.b (5+8*t) = b.at t by dsimp [Exit167.b,b,Prog.at]; omega]
    exact fun h => z (bridge t get (r (jj (l h))))
  · rw [show Exit167.c (5+8*t) = c.at t by dsimp [Exit167.c,c,Prog.at]; omega]
    exact fun h => y (pp (x h))
theorem priced (t : Nat) (ih : Below (org t)) : Transfer (org t) :=
  route t (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) :=
  (Leaf970.prior (5,8) t (by decide +kernel)).1
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Q1Return.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬Q1Return.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))))
  · intro f
    apply Q1Return.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr dd))))))
      · exact out (.inl (.inl (.inl (.inl (.inr ee)))))
      · exact out (.inl (.inl (.inl (.inr ff))))
      · exact out (.inl (.inl (.inr gg)))
      · exact out (.inl (.inr ii))
      · exact out (.inr kk)
    · exact f i l (fun z => z.elim o h)
end Rat167
