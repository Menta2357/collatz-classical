import Sign167
namespace C35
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



def org (k w : Nat) := Exit167.a (1+2*(k+2048*w))

def Extra (i : Nat) := ∃ w, i=org 17 w
def Candidate (i : Nat) := Sign167.Candidate i ∨ Extra i
def Union (i : Nat) := Sign167.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Sign167.residue old
  · unfold org Exit167.a; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {k w : Nat} {p : Prog} (h : Var167.checkLeaf (k,2048) p)
    (out : ¬Union (p.at w)) (get : Get (org k w)) : Transfer (p.at w) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d


theorem terminal (w : Nat) : Transfer (Exit167.b (17+2048*w)) := by
  let p : Prog := ⟨212759145677180553396,24898898860148590184448⟩
  have m := shift_meet (xp p) 11 (yp p) 11 (by decide +kernel) w
  rw [xp_at,yp_at] at m
  rw [show Exit167.b (17+2048*w) = p.at w by dsimp [Exit167.b,p,Prog.at]; omega]
  exact fun h => m h
theorem leafc (w : Nat) (get : Get (org 17 w)) : Transfer (Exit167.c (17+2048*w)) := by
  let p : Prog := ⟨74461255281334619554609,8714094326467802506985472⟩
  let e : Prog := ⟨1914832311094624980570,224090089741337311660032⟩
  have ho : ¬Union (p.at w) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have paid := pay (p:=p) (by decide +kernel) ho get
  have l := shift_meet (xp e) 11 (xp p) 67 (by decide +kernel) w
  have r := shift_meet (yp p) 67 (yp e) 11 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show Exit167.c (17+2048*w) = e.at w by dsimp [Exit167.c,e,Prog.at]; omega]
  exact fun h => r (paid (l h))


theorem route (w : Nat) (get : Get (org 17 w)) : Transfer (org 17 w) :=
  Exit167.odd _ (terminal w) (leafc w get)
theorem priced (w : Nat) (ih : Below (org 17 w)) : Transfer (org 17 w) :=
  route w (fun i l _ _ d => ih i l d)
theorem fresh (w : Nat) : LiveNow (org 17 w) ∧ ¬Sign167.Candidate (org 17 w) := by
  have pf := Leaf970.prior (17,2048) w (by decide +kernel)
  refine ⟨pf.1,?_⟩
  rintro ((((old|⟨j,hj,t,e⟩)|⟨t,e⟩)|⟨q,t,hq,e⟩)|⟨t,e⟩)
  · exact pf.2 old
  · have ok : Var167.keys.all (fun r => decide (r.1%2=0 ∧ r.2%2=0))=true := by decide +kernel
    have par : j.1%2=0 ∧ j.2%2=0 := of_decide_eq_true (List.all_eq_true.mp ok j hj)
    have he : j.2*t%2=0 := by rw [Nat.mul_mod,par.2]; simp
    unfold org Var167.org Exit167.a at e
    omega
  · unfold org Leaf970.org Exit167.a at e
    omega
  · unfold org Norm11.org Exit167.a at e; omega
  · unfold org Sign167.org Exit167.a at e; omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Sign167.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,rfl⟩
    exact ⟨(fresh w).1,(fresh w).2,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))
  · intro f
    apply Sign167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro ((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr x))))))
      · exact out (.inl (.inl (.inl (.inl (.inr y)))))
      · exact out (.inl (.inl (.inl (.inr z))))
      · exact out (.inl (.inl (.inr g)))
      · exact out (.inl (.inr s))
      · exact out (.inr a)
    · exact f i l (fun z => z.elim o h)
end C35
