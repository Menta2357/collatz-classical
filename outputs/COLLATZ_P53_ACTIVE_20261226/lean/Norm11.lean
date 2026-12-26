import Leaf970
import Even167
namespace Norm11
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
def Extra (i : Nat) := ∃ k w, (k=5 ∨ k=9) ∧ i=org k w
def Candidate (i : Nat) := Leaf970.Candidate i ∨ Extra i
def Union (i : Nat) := Leaf970.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with (old|⟨t,rfl⟩)|⟨k,w,_,rfl⟩
  · exact Var167.unionResidue old
  · unfold Leaf970.org Exit167.a; omega
  · unfold org Exit167.a; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {k w : Nat} {p : Prog} (h : Var167.checkLeaf (k,2048) p)
    (out : ¬Union (p.at w)) (get : Get (org k w)) : Transfer (p.at w) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d

theorem leaf5b (w : Nat) (get : Get (org 5 w)) : Transfer (Exit167.b (5+2048*w)) := by
  let p : Prog := ⟨2671669689865963186441,994832638743300110548992⟩
  let e : Prog := ⟨66867160168497407784,24898898860148590184448⟩
  have ho : ¬Union (p.at w) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have paid := pay (p:=p) (by decide +kernel) ho get
  have l := shift_meet (xp e) 11 (xp p) 29 (by decide +kernel) w
  have r := shift_meet (yp p) 29 (yp e) 11 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show Exit167.b (5+2048*w) = e.at w by dsimp [Exit167.b,e,Prog.at]; omega]
  exact fun h => r (paid (l h))

theorem leaf5c (w : Nat) (get : Get (org 5 w)) : Transfer (Exit167.c (5+2048*w)) := by
  let p : Prog := ⟨8443795563033167601619,3144162413805985534574592⟩
  let e : Prog := ⟨601804441516476670062,224090089741337311660032⟩
  have ho : ¬Union (p.at w) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have paid := pay (p:=p) (by decide +kernel) ho get
  have l := shift_meet (xp e) 11 (xp p) 37 (by decide +kernel) w
  have r := shift_meet (yp p) 37 (yp e) 11 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show Exit167.c (5+2048*w) = e.at w by dsimp [Exit167.c,e,Prog.at]; omega]
  exact fun h => r (paid (l h))

theorem leaf9b (w : Nat) (get : Get (org 9 w)) : Transfer (Exit167.b (9+2048*w)) := by
  let p : Prog := ⟨5191539960837905116729,1119186718586212624367616⟩
  let e : Prog := ⟨115497822004725122988,24898898860148590184448⟩
  have ho : ¬Union (p.at w) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have paid := pay (p:=p) (by decide +kernel) ho get
  have l := shift_meet (xp e) 11 (xp p) 26 (by decide +kernel) w
  have r := shift_meet (yp p) 26 (yp e) 11 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show Exit167.b (9+2048*w) = e.at w by dsimp [Exit167.b,e,Prog.at]; omega]
  exact fun h => r (paid (l h))

theorem leaf9c (w : Nat) (get : Get (org 9 w)) : Transfer (Exit167.c (9+2048*w)) := by
  let p : Prog := ⟨18926359443171211886581,4080124641199373464633344⟩
  let e : Prog := ⟨1039480398042526106898,224090089741337311660032⟩
  have ho : ¬Union (p.at w) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have paid := pay (p:=p) (by decide +kernel) ho get
  have l := shift_meet (xp e) 11 (xp p) 77 (by decide +kernel) w
  have r := shift_meet (yp p) 77 (yp e) 11 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show Exit167.c (9+2048*w) = e.at w by dsimp [Exit167.c,e,Prog.at]; omega]
  exact fun h => r (paid (l h))

theorem route (k w : Nat) (h : k=5 ∨ k=9) (get : Get (org k w)) : Transfer (org k w) := by
  rcases h with rfl|rfl
  · exact Exit167.odd _ (leaf5b w get) (leaf5c w get)
  · exact Exit167.odd _ (leaf9b w get) (leaf9c w get)
theorem priced (k w : Nat) (h : k=5 ∨ k=9) (ih : Below (org k w)) : Transfer (org k w) :=
  route k w h (fun i l _ _ d => ih i l d)
theorem fresh (k w : Nat) (h : k=5 ∨ k=9) : LiveNow (org k w) ∧ ¬Leaf970.Candidate (org k w) := by
  have hp : Var167.distinctOld (k,2048) := by rcases h with rfl|rfl <;> decide +kernel
  have pf := Leaf970.prior (k,2048) w hp
  refine ⟨pf.1,?_⟩
  rintro ((old|⟨j,hj,t,e⟩)|⟨t,e⟩)
  · exact pf.2 old
  · have ok : Var167.keys.all (fun r => decide (r.1%2=0 ∧ r.2%2=0))=true := by decide +kernel
    have par : j.1%2=0 ∧ j.2%2=0 := of_decide_eq_true (List.all_eq_true.mp ok j hj)
    have he : j.2*t%2=0 := by rw [Nat.mul_mod,par.2]; simp
    unfold org Var167.org Exit167.a at e
    omega
  · unfold org Leaf970.org Exit167.a at e
    omega
theorem disjoint (w t : Nat) : org 5 w ≠ org 9 t := by unfold org Exit167.a; omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Leaf970.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨k,w,h,rfl⟩
    exact ⟨(fresh k w h).1,(fresh k w h).2,.inr ⟨k,w,h,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))
  · intro f
    apply Leaf970.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨k,w,h,rfl⟩ := h
      apply route k w h
      intro j live old out _
      apply f j live
      rintro ((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr d))))))
      · exact out (.inl (.inl (.inl (.inl (.inr e)))))
      · exact out (.inl (.inl (.inl (.inr x))))
      · exact out (.inl (.inl (.inr y)))
      · exact out (.inl (.inr z))
      · exact out (.inr g)
    · exact f i l (fun z => z.elim o h)
end Norm11
