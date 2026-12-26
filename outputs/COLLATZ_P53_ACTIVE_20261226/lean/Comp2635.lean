import Anchor2651
namespace Comp2635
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



theorem lastEight (t : Nat) :
    TerrasClock.orbit (225+256*t) 8 = 647+729*t ∧
    TerrasClock.orbit (3*(225+256*t)+2) 8 = 647+729*t := by
  have a := meet_sound ⟨225,256⟩ 8 ⟨647,729⟩ 0 (by decide +kernel) t
  have b := meet_sound ⟨677,768⟩ 8 ⟨647,729⟩ 0 (by decide +kernel) t
  rw [show 3*(225+256*t)+2=677+768*t by omega]
  exact ⟨a,b⟩

theorem compensate (u : Nat) (hu : u % 256 = 225) :
    TerrasClock.orbit u 8 = TerrasClock.orbit (3*u+2) 8 := by
  have h := lastEight (u/256)
  rw [show 225+256*(u/256)=u by omega] at h
  exact h.1.trans h.2.symm

def org (k w : Nat) := Exit167.a (1+2*(k+2048*w))

def Extra (i : Nat) := ∃ w, i=org 1317 w
def Candidate (i : Nat) := Anchor2651.Candidate i ∨ Extra i
def Union (i : Nat) := Anchor2651.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl⟩
  · exact Anchor2651.residue old
  · unfold org Exit167.a; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {k w : Nat} {p : Prog} (h : Var167.checkLeaf (k,2048) p)
    (out : ¬Union (p.at w)) (get : Get (org k w)) : Transfer (p.at w) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d


theorem leafb (w : Nat) (get : Get (org 1317 w)) : Transfer (Exit167.b (1317+2048*w)) := by
  let p : Prog := ⟨719984619995391671070265,1119186718586212624367616⟩
  let e : Prog := ⟨16017724242451187994696,24898898860148590184448⟩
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
  rw [show Exit167.b (1317+2048*w) = e.at w by dsimp [Exit167.b,e,Prog.at]; omega]
  exact fun h => r (paid (l h))

theorem leafc (w : Nat) (get : Get (org 1317 w)) : Transfer (Exit167.c (1317+2048*w)) := by
  let p : Prog := ⟨2624787214271677311369205,4080124641199373464633344⟩
  let e : Prog := ⟨144159518182060691952270,224090089741337311660032⟩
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
  rw [show Exit167.c (1317+2048*w) = e.at w by dsimp [Exit167.c,e,Prog.at]; omega]
  exact fun h => r (paid (l h))

theorem route (w : Nat) (get : Get (org 1317 w)) : Transfer (org 1317 w) :=
  Exit167.odd _ (leafb w get) (leafc w get)
theorem priced (w : Nat) (ih : Below (org 1317 w)) : Transfer (org 1317 w) :=
  route w (fun i l _ _ d => ih i l d)
theorem fresh (w : Nat) : LiveNow (org 1317 w) ∧ ¬Anchor2651.Candidate (org 1317 w) := by
  have pf := Leaf970.prior (1317,2048) w (by decide +kernel)
  refine ⟨pf.1,?_⟩
  rintro (((((((old|⟨j,hj,t,e⟩)|⟨t,e⟩)|⟨q,t,hq,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)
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
  · unfold org C35.org Exit167.a at e; omega
  · unfold org Imb43.org Exit167.a at e; omega
  · unfold org Anchor2651.org Exit167.a at e; omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Anchor2651.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,rfl⟩
    exact ⟨(fresh w).1,(fresh w).2,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))))))))))))
  · intro f
    apply Anchor2651.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro (((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr z)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr g))))))
      · exact out (.inl (.inl (.inl (.inl (.inr s)))))
      · exact out (.inl (.inl (.inl (.inr a))))
      · exact out (.inl (.inl (.inr b)))
      · exact out (.inl (.inr cc))
      · exact out (.inr dd)
    · exact f i l (fun z => z.elim o h)
end Comp2635
