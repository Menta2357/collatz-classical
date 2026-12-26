import Var167
import Even167
namespace Leaf970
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


def key : Var167.Key := (1,2048)
def aux : Prog := ⟨57636340408161003711,78692816150593075150848⟩
def org (w : Nat) := Exit167.a (3+4096*w)
def Extra (i : Nat) := ∃ w, i=org w
def Candidate (i : Nat) := Var167.Candidate i ∨ Extra i
def Union (i : Nat) := Var167.Union i ∨ Extra i
theorem guard : Var167.checkLeaf key aux := by decide +kernel
theorem sepAux (w : Nat) : ¬Union (aux.at w) := by
  intro h
  have hh : (aux.at w)%1594323=199290 := by
    rcases h with old|⟨t,e⟩
    · exact Var167.unionResidue old
    · rw [e]; unfold org Exit167.a; omega
  unfold Prog.at aux at hh
  dsimp at hh
  omega
theorem bridge (w : Nat) (p : Transfer (aux.at w)) : Transfer (Exit167.c (Even167.t w)) := by
  let c : Prog := ⟨164128484990427233226,224090089741337311660032⟩
  have l := shift_meet (xp c) 11 (xp aux) 19 (by decide +kernel) w
  have r := shift_meet (yp aux) 19 (yp c) 11 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show Exit167.c (Even167.t w)=c.at w by dsimp [Exit167.c,Even167.t,c,Prog.at]; omega]
  exact fun h => r (p (l h))
theorem route (w : Nat)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
       NewDown (org w) i → Transfer i) : Transfer (org w) := by
  apply Even167.reduced
  apply bridge
  apply Var167.port guard
  intro i l o hi d
  rw [Var167.origin,show Var167.org key w = org w by dsimp [Var167.org,key,org]; congr 1; omega] at d
  exact get i l o (by rw [hi]; exact sepAux w) d
theorem priced (w : Nat) (ih : Below (org w)) : Transfer (org w) :=
  route w (fun i l _ _ d => ih i l d)
open Var167 (sep)
theorem prior (r : Var167.Key) (w : Nat) (hr : Var167.distinctOld r) : LiveNow (Var167.org r w) ∧ ¬Six167.Candidate (Var167.org r w) := by
  have f := LR167.fresh (2+81*(1048576*(1+2*(r.1+r.2*w))))
  rw [show LR167.a (2+81*(1048576*(1+2*(r.1+r.2*w))))=Var167.org r w by unfold Var167.org Exit167.a LR167.a; omega] at f
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hr
  refine ⟨f.1,?_⟩
  rintro (((((((o|h)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨k,hk,t,e⟩)
  · exact f.2 o
  · obtain ⟨n,e⟩ := (Full167.parametrization _).mp h
    unfold Var167.org Exit167.a at e
    exact sep w h0 (by omega)
  · unfold Var167.org Hold167.org Exit167.a at e; exact sep w h1 (by omega)
  · unfold Var167.org Odd167.org Exit167.a at e; exact sep w h2 (by omega)
  · unfold Var167.org Input167.org Exit167.a at e; exact sep w h3 (by omega)
  · unfold Var167.org Relax167.org Exit167.a at e; exact sep w h4 (by omega)
  · unfold Var167.org WideOdd167.org Exit167.a at e; exact sep w h5 (by omega)
  · unfold Var167.org Six167.org Exit167.a at e
    simp [Six167.keys] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
    · exact sep w h6 (by omega)
    · exact sep w h7 (by omega)
    · exact sep w h8 (by omega)
    · exact sep w h9 (by omega)
    · exact sep w h10 (by omega)
    · exact sep w h11 (by omega)

theorem fresh (w : Nat) : LiveNow (org w) ∧ ¬Var167.Candidate (org w) := by
  have pf := prior key w (by decide +kernel)
  rw [show Var167.org key w = org w by dsimp [Var167.org,key,org]; congr 1; omega] at pf
  refine ⟨pf.1,?_⟩
  rintro (old|⟨k,hk,t,e⟩)
  · exact pf.2 old
  have ok : Var167.keys.all (fun r => decide (r.1%2=0 ∧ r.2%2=0))=true := by decide +kernel
  have par : k.1%2=0 ∧ k.2%2=0 := of_decide_eq_true (List.all_eq_true.mp ok k hk)
  have he : k.2*t%2=0 := by rw [Nat.mul_mod,par.2]; simp
  unfold org Var167.org Exit167.a at e
  omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Var167.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,rfl⟩
    exact ⟨(fresh w).1,(fresh w).2,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))))))
  · intro f
    apply Var167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro (((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr q))))))
      · exact out (.inl (.inl (.inl (.inl (.inr d)))))
      · exact out (.inl (.inl (.inl (.inr e))))
      · exact out (.inl (.inl (.inr x)))
      · exact out (.inl (.inr y))
      · exact out (.inr z)
    · exact f i l (fun z => z.elim o h)
end Leaf970
