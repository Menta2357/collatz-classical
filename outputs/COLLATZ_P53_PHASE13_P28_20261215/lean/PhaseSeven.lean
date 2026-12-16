import PhaseSevenBooks
import RankSeven
import CollatzResidualBase0Rank0P53Phase1075

namespace PhaseSeven
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)
open CollatzResidualBase0Rank0P53Phase1075 (Old Family)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Only sources outside all five sectors, with all earlier U filters. -/
def Off (j : Nat) : Prop :=
  j%32 ≠ 3 ∧ j%2048 ≠ 341 ∧ j%2048 ≠ 1075 ∧ j%256 ≠ 199 ∧ j%2048 ≠ 7

def Local (i : Nat) : Prop :=
  ∀ j, U j → Off j → RankSeven.Edge j i →
    4096*RankSeven.rank j < 729*RankSeven.rank i → Transfer j

def Exterior : Prop := ∀ j, U j → Off j → Transfer j

/-- Interface directly at the filters of the audited 1075 parent. -/
def Sources : Prop :=
  ∀ j, P53Weighted.Need j → ¬ (Old j ∨ Family j) → j%2048 ≠ 7 → j%256 ≠ 199 → Transfer j

theorem avoidsParent {j : Nat} (hu : U j) (n3 : j%32 ≠ 3)
    (n341 : j%2048 ≠ 341) (n1075 : j%2048 ≠ 1075) : ¬ (Old j ∨ Family j) := by
  rintro ((((((prior | phase) | prev) | n1) | n65) | all341) | all1075)
  · exact prior.elim hu.1.2 hu.1.1.2
  · exact n3 phase
  · exact n341 (CollatzResidualBase0Rank0P53N17N81.support prev)
  · exact n341 (CollatzResidualBase0Rank0P53N1.support n1)
  · exact n341 (CollatzResidualBase0Rank0P53N65.support n65)
  · exact n341 all341
  · exact n1075 all1075

theorem restrict (src : Sources) : Exterior := by
  rintro j hu ⟨n3,n341,n1075,n199,n7⟩
  exact src j hu.1 (avoidsParent hu n3 n341 n1075) n7 n199

theorem pay (t : Nat) (ih : Local (7+2048*t)) (b d : Nat)
    (ok : P53N17.Allowed b d)
    (s1 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (s2 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (s3 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (mem : (⟨7,2048,b,d⟩ : Four.Row) ∈ RankSeven.newRows) :
    Transfer (b+d*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  have hf := P53Flex.affineFlex b d t safe
  have edge : RankSeven.Edge (b+d*t) (7+2048*t) := RankSeven.newEdge mem t
  have off : Off (b+d*t) :=
    ⟨P53Three.affineAvoid n3, P53Three.affineAvoid n341, P53Three.affineAvoid s1,
     P53Three.affineAvoid s2, P53Three.affineAvoid s3⟩
  by_cases ng : Fusion701Pruned.NeighborGuard (b+d*t)
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct (b+d*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih _ (P53Flex.uOfFlex hf ng direct fav) off edge (RankSeven.contraction edge)

theorem oneChain (t : Nat) (ih : Local (7+2048*t)) : Transfer (7+2048*t) := by
  intro hx
  have step0 := (P53Three.meeting (p00 t) (p01 t)).mp hx
  have step1 := (P53Three.meeting (p02 t) (p03 t)).mp
    ((pay t ih 1137 294912 (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)) step0)
  have step2 := (P53Three.meeting (p04 t) (p05 t)).mp
    ((pay t ih 109221 28311552 (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)) step1)
  have step3 := (P53Three.meeting (p06 t) (p07 t)).mp
    ((pay t ih 46075 11943936 (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)) step2)
  have step4 := (P53Three.meeting (p08 t) (p09 t)).mp
    ((pay t ih 319 82944 (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)) step3)
  have step5 := (P53Three.meeting (p10 t) (p11 t)).mp
    ((pay t ih 145381 37748736 (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=4) rfl)) step4)
  exact (P53Three.meeting (p12 t) (p13 t)).mp
    ((pay t ih 2269 589824 (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=5) rfl)) step5)

theorem localTransfer (i : Nat) (phase : i%2048=7) (ih : Local i) : Transfer i := by
  have eq : i = 7+2048*(i/2048) := by omega
  rw [eq] at ih ⊢
  exact oneChain _ ih

theorem transferFamily (ext : Exterior) (i : Nat) (phase : i%2048=7) : Transfer i :=
  localTransfer i phase (fun j hu off _ _ => ext j hu off)

theorem fromSources (src : Sources) (i : Nat) (phase : i%2048=7) : Transfer i :=
  transferFamily (restrict src) i phase

theorem ofStrictIH (i : Nat) (phase : i%2048=7)
    (ih : ∀ j, U j → Off j → RankSeven.rank j < RankSeven.rank i → Transfer j) :
    Transfer i :=
  localTransfer i phase (fun j hu off edge _ => ih j hu off (RankSeven.strict edge))

theorem live {i : Nat} (phase : i%2048=7) (hs : P53Three.Safe i) : U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

theorem fresh (t : Nat) :
    P53Weighted.Need (7+6144*t) ∧ ¬(Old (7+6144*t) ∨ Family (7+6144*t)) ∧
    (7+6144*t)%2048=7 ∧ (7+6144*t)%256≠199 := by
  have hu := live (i:=7+6144*t) (by omega)
    (P53Three.affineSafe 7 6144 t (by unfold P53Three.AffineSafe; decide))
  exact ⟨hu.1, avoidsParent hu (by omega) (by omega) (by omega), by omega, by omega⟩

theorem check2055 (src : Sources) : Transfer 2055 := fromSources src _ (by decide)

theorem fresh2055 :
    U 2055 ∧ ¬(Old 2055 ∨ Family 2055) ∧ 2055%2048=7 := by
  have hu := live (i:=2055) (by decide)
    (P53Three.affineSafe 2055 0 0 (by unfold P53Three.AffineSafe; decide))
  exact ⟨hu, avoidsParent hu (by decide) (by decide) (by decide), by decide⟩
end PhaseSeven
