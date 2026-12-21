import CrossCRTWidths
namespace CrossCRTUnion
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open Salida545875 (Pending Restricted a)
open Entrance1107 (Added Power)
open CrossCRTWidths (rows3 rows60 ind3 ind60)

def Extra (i : Nat) : Prop :=
  CrossUnion.Extra i ∨ (∃ p h t, (p,h) ∈ rows3 ∧ i=ind3 p h t) ∨ ∃ p h t, (p,h) ∈ rows60 ∧ i=ind60 p h t

def Rest : Prop := ∀ i, Pending i → ¬Added i →
  (¬∃ t, i=a t ∧ Power t) → ¬Extra i → Transfer i

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Rest := by
  refine ⟨fun h i hp _ _ _ => Salida545875.scope.mp h i hp, ?_⟩
  intro ext
  apply Salida545875.scope.mpr
  have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Pending i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih i hR hp
    have ind : Restricted i := by
      intro j jp jd
      have low : newRank j<n := by unfold NewDown at jd; omega
      exact ih _ low _ rfl jp
    by_cases h : Added i
    · exact Entrance1107.pay h ind
    by_cases p : ∃ t, i=a t ∧ Power t
    · obtain ⟨t,rfl,ht⟩ := p
      exact Salida545875.viaExit _ ind (fun _ => Entrance1107.powerEntry ht)
    by_cases e : Extra i
    · rcases e with prev|⟨pr,depth,t,mem,rfl⟩|⟨pr,depth,t,mem,rfl⟩
      · rcases prev with ⟨t,rfl,g⟩|⟨t,rfl⟩|⟨t,rfl⟩
        · exact Entrada545875ExactFallback.finishWidened t g ind
        · exact CrossWidths.p4 t ind
        · exact CrossWidths.p7 t ind
      · exact CrossCRTWidths.pay3 pr depth t mem ind
      · exact CrossCRTWidths.pay60 pr depth t mem ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

theorem counts : rows3.length=25 ∧ rows60.length=27 ∧
    (rows3.map Prod.fst).Nodup ∧ (rows60.map Prod.fst).Nodup ∧
    rows3.all (fun r => decide (r.1<32 ∧ 5≤r.2))=true ∧
    rows60.all (fun r => decide (r.1<32 ∧ 5≤r.2))=true := by
  decide +kernel

theorem strict :
    Extra (ind3 0 8 0) ∧ Pending (ind3 0 8 0) ∧
      ¬Added (ind3 0 8 0) ∧ (¬∃ t, ind3 0 8 0=a t ∧ Power t) ∧
        ¬CrossUnion.Extra (ind3 0 8 0) :=
  ⟨Or.inr (Or.inl ⟨0,8,0,by decide,rfl⟩), CrossCRTWidths.strictWitness⟩

#print axioms iff_remaining
#print axioms counts
#print axioms strict
end CrossCRTUnion
