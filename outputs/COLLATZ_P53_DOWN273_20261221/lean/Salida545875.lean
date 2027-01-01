import CollatzResidualBase0Rank0P53Phase1107Net56

/- Only the Y exit. The additional entrance implication is explicit.
   No restoration, previous residual, or inductive call on the source itself. -/
namespace Salida545875
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open Phase1107DoubleWide (masks MaskOK)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def a (t : Nat) := 545875 + 6291456*t
def b (t : Nat) := 4797 + 55296*t
def Pending (i : Nat) : Prop :=
  WasPending i ∧ ¬ NewlyRemoved i ∧ ¬ Phase1107AdaptiveNet.Cut i

theorem scope :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔
      ∀ i, Pending i → Transfer i := by
  rw [CollatzResidualBase0Rank0P53Phase1107Net56.exact_active_scope]
  exact ⟨fun h i p => h i p.1 p.2.1 p.2.2, fun h i hp hn hc => h i ⟨hp, hn, hc⟩⟩

private theorem noPrefix701 {j s rev} (p : Base0Direct27.Prefix j s rev)
    (hj : j%1024=701) : False := by
  cases p <;> omega

private theorem prefix1107 {j s rev} (p : Base0Direct27.Prefix j s rev)
    (hj : j%1024=83) : s=50+81*(j/32) := by
  cases p <;> omega

private theorem noDirect {j : Nat} (ph : j%2048=1107 ∨ j%2048=701) :
    ¬ Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,p,entry,_,phase⟩
  rcases ph with ph | ph
  · have he := prefix1107 p (by omega)
    have hh : (s+1)%4=1 := by omega
    cases h with
    | zero => simp at entry phase; omega
    | succ h =>
      change s+1 = (2^h*2)*c at entry
      rw [Nat.mul_comm (2^h) 2, Nat.mul_assoc] at entry
      omega
  · exact noPrefix701 p (by omega)

private theorem before {x d : Nat} (t : Nat)
    (ph : (x+d*t)%2048=1107 ∨ (x+d*t)%2048=701)
    (hf : P53Flex.AffineFlex x d) (hm : MaskOK x d = true) :
    WasPending (x+d*t) := by
  have ng : ¬ Fusion701Pruned.NeighborGuard (x+d*t) := by
    rintro (⟨j,k,c,eq,_,_⟩ | ⟨j,k,c,eq,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  have nf : ¬ CollatzResidualBase0Rank0A11Favorable.Removed (x+d*t) := by
    rintro ⟨_,_,s,h,u,bank,_,_,_⟩
    have ban : ∀ {i s}, A11Favorable.Bank i s → i%2048 ≠ 1107 ∧ i%2048 ≠ 701 := by
      intro i s p
      cases p <;> unfold A11Favorable.a <;> omega
    have hh := ban bank
    omega
  have hu := P53Flex.uOfFlex (P53Flex.affineFlex x d t hf) ng (noDirect ph) nf
  have n : ∀ m r, (m,r) ∈ masks → (x+d*t)%m≠r := by
    intro m r mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  have live : Live (x+d*t) := by
    refine ⟨(P53Local521.liveSpec (x+d*t)).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  exact ⟨live, fun h => n 2048 1137 (by decide) (Dual51.addedPhase h),
    by omega, by omega, by unfold Phase829.Removed MultiPhase523.Block; omega⟩

private theorem no85 {j : Nat} (ph : j%2048≠85) : ¬ Joint73_1107_85.Cut85 j := by
  rintro ⟨r, hr, t, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply ph
  rw [Nat.add_mod, Nat.mul_mod, hd, ha]
  simp

private theorem no56 (t : Nat) : ¬ Phase1107AdaptiveNet.Cut (a t) := by
  rintro ⟨r,hr,u,eq,_⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r =>
      decide (r.a%2097152≠545875 ∧ r.d%2097152=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  have he : a t % 2097152 = 545875 := by unfold a; omega
  rw [eq, Phase1107AdaptiveNet.val, Nat.add_mod, Nat.mul_mod, hd,
    Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at he
  exact ha he

theorem activeA (t : Nat) : Pending (a t) := by
  refine ⟨before (x:=545875) (d:=6291456) t (by omega)
    (by decide +kernel) (by decide +kernel), ?_, no56 t⟩
  rintro (h|⟨z,h,_⟩|h)
  · unfold a at h; omega
  · unfold a Phase1107GuardedCandidate.a at h; omega
  · exact no85 (by unfold a; omega) h

theorem activeB (t : Nat) : Pending (b t) := by
  refine ⟨before (x:=4797) (d:=55296) t (by omega)
    (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · rintro (h|h|h)
    · unfold b at h; omega
    · have hp := Phase1107GuardedCandidate.cut_phase _ h
      unfold b at hp; omega
    · exact no85 (by unfold b; omega) h
  · intro h
    have hp := Phase1107AfterTriple.on1107 h
    unfold b at hp; omega

private theorem unit {x d : Nat} (t : Nat) (v : AutoRank.high weights522 x d = 1) :
    AutoRank.wt weights522 (x+d*t) = 1 :=
  by
    have h := AutoRank.upper weights522 x d t
    rw [v] at h
    exact Nat.le_antisymm h (AutoRank.baseBound _ _)

theorem exactPrice (t : Nat) :
    AutoRank.wt weights522 (a t) = 1 ∧ AutoRank.wt weights522 (b t) = 1 ∧
    729*P53Balance.newRank (a t) =
       4096*P53Balance.newRank (b t) + 756585359 + 8719958016*t ∧
    NewDown (a t) (b t) := by
  have ha : AutoRank.wt weights522 (a t) = 1 :=
    unit (x:=545875) (d:=6291456) t (by decide +kernel)
  have hb : AutoRank.wt weights522 (b t) = 1 :=
    unit (x:=4797) (d:=55296) t (by decide +kernel)
  refine ⟨ha,hb,?_⟩
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [ha,hb]
  unfold a b
  omega

theorem exitY (t : Nat) :
    Path (Y (a t)) 10 (Y (b t)) 2 131 "OEEEEEEOEE" := by
  have book : Path 14738645 10 129539 2 131 "OEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (a t) = 14738645+169869312*t by unfold a Y; omega,
      show Y (b t) = 129539+1492992*t by unfold b Y; omega]
  exact liftAffine (z:=165888) book (by decide) (by decide) t

def Restricted (origin : Nat) : Prop :=
  ∀ j, Pending j → NewDown origin j → Transfer j

theorem viaExit (t : Nat) (ih : Restricted (a t))
    (entrance : Converges (X (a t)) → Converges (X (b t))) : Transfer (a t) := by
  intro hx
  have reached := ih _ (activeB t) (exactPrice t).2.2.2 (entrance hx)
  apply (converges_shift (Y (a t)) 10).mp
  rw [(exitY t).1]
  exact reached

/-- The other candidate at Y clocks 21/8 asks for the same antecedent. -/
theorem sameEntrance (t : Nat) :
    Converges (X (b t)) ↔ Converges (16193+186624*t) := by
  have book : Path 14393 3 16193 2 7 "OEO" := by unfold Path; decide +kernel
  have p : Path (X (b t)) 3 (16193+186624*t) 2 7 "OEO" := by
    rw [show X (b t) = 14393+165888*t by unfold X b; omega]
    exact liftAffine (z:=20736) book (by decide) (by decide) t
  have h := converges_shift (X (b t)) 3
  rw [p.1] at h
  exact h.symm

#print axioms scope
#print axioms sameEntrance
#print axioms activeA
#print axioms activeB
#print axioms exactPrice
#print axioms exitY
#print axioms viaExit
end Salida545875
