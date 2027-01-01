import TailHighVecinosScope
import Shadow54StrictSubfamilies
namespace ShadowPriorRanked
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted Frontier2047HostPartition
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack Fits)
open TailHighVecinosScope (Handled AllP28 Early1563 Handled1917 EarlyAdmit)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def Strict54 (i : Nat) : Prop :=
  (∃ j, i=CollatzResidualBase0Rank0Phase63.a j ∧ 16384≤AutoRank.wt weights522 i) ∨
  (∃ j, i=CollatzResidualBase0Rank0Phase117.a7 j) ∨
  (∃ j, i=CollatzResidualBase0Rank0Phase117.rowA1 j ∧ 256≤AutoRank.wt weights522 i)

theorem solveStrict (i : Nat) (h : Strict54 i) (pay : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  rcases h with ⟨j,rfl,w⟩|⟨j,rfl⟩|⟨j,rfl,w⟩
  · exact Shadow54StrictSubfamilies.weighted63 j w pay
  · exact Shadow54StrictSubfamilies.weighted7 j pay
  · exact Shadow54StrictSubfamilies.weighted1 j w pay

def Fence (R i : Nat) : Prop := newRank i<R ∨ TailCleanLast54.Prior i

def BoundedObstruction (B a R : Nat) : Prop :=
  ∃ j, newRank j≤R ∧ Fence R j ∧ Slack B a j ∧ ¬Transfer j ∧ ¬Strict54 j ∧ ¬CollatzResidualBase0Rank0P53Joint73_1107_85.WasPending j ∧ ¬R107Adaptive.Added135 j ∧ (¬ ∃ t, j=Phase829Books.r1_a t) ∧ (131072≤B → ¬ ∃ t, j=Phase829Books.r0_a t) ∧ ¬Handled B j ∧ ¬(P53Weighted.Need j ∧ ¬P53Balance.Live j) ∧ ¬P53Block1365.Block j ∧ ¬AllP28 j ∧ ¬Early1563 j ∧ ¬((TailCut34All.Cut j ∨ A1563R38.Hit j ∨ A1563Clock.Hit j ∨ A797Prelude.Phase797 j ∨ CollatzResidualBase0Rank0A111431.Hit j ∨ A11OrderedRestoration.Row1387 j ∨ Handled1917 j) ∨ EarlyAdmit j)

private theorem restoreFlat (B a j : Nat) (get : Get a) (slack : Slack B a j)
    (lower : ∀ k, NewDown j k → Transfer k) (h : Handled B j) : Transfer j := by
  rcases h with ⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩
  · exact TailFlattenBudget.restore_multi_r2041 B t a b slack get
  · exact TailFlattenBudget.restore_multi_r555 B t a b slack get
  · exact TailFlattenBudget.restore_multi_r1239a B t a b slack get
  · exact TailFlattenBudget.restore_multi_r1239b B t a b slack get
  · exact TailFlattenBudget.restore_multi_r405a B t a b slack get
  · exact TailFlattenBudget.restore_multi_r405b B t a b slack get
  · exact TailFlattenBudget.restore_n1569_r0 B t a b slack get
  · exact TailExactPoint.restore1569r2 B t a b slack get
  · exact TailExactPoint.restore51r0 B t a b slack get lower
  · exact TailExactPoint.restore51r2 B t a b slack get

private theorem restore (B a i : Nat) (hb : 512≤B) (get : Get a) (slack : Slack B a i)
    (old : Joint1001.Candidate i) (notEarlier : ¬Full2065.Candidate i) : Transfer i := by
  rcases old with (((((earlier|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩)
  · exact (notEarlier earlier).elim
  · exact TailJoint1001Outer.restore_c t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack))) get
  · exact TailJoint1001Outer.restore_k t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack))) get
  · exact TailJoint1001Outer.restore_p t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack))) get
  · exact TailJoint1001Outer.restore_q t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack))) get
  · exact TailJoint1001Outer.restore_u t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack))) get
  · exact TailJoint1001Outer.restore_v t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack))) get

private theorem phase797 (i : Nat) (h : A797Prelude.Phase797 i)
    (ih : ∀ j, newRank j<newRank i → Transfer j) : Transfer i := by
  let q := i/2048
  have eq : i=A797Restore.a q := by unfold A797Prelude.Phase797 at h; unfold A797Restore.a q; omega
  rw [eq] at ih ⊢
  apply A797Restore.transferViaB
  apply ih
  have wt := AutoRank.upper weights522 448 1152 q
  rw [show AutoRank.high weights522 448 1152=1 by decide +kernel] at wt
  have hi := Nat.mul_le_mul_right (2*A797Restore.b q+1) wt
  change AutoRank.wt weights522 (A797Restore.b q)*(2*A797Restore.b q+1)≤1*(2*A797Restore.b q+1) at hi
  rw [Nat.one_mul] at hi
  have lo := Nat.mul_le_mul_right (2*A797Restore.a q+1)
    (show 1≤AutoRank.wt weights522 (A797Restore.a q) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by have g := A797Restore.smaller q; omega) lo)

private theorem phase1387 (i : Nat) (h : A11OrderedRestoration.Row1387 i)
    (ih : ∀ j, newRank j<newRank i → Transfer j) : Transfer i := by
  let q := i/2048
  let root : Prog := ⟨1387,2048⟩
  let p : Prog := ⟨292,432⟩
  have eq : i=root.at q := by unfold A11OrderedRestoration.Row1387 at h; unfold root q Prog.at; dsimp only; omega
  rw [eq] at ih ⊢
  have hi := AutoRank.upper weights522 p.a p.d q
  rw [show AutoRank.high weights522 p.a p.d=1 by decide +kernel] at hi
  have h1 := Nat.mul_le_mul_right (2*p.at q+1) hi
  rw [Nat.one_mul] at h1
  have lo := Nat.mul_le_mul_right (2*root.at q+1) (show 1≤AutoRank.wt weights522 (root.at q) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have sb : p.at q<root.at q := by unfold p root Prog.at; dsimp only; omega
  have down : newRank (p.at q)<newRank (root.at q) := by
    unfold newRank AutoRank.rank
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (by omega) lo)
  have tr := ih _ down
  intro hx
  have m0 := shift_meet (xp root) 9 (xp p) 2 (by decide +kernel) q
  have m1 := shift_meet (yp p) 0 (yp root) 7 (by decide +kernel) q
  rw [xp_at,xp_at] at m0
  rw [yp_at,yp_at] at m1
  exact m1 (tr (m0 hx))

private theorem restore205 (B a t : Nat) (hb : 32768≤B) (slack : Slack B a (Base0A11Cut205.a t)) (get : Get a)
    (ih : ∀ j, newRank j<newRank (Base0A11Cut205.a t) → Transfer j) : Transfer (Base0A11Cut205.a t) := by
  have sm : Slack 32768 a (Base0A11Cut205.a t) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 hb)) slack
  by_cases even : t%2=0
  · have eq : t=2*(t/2) := by omega
    rw [eq] at ih sm ⊢
    by_cases h : (t/2)%64=46
    · let u := t/2/64
      have eu : t/2=46+64*u := by unfold u; omega
      rw [eu] at sm ⊢
      by_cases h0 : u%3=0
      · have e : u=0+3*(u/3) := by omega
        rw [e] at sm ⊢
        exact Tail205Exceptional.r6 _ _ sm get
      · by_cases h1 : u%3=1
        · have e : u=1+3*(u/3) := by omega
          rw [e] at sm ⊢
          exact Tail205Exceptional.r15 _ _ sm get
        · have e : u=2+3*(u/3) := by omega
          rw [e] at sm ⊢
          exact Tail205Exceptional.r24 _ _ sm get
    · exact TailEarly205.even205 _ h ih
  · by_cases h : t%4=1
    · have eq : t=1+4*(t/4) := by omega
      rw [eq] at sm ⊢
      exact TailEarly205.odd259 _ _ sm get
    · have eq : t=3+4*(t/4) := by omega
      rw [eq] at sm ⊢
      exact TailEarly205.odd547 _ _ sm get

theorem descend (B a R : Nat) (hb : 512≤B) (h34 : 4194304≤B) (get : Get a) :
    ∀ j, newRank j≤R → Fence R j → Slack B a j → ¬Transfer j → BoundedObstruction B a R := by
  have aux : ∀ r : Nat, r≤R → ∀ j, newRank j=r → Fence R j → Slack B a j → ¬Transfer j → BoundedObstruction B a R := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih hr j eq fence slack bad
    by_cases st : Strict54 j
    · apply Classical.byContradiction
      intro none
      apply bad
      apply solveStrict j st
      intro k down
      exact Classical.byContradiction (fun fail=>none
        (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
          (TailBudget.descend B a _ _ slack down) fail))
    ·
      by_cases low34 : (TailCut34All.Cut j ∨ A1563R38.Hit j ∨ A1563Clock.Hit j ∨ A797Prelude.Phase797 j ∨ CollatzResidualBase0Rank0A111431.Hit j ∨ A11OrderedRestoration.Row1387 j ∨ Handled1917 j) ∨ EarlyAdmit j
      · rcases low34 with (⟨t,rfl⟩|⟨t,rfl,ht⟩|clock|h797|⟨t,rfl⟩|h1387|⟨t,rfl,ht⟩)|earlyA
        · apply Classical.byContradiction
          intro none
          apply bad
          have sl : Slack 4194304 a (A1563Cut34.a t) :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 h34)) slack
          apply TailCut34All.branch t a sl get
          intro k less
          exact Classical.byContradiction (fun fail=>none
            (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
        · apply Classical.byContradiction
          intro none
          apply bad
          apply TailR38Fixed.branch t ht
          intro k less
          exact Classical.byContradiction (fun fail=>none
            (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
        · apply Classical.byContradiction
          intro none
          apply bad
          apply TailClockFixed.branch j clock
          intro k less
          exact Classical.byContradiction (fun fail=>none
            (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
        · apply Classical.byContradiction
          intro none
          apply bad
          apply phase797 j h797
          intro k less
          exact Classical.byContradiction (fun fail=>none
            (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
        · apply Classical.byContradiction
          intro none
          apply bad
          apply Tail1431Fixed.branch t
          intro k less
          exact Classical.byContradiction (fun fail=>none
            (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
        · apply Classical.byContradiction
          intro none
          apply bad
          apply phase1387 j h1387
          intro k less
          exact Classical.byContradiction (fun fail=>none
            (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
        · apply Classical.byContradiction
          intro none
          apply bad
          by_cases odd : t%2=1
          · have hodd : t=1+2*(t/2) := by omega
            rw [hodd] at eq fence slack ⊢
            apply Tail1917Partial.oddBranch
            intro k less
            exact Classical.byContradiction (fun fail=>none
              (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
                (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
          · by_cases direct : t%4=2
            · have eq : t=2+4*(t/4) := by omega
              rw [eq]
              exact Tail1917Partial.directBranch _
            · have ht3 : t%3≠1 := by
                rcases ht with h|h
                · omega
                · exact h
              have sl : Slack 33 a (A7971917.rowA t) :=
                Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 (show 33≤B by omega))) slack
              by_cases zero : t%3=0
              · have eq : t=3*(t/3) := by omega
                rw [eq] at sl ⊢
                exact Tail1917Partial.safe0 _ _ sl get
              · exact Tail1917Safe2.all t a (by omega) sl get
        · rcases earlyA with (h443|h205|h343)|highV
          · have hj : j=Base0A11443.a (j/2048) := by unfold Base0A11443.a; omega
            rw [hj] at eq fence slack bad
            apply Classical.byContradiction
            intro none
            apply bad
            apply TailEarly205.phase443
            intro k less
            exact Classical.byContradiction (fun fail=>none
              (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
                (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
          · have hj : j=Base0A11Cut205.a (j/256) := by unfold Base0A11Cut205.a; omega
            rw [hj] at eq fence slack bad
            apply Classical.byContradiction
            intro none
            apply bad
            apply restore205 B a _ (by omega) slack get
            intro k less
            exact Classical.byContradiction (fun fail=>none
              (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
                (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
          · have hj : j=Base0A11855.a (j/512) := by unfold Base0A11855.a; omega
            rw [hj] at slack bad
            exact (bad (TailEarly343.all _ a (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 (show 1048576≤B by omega))) slack) get)).elim
          · exact (bad (TailVecinosReverse.allHigh j a highV (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 (show 2048≤B by omega))) slack) get)).elim
      · by_cases e1563 : Early1563 j
        · apply Classical.byContradiction
          intro none
          apply bad
          have lower : ∀ k, NewDown j k → Transfer k := by
            intro k down
            exact Classical.byContradiction (fun fail=>none
              (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                (TailBudget.descend B a _ _ slack down) fail))
          rcases e1563 with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
          · exact Tail1563Early.q37 t lower
          · exact Tail1563Early.j49 t lower
          · exact Tail1563Early.j33 t lower
          · exact Tail1563Early.cut47 B t a (by omega) slack get lower
        · by_cases block : P53Block1365.Block j
          · apply Classical.byContradiction
            intro none
            apply bad
            apply Tail1365Outer.solve B j a (by omega) block slack get
            intro k down
            exact Classical.byContradiction (fun fail=>none
              (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                (TailBudget.descend B a _ _ slack down) fail))
          · by_cases hp : AllP28 j
            · obtain ⟨t,h,d,rfl,hh,line⟩ := hp
              apply Classical.byContradiction
              intro none
              apply bad
              apply TailP28Uniform.branch t h d hh line
              intro k less
              exact Classical.byContradiction (fun fail=>none
                (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
                  (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail))
            · by_cases early : P53Weighted.Need j ∧ ¬P53Balance.Live j
              · apply Classical.byContradiction
                intro none
                apply bad
                apply TailNeedStrict.solve j early.1 early.2
                intro k down
                exact Classical.byContradiction (fun fail=>none
                  (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                    (TailBudget.descend B a _ _ slack down) fail))
              · by_cases live : LiveNow j
                · by_cases cov : TailGateLiveScope.Covered j
                  · apply Classical.byContradiction
                    intro none
                    apply bad
                    exact TailGateLiveScope.solves j live cov (fun k _ down =>
                      Classical.byContradiction (fun fail=>none
                        (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                          (TailBudget.descend B a j k slack down) fail)))
                  · have old : Gate92V7OnMature.Candidate j := by
                      apply Classical.byContradiction
                      intro no
                      exact bad (TailRankRestoreRecent.restore a get j live no
                        (TailSlack512.down a j (TailBudget.weaken B a _ hb slack)))
                    have joint := TailGateLiveScope.oldOnly old cov
                    by_cases earlier : Full2065.Candidate j
                    · rcases earlier with level|⟨t,rfl⟩
                      · by_cases b2 : Blind2.Removed j
                        · rcases b2 with prev|⟨t,rfl⟩
                          · rcases prev with (old|⟨t,rfl⟩)|⟨t,rfl⟩
                            · rcases old with (older|⟨k,rfl⟩)|⟨k,rfl⟩
                              · rcases older with (oldHost|⟨k,rfl⟩)|⟨t,rfl⟩
                                · by_cases hH : HostAll.Cut j
                                  · obtain ⟨t,rfl⟩ := hH
                                    apply Classical.byContradiction
                                    intro none
                                    apply bad
                                    exact TailHostAllBridge.solve t a get (TailBudget.weaken B a _ hb slack) (fun k less =>
                                      Classical.byContradiction (fun fail=>none
                                        (ih _ (by omega) (by omega) k rfl (Or.inl (by omega))
                                          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (Nat.le_of_lt less)) slack) fail)))
                                  · apply Classical.byContradiction
                                    intro none
                                    apply bad
                                    exact TailHostMultiRules.solve j oldHost hH (fun k down =>
                                      Classical.byContradiction (fun fail=>none
                                        (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                                          (TailBudget.descend B a _ _ slack down) fail)))
                                · apply Classical.byContradiction
                                  intro none
                                  apply bad
                                  apply Ports45.bridge k
                                  have down := TailHostPortsDown.allDown k
                                  exact Classical.byContradiction (fun fail=>none
                                    (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) _ rfl (Or.inl (by unfold NewDown at down; omega))
                                      (TailBudget.descend B a _ _ slack down) fail))
                                · apply Classical.byContradiction
                                  intro none
                                  apply bad
                                  apply Host61TwoPorts.from_two t
                                  · have down := TailHostPortsDown.down61_167 t
                                    exact Classical.byContradiction (fun fail=>none
                                      (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) _ rfl (Or.inl (by unfold NewDown at down; omega))
                                        (TailBudget.descend B a _ _ slack down) fail))
                                  · have down := TailHostPortsDown.down61_1021 t
                                    exact Classical.byContradiction (fun fail=>none
                                      (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) _ rfl (Or.inl (by unfold NewDown at down; omega))
                                        (TailBudget.descend B a _ _ slack down) fail))
                              · exact (bad (TailNetOuter.restore15 k a (TailBudget.weaken B a _ hb slack) get)).elim
                              · exact (bad (TailNetOuter.restore11 k a (TailBudget.weaken B a _ hb slack) get)).elim
                            · exact (bad (TailDown273Outer.restoreJ t a (TailBudget.weaken B a _ hb slack) get)).elim
                            · exact (bad (TailDown273Outer.restoreA t a (TailBudget.weaken B a _ hb slack) get)).elim
                          · exact (bad (TailBlind2Outer.transferFamily t a (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack)) get)).elim
                        · have lvl := ((CollatzResidualBase0Rank0P53Level41.accumulated j).mp level).resolve_left b2
                          have nobase : ¬SixGate.Base j := by
                            intro hb
                            rcases hb with old|v
                            · exact b2 old
                            · exact cov (.inr (.inr v))
                          apply Classical.byContradiction
                          intro none
                          apply bad
                          exact Level41.joint_base j lvl live nobase (fun k _ _ down =>
                            Classical.byContradiction (fun fail=>none
                              (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                                (TailBudget.descend B a j k slack down) fail)))
                      · exact (bad (TailFull2065Outer.restore_full t a (TailSlack512.weaken a _ (TailBudget.weaken B a _ hb slack)) get)).elim
                    · exact (bad (restore B a j hb get slack joint earlier)).elim
                · by_cases was : CollatzResidualBase0Rank0P53Joint73_1107_85.WasPending j
                  · apply Classical.byContradiction
                    intro none
                    have lower : ∀ k, NewDown j k → Transfer k := fun k down =>
                      Classical.byContradiction (fun fail=>none
                        (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                          (TailBudget.descend B a _ _ slack down) fail))
                    apply bad
                    by_cases h73 : j%2048=73
                    · exact TailPhase73Strict.phase73_all j h73 lower
                    by_cases h1107 : Phase1107GuardedCandidate.Cut j
                    · obtain ⟨t,rfl,_⟩ := h1107
                      apply Phase1107Outside73.transfer t
                      intro k _ _ _ _ _ down _
                      exact lower k down
                    by_cases h85 : Joint73_1107_85.Cut85 j
                    · exact Joint73_1107_85.direct h85
                    by_cases hc : Phase1107AdaptiveNet.Cut j
                    · exact Phase1107AdaptiveNet.direct hc
                    have pn : Salida545875.Pending j :=
                      ⟨was,fun h => h.elim h73 (fun z=>z.elim h1107 h85),hc⟩
                    have hn : NineCRT.Cut j := Classical.byContradiction (fun h => live ⟨pn,h⟩)
                    apply Nine1107Complete.pay j hn
                    intro k _ down
                    exact lower k down
                  · by_cases hf : Handled B j
                    · apply Classical.byContradiction
                      intro none
                      apply bad
                      apply restoreFlat B a j get slack ?_ hf
                      intro k down
                      exact Classical.byContradiction (fun fail => none
                        (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) k rfl (Or.inl (by unfold NewDown at down; omega))
                          (TailBudget.descend B a _ _ slack down) fail))
                    · by_cases ra : R107Adaptive.Added135 j
                      · obtain ⟨t,rfl⟩ := ra
                        apply Classical.byContradiction
                        intro none
                        apply bad
                        apply R107Adaptive.transport (R107Adaptive.splice t)
                        have down := R107Adaptive.price (R107Adaptive.parameter t)
                        exact Classical.byContradiction (fun fail=>none
                          (ih _ (by unfold NewDown at down; omega) (by unfold NewDown at down; omega) _ rfl (Or.inl (by unfold NewDown at down; omega))
                            (TailBudget.descend B a _ _ slack down) fail))
                      · by_cases r1 : ∃ t, j=Phase829Books.r1_a t
                        · obtain ⟨t,rfl⟩ := r1
                          exact (bad (TailOld829Budget.r1 B t a hb slack get)).elim
                        · by_cases big : 131072≤B
                          · by_cases r0 : ∃ t, j=Phase829Books.r0_a t
                            · obtain ⟨t,rfl⟩ := r0
                              exact (bad (TailOld829Budget.r0 B t a big slack get)).elim
                            · exact ⟨j,by omega,fence,slack,bad,st,was,ra,r1,fun _=>r0,hf,early,block,hp,e1563,low34⟩
                          · exact ⟨j,by omega,fence,slack,bad,st,was,ra,r1,fun b=>(big b).elim,hf,early,block,hp,e1563,low34⟩
  exact fun j hr f p b => aux _ hr j rfl f p b
theorem nonStock (B a R : Nat) (hb : 1073741824≤B) (o : BoundedObstruction B a R) :
    ∃ j, newRank j≤R ∧ Fence R j ∧ Slack B a j ∧ ¬Transfer j ∧ ¬Strict54 j ∧ ¬P53Weighted.Stock j ∧ ¬AllP28 j ∧ ¬Early1563 j ∧ ¬((TailCut34All.Cut j ∨ A1563R38.Hit j ∨ A1563Clock.Hit j ∨ A797Prelude.Phase797 j ∨ CollatzResidualBase0Rank0A111431.Hit j ∨ A11OrderedRestoration.Row1387 j ∨ Handled1917 j) ∨ EarlyAdmit j) := by
  obtain ⟨j,hr,fence,slack,bad,st,was,ra,r1,r0,flat,early,block,hp,e1563,low34⟩ := o
  refine ⟨j,hr,fence,slack,bad,st,?_,hp,e1563,low34⟩
  intro stock
  apply early
  refine ⟨⟨stock,block⟩,?_⟩
  intro live
  have hneed : P53Weighted.Need j := ((P53Local521.liveSpec j).mp live.1).1
  have hadmitted : A11OrderedRestoration.Admitted j := hneed.1.1
  have hprior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted j := hadmitted.1
  have helig : VecinosResiduals.Eligible0 j := hprior.2.1
  have h3 : ¬3 ∣ j+1 := helig.1
  have nt : (j+1)%3≠0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  apply was
  refine ⟨live,ra,?_,?_,?_⟩
  ·
    intro ph
    apply flat
    by_cases h : j%6144=51
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold Phase51RouteBooks.r0_a; omega⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,j/6144,by unfold Phase51RouteBooks.r2_a; omega⟩)))))))))
  ·
    intro ph
    apply flat
    by_cases h : j%6144=1569
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold Phase1569RouteBooks.r0_a; omega⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold Phase1569RouteBooks.r2_a; omega⟩))))))))
  · intro removed
    rcases removed with block|ph
    · rcases block with ph|ph|ph|ph
      · exact flat (Or.inl ⟨by omega,j/2048,by unfold MultiPhaseBooks.r2041_a; omega⟩)
      · exact flat (Or.inr (Or.inl ⟨by omega,j/2048,by unfold MultiPhaseBooks.r555_a; omega⟩))
      ·
        apply flat
        by_cases h : j%6144=1239
        · exact Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold MultiPhaseBooks.r1239a_a; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold MultiPhaseBooks.r1239b_a; omega⟩))))
      ·
        apply flat
        by_cases h : j%6144=405
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold MultiPhaseBooks.r405a_a; omega⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,j/6144,by unfold MultiPhaseBooks.r405b_a; omega⟩))))))
    · by_cases h : j%6144=829
      · exact r0 (by omega) ⟨j/6144,by unfold Phase829Books.r0_a; omega⟩
      · exact r1 ⟨j/6144,by unfold Phase829Books.r1_a; omega⟩

theorem priorBoundary (B outer R : Nat) (hb : 1073741824≤B) (o : BoundedObstruction B outer R) :
    ∃ j, newRank j≤R ∧ Fence R j ∧ Slack B outer j ∧ ¬Transfer j ∧ ¬Strict54 j ∧ ¬TailCleanLast54.Prior j ∧ ¬16384 ∣ j+2 := by
  obtain ⟨j,hr,fence,slack,fail,st,stock,p28,early,excl⟩ := nonStock B outer R hb o
  refine ⟨j,hr,fence,slack,fail,st,?_,fun h => excl (Or.inr (Or.inr h))⟩
  intro prior
  have oldExcl : ¬(TailCut34All.Cut j ∨ A1563R38.Hit j ∨ A1563Clock.Hit j ∨ A797Prelude.Phase797 j ∨ CollatzResidualBase0Rank0A111431.Hit j ∨ A11OrderedRestoration.Row1387 j ∨ Handled1917 j) := fun h => excl (Or.inl h)
  have noEarly : ¬EarlyAdmit j := fun h => excl (Or.inr h)
  have noFavor : ¬CollatzResidualBase0Rank0A11Favorable.Removed j := fun h => fail (CollatzResidualBase0Rank0A11Favorable.transferRemoved h)
  have admitted : A11OrderedRestoration.Admitted j :=
    ⟨prior,noFavor,fun h => noEarly (Or.inl (Or.inl h)),fun h => noEarly (Or.inl (Or.inr (Or.inl h))),fun h => noEarly (Or.inl (Or.inr (Or.inr h))),fun h => oldExcl (Or.inr (Or.inl h))⟩
  apply stock
  refine ⟨admitted,?_⟩
  intro h
  change CollatzResidualBase0Rank0A1563P28Q37.Old j ∨ CollatzResidualBase0Rank0A1563P28Q37.Added j at h
  rcases h with (((core | (((clock | r47) | h4) | r36)) | (p34 | j33)) | j49) | (p28old | q37)
  · rcases core with ((h1431 | (h1917 | h1387)) | h797)
    · exact oldExcl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1431)))))
    · apply oldExcl
      right; right; right; right; right; right
      have eq : j=A7971917.rowA (j/2048) := by unfold A11OrderedRestoration.Row1917 at h1917; unfold A7971917.rowA; omega
      refine ⟨j/2048,eq,Or.inr ?_⟩
      intro mod1
      have helig := admitted.1.2.1.1
      apply helig
      apply Nat.dvd_of_mod_eq_zero
      rw [eq]
      unfold A7971917.rowA
      omega
    · exact oldExcl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1387))))))
    · exact oldExcl (Or.inr (Or.inr (Or.inr (Or.inl h797))))
  · exact oldExcl (Or.inr (Or.inr (Or.inl clock)))
  · exact early (Or.inr (Or.inr (Or.inr r47)))
  · exact oldExcl (Or.inl (A1563Cut34.includesFamily (A1563Cut36.includesFamily h4)))
  · exact oldExcl (Or.inl (A1563Cut34.includesFamily r36))
  · exact oldExcl (Or.inl p34)
  · exact early (Or.inr (Or.inr (Or.inl j33)))
  · exact early (Or.inr (Or.inl j49))
  · obtain ⟨n,k,e,eq,hh,he,_⟩ := p28old
    exact p28 ⟨n,k,e,eq,hh,he⟩
  · exact early (Or.inl q37)



theorem fromSlack (B outer j : Nat) (hb : 1073741824≤B)
    (get : Get outer) (s : Slack B outer j) (bad : ¬Transfer j) :
    ∃ k, newRank k≤newRank j ∧ Slack B outer k ∧ ¬Transfer k ∧ ¬Strict54 k ∧
      ¬TailCleanLast54.Prior k ∧ ¬16384∣k+2 := by
  obtain ⟨k,_,f,sl,b,st,np,nh⟩ := priorBoundary B outer (newRank j+1) hb
    (descend B outer (newRank j+1) (by omega) (by omega) get j (by omega) (Or.inl (by omega)) s bad)
  have le : newRank k≤newRank j := by
    rcases f with small|pr
    · omega
    · exact (np pr).elim
  exact ⟨k,le,sl,b,st,np,nh⟩

theorem fromPrior (B outer j : Nat) (hb : 1073741824≤B)
    (get : Get outer) (s : Slack B outer j) (bad : ¬Transfer j)
    (pr : TailCleanLast54.Prior j) :
    ∃ k, newRank k<newRank j ∧ Slack B outer k ∧ ¬Transfer k ∧ ¬Strict54 k ∧
      ¬TailCleanLast54.Prior k ∧ ¬16384∣k+2 := by
  obtain ⟨k,_,f,sl,b,st,np,nh⟩ := priorBoundary B outer (newRank j) hb
    (descend B outer (newRank j) (by omega) (by omega) get j (by omega) (Or.inr pr) s bad)
  exact ⟨k,f.elim id (fun p => (np p).elim),sl,b,st,np,nh⟩

end ShadowPriorRanked
