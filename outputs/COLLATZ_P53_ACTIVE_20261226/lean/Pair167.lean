import Exit167
namespace Pair167
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def A (w : Nat) := 1563038148318316091975847+49629490343711156465565696*w
def Cut (i : Nat) := ∃ w, i=A w
def Candidate (i : Nat) := Joint1001.Candidate i ∨ Cut i
def Usable (i : Nat) := LiveNow i ∧ ¬Joint1001.Candidate i ∧ i%2048≠167
def Take (i : Nat) := Transfer i ∨ Usable i

def J (t : Nat) := 1568338844505712414087+49797797720297180368896*t
theorem takeJ (t : Nat) : Take (J t) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (J t)
  · exact Or.inl (P53Flex.neighborTransfer ng)
  by_cases dr : Base0Direct27.Direct (J t)
  · exact Or.inl (Base0Direct27.transfer _ dr)
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (J t)
  · exact Or.inl (CollatzResidualBase0Rank0A11Favorable.transferRemoved fv)
  have hl := guardedSource 1568338844505712414087 49797797720297180368896 1415 t (by omega)
    (by unfold sep OldPhase
        refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ng dr fv
  refine Or.inr ⟨hl.1, ?_, by unfold J; omega⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (J t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold J at er
                omega
            · unfold Full2065.a J at es
              omega
          · unfold Full2065.c J at es
            omega
        · unfold No1873.k J at es
          omega
      · unfold No1793.p J at es
        omega
    · unfold No1793.q J at es
      omega
  · unfold No1855.u J at es
    omega
  · unfold No1855.v J at es
    omega

theorem rankJ (t : Nat) : P53Balance.NewDown (A t) (J t) :=
  AutoRank.sound P53Balance.weights522 ⟨1563038148318316091975847,49629490343711156465565696,1568338844505712414087,49797797720297180368896⟩ (by decide +kernel) t

def K (t : Nat) := 12546710756045699312701+398382381762377442951168*t
theorem takeK (t : Nat) : Take (K t) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (K t)
  · exact Or.inl (P53Flex.neighborTransfer ng)
  by_cases dr : Base0Direct27.Direct (K t)
  · exact Or.inl (Base0Direct27.transfer _ dr)
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (K t)
  · exact Or.inl (CollatzResidualBase0Rank0A11Favorable.transferRemoved fv)
  have hl := guardedSource 12546710756045699312701 398382381762377442951168 1085 t (by omega)
    (by unfold sep OldPhase
        refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ng dr fv
  refine Or.inr ⟨hl.1, ?_, by unfold K; omega⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (K t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold K at er
                omega
            · unfold Full2065.a K at es
              omega
          · unfold Full2065.c K at es
            omega
        · unfold No1873.k K at es
          omega
      · unfold No1793.p K at es
        omega
    · unfold No1793.q K at es
      omega
  · unfold No1855.u K at es
    omega
  · unfold No1855.v K at es
    omega

theorem rankK (t : Nat) : P53Balance.NewDown (A t) (K t) :=
  AutoRank.sound P53Balance.weights522 ⟨1563038148318316091975847,49629490343711156465565696,12546710756045699312701,398382381762377442951168⟩ (by decide +kernel) t

def C (t : Nat) := 7057524800275705863393+224090089741337311660032*t
theorem takeC (t : Nat) : Take (C t) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (C t)
  · exact Or.inl (P53Flex.neighborTransfer ng)
  by_cases dr : Base0Direct27.Direct (C t)
  · exact Or.inl (Base0Direct27.transfer _ dr)
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (C t)
  · exact Or.inl (CollatzResidualBase0Rank0A11Favorable.transferRemoved fv)
  have hl := guardedSource 7057524800275705863393 224090089741337311660032 1249 t (by omega)
    (by unfold sep OldPhase
        refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ng dr fv
  refine Or.inr ⟨hl.1, ?_, by unfold C; omega⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (C t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold C at er
                omega
            · unfold Full2065.a C at es
              omega
          · unfold Full2065.c C at es
            omega
        · unfold No1873.k C at es
          omega
      · unfold No1793.p C at es
        omega
    · unfold No1793.q C at es
      omega
  · unfold No1855.u C at es
    omega
  · unfold No1855.v C at es
    omega

theorem rankC (t : Nat) : P53Balance.NewDown (A t) (C t) :=
  AutoRank.sound P53Balance.weights522 ⟨1563038148318316091975847,49629490343711156465565696,7057524800275705863393,224090089741337311660032⟩ (by decide +kernel) t

theorem relation (w : Nat) : K w = 8*J w+5 ∧ C w = Exit167.c (64+2048*w) ∧ A w = Exit167.a (129+4096*w) := by
  unfold A C K J Exit167.c Exit167.a
  omega
theorem route (w : Nat) (j : Transfer (J w)) (k : Transfer (K w)) (c : Transfer (C w)) : Transfer (A w) := by
  have l := shift_meet (xp ⟨1563038148318316091975847,49629490343711156465565696⟩) 60 (xp ⟨1568338844505712414087,49797797720297180368896⟩) 12 (by decide +kernel) w
  rw [xp_at,xp_at] at l
  have mid := shift_meet (yp ⟨1568338844505712414087,49797797720297180368896⟩) 12 (xp ⟨12546710756045699312701,398382381762377442951168⟩) 15 (by decide +kernel) w
  rw [yp_at,xp_at] at mid
  have out := shift_meet (yp ⟨12546710756045699312701,398382381762377442951168⟩) 15 (xp ⟨7057524800275705863393,224090089741337311660032⟩) 11 (by decide +kernel) w
  rw [yp_at,xp_at] at out
  have r := shift_meet (yp ⟨7057524800275705863393,224090089741337311660032⟩) 0 (yp ⟨1563038148318316091975847,49629490343711156465565696⟩) 49 (by decide +kernel) w
  rw [yp_at,yp_at] at r

  exact fun h => r (c (out (k (mid (j (l h))))))
theorem priced (w : Nat) (ih : Below (A w)) : Transfer (A w) := by
  have get : ∀ i, Take i → P53Balance.NewDown (A w) i → Transfer i :=
    fun i h p => h.elim id (fun e => ih i e.1 p)
  exact route w (get _ (takeJ w) (rankJ w)) (get _ (takeK w) (rankK w)) (get _ (takeC w) (rankC w))
theorem pay (r : Rest Candidate) (w : Nat) : Transfer (A w) := by
  have get : ∀ i, Take i → Transfer i := by
    rintro i (p|⟨l,h,q⟩)
    · exact p
    · apply r i l
      rintro (old|⟨t,rfl⟩)
      · exact h old
      · unfold A at q; omega
  exact route w (get _ (takeJ w)) (get _ (takeK w)) (get _ (takeC w))
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro r i hl hn
    exact r i hl (fun o => hn (.inl o))
  · intro r i hl hn
    by_cases h : Cut i
    · obtain ⟨w,rfl⟩ := h
      exact pay r w
    · exact r i hl (fun z => z.elim hn h)
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,hn,o|c⟩
    · exact (hn o).elim
    · exact c
  · intro h
    obtain ⟨w,rfl⟩ := h
    refine ⟨?_,?_,.inr ⟨w,rfl⟩⟩ <;> rw [(relation w).2.2] <;> unfold Exit167.a <;>
      rw [show 286397345867943+12116574790945106558976*(129+4096*w) = LR167.a (2+81*(1048576*(129+4096*w))) by unfold LR167.a; omega]
    · exact (LR167.fresh _).1
    · exact (LR167.fresh _).2
end Pair167
