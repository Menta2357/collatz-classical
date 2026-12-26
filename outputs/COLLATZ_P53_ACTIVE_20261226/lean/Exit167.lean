import LR167
import SixGate
namespace Exit167
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def a (v : Nat) := 286397345867943+12116574790945106558976*v
def j (t : Nat) := 431052898137+36472996377170786403*t
def b (t : Nat) := 6078832873212763779+12157665459056928801*t
def c (t : Nat) := 54709495858914874017+109418989131512359209*t
def Allowed (v i : Nat) := LiveNow i ∧ ¬Joint1001.Candidate i ∧ i%2048≠167 ∧ P53Balance.NewDown (a v) i
def Guard (v : Nat) := (∃ t, v=2*t ∧ Allowed v (j t)) ∨
    (∃ t, v=1+2*t ∧ Allowed v (b t) ∧ Allowed v (c t))
def Cut (i : Nat) := ∃ v, Guard v ∧ i=a v
def Candidate (i : Nat) := Joint1001.Candidate i ∨ Cut i
theorem even (t : Nat) (p : Transfer (j t)) : Transfer (a (2*t)) := by
  let z : Prog := ⟨286397345867943,24233149581890213117952⟩
  let f : Prog := ⟨431052898137,36472996377170786403⟩
  have l := shift_meet (xp z) 49 (xp f) 0 (by decide +kernel) t
  have r := shift_meet (yp f) 0 (yp z) 49 (by decide +kernel) t
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at r
  rw [show a (2*t)=z.at t by dsimp [a,z,Prog.at]; omega]
  exact fun h => r (p (l h))
theorem odd (t : Nat) (p : Transfer (b t)) (q : Transfer (c t)) : Transfer (a (1+2*t)) := by
  let z : Prog := ⟨12116575077342452426919,24233149581890213117952⟩
  let f : Prog := ⟨6078832873212763779,12157665459056928801⟩
  let g : Prog := ⟨54709495858914874017,109418989131512359209⟩
  have l := shift_meet (xp z) 49 (xp f) 0 (by decide +kernel) t
  have m := shift_meet (yp f) 0 (xp g) 0 (by decide +kernel) t
  have r := shift_meet (yp g) 0 (yp z) 49 (by decide +kernel) t
  rw [xp_at,xp_at] at l
  rw [yp_at,xp_at] at m
  rw [yp_at,yp_at] at r
  rw [show a (1+2*t)=z.at t by dsimp [a,z,Prog.at]; omega]
  exact fun h => r (q (m (p (l h))))
theorem pay (rem : Rest Candidate) {i : Nat} (h : Cut i) : Transfer i := by
  have get : ∀ v j, Allowed v j → Transfer j := by
    rintro v l ⟨live,out,ph,_⟩
    apply rem l live
    rintro (old|⟨w,_,rfl⟩)
    · exact out old
    · unfold a at ph; omega
  rcases h with ⟨v,hv,rfl⟩
  rcases hv with ⟨t,rfl,p⟩|⟨t,rfl,p,q⟩
  · exact even t (get _ _ p)
  · exact odd t (get _ _ p) (get _ _ q)
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro r i hl hn
    exact r i hl (fun o => hn (.inl o))
  · intro r i hl hn
    by_cases h : Cut i
    · exact pay r h
    · exact r i hl (fun z => z.elim hn h)
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,hn,o|c⟩
    · exact (hn o).elim
    · exact c
  · intro h
    refine ⟨?_,?_,.inr h⟩ <;> obtain ⟨v,_,rfl⟩ := h <;>
      rw [show a v = LR167.a (2+81*(1048576*v)) by unfold a LR167.a; omega]
    · exact (LR167.fresh _).1
    · exact (LR167.fresh _).2
def sample (t : Nat) := 431052898137+74696696580445770553344*t

theorem live_a (t : Nat) : LiveNow (sample t) ∧ ¬Base (sample t) := by
  unfold sample
  apply guardedSource 431052898137 74696696580445770553344 1881 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 431052898137+74696696580445770553344*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 431052898137+74696696580445770553344*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem available_a (t : Nat) : LiveNow (sample t) ∧ ¬Joint1001.Candidate (sample t) := by
  have hl := live_a t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨⟨s,es⟩ | ⟨s,es⟩⟩)
  · rcases prior with post | ⟨s,es⟩
    · rcases post with old | ⟨s,es⟩
      · rcases old with full | ⟨s,es⟩
        · rcases full with before | ⟨s,es⟩
          · rcases before with base | ⟨s,es⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (sample t)).mp base with removed | level
              · exact hl.2 (Or.inl removed)
              · obtain ⟨r,er⟩ := level
                unfold sample at er
                omega
            · unfold Full2065.a sample at es
              omega
          · unfold Full2065.c sample at es
            omega
        · unfold No1873.k sample at es
          omega
      · unfold No1793.p sample at es
        omega
    · unfold No1793.q sample at es
      omega
  · unfold No1855.u sample at es
    omega
  · unfold No1855.v sample at es
    omega

theorem valid (w : Nat) : Guard (4096*w) := by
  refine Or.inl ⟨2048*w, by omega, ?_⟩
  unfold Allowed
  rw [show j (2048*w)=sample w by unfold j sample; omega]
  exact ⟨(available_a w).1,(available_a w).2,by unfold sample; omega,
    by rw [show a (4096*w)=286397345867943+49629490343711156465565696*w by unfold a; omega]
       exact AutoRank.sound P53Balance.weights522 ⟨286397345867943,49629490343711156465565696,431052898137,74696696580445770553344⟩ (by decide +kernel) w⟩
theorem priced (v : Nat) (hv : Guard v) (ih : Below (a v)) : Transfer (a v) := by
  have get : ∀ i, Allowed v i → Transfer i := fun i h => ih i h.1 h.2.2.2
  rcases hv with ⟨t,rfl,p⟩|⟨t,rfl,p,q⟩
  · exact even t (get _ p)
  · exact odd t (get _ p) (get _ q)
theorem family (w : Nat) (ih : Below (a (4096*w))) : Transfer (a (4096*w)) :=
  priced _ (valid w) ih
end Exit167
