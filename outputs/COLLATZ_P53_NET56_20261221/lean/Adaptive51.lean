import Wide51

namespace Adaptive51
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Dual51
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def origin (t : Nat) := 51 + 2048*t
def implication (x y : Nat) := Converges x → Converges y
def S (p : Nat) := implication (2+3*p) (1+p)

theorem normalized (t : Nat) : Transfer (origin t) ↔ S (55+2187*t) := by
  have x : Path (X (origin t)) 11 (167+6561*t) 7 3031 "OOEOOOOEOEE" := by
    have H : Path 155 11 167 7 3031 "OOEOOOOEOEE" := by unfold Path; decide +kernel
    rw [show X (origin t)=155+6144*t by unfold X origin; omega]
    exact liftAffine (z:=3) H (by decide) (by decide) t
  have y : Path (Y (origin t)) 11 (56+2187*t) 4 1531 "OEEEEOOEEEO" := by
    have H : Path 1397 11 56 4 1531 "OEEEEOOEEEO" := by unfold Path; decide +kernel
    rw [show Y (origin t)=1397+55296*t by unfold Y origin; omega]
    exact liftAffine (z:=27) H (by decide) (by decide) t
  unfold Transfer S implication
  rw [pathConv x,pathConv y, show 2+3*(55+2187*t)=167+6561*t by omega,
      show 1+(55+2187*t)=56+2187*t by omega]

theorem move (x y n : Nat) : implication x y ↔ implication (orbit x n) (orbit y n) := by
  unfold implication
  rw [converges_shift x n, converges_shift y n]

theorem divide4 (n : Nat) : S (4*n) ↔ S (3*n) := by
  unfold S
  rw [move _ _ 2]
  have x : orbit (2+3*(4*n)) 2 = 2+3*(3*n) := by
    change shortcut (shortcut (2+3*(4*n))) = _
    rw [show shortcut (2+3*(4*n))=1+6*n by unfold shortcut; split <;> omega]
    unfold shortcut; split <;> omega
  have y : orbit (1+4*n) 2 = 1+3*n := by
    change shortcut (shortcut (1+4*n)) = _
    rw [show shortcut (1+4*n)=2+6*n by unfold shortcut; split <;> omega]
    unfold shortcut; split <;> omega
  rw [x,y]

theorem peel (r d : Nat) : S (4^r*d) ↔ S (3^r*d) := by
  induction r generalizing d with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
        show 4^r*4*d=4*(4^r*d) by ac_rfl,
        divide4,show 3*(4^r*d)=4^r*(3*d) by ac_rfl,ih,Nat.mul_assoc]

theorem normalizeAll (p : Nat) (hp : 0<p) :
    ∃ r d, p=4^r*d ∧ (d%2=1 ∨ d%4=2) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : p%4=0
    · obtain ⟨r,d,he,hd⟩ := ih (p/4) (by omega) (by omega)
      exact ⟨r+1,d,by rw [Nat.pow_succ, show 4^r*4*d=4*(4^r*d) by ac_rfl,←he]; omega,hd⟩
    · exact ⟨0,p,by simp,by omega⟩

theorem flip (d : Nat) (hd : d%2=1) :
    S (2*d) ↔ implication ((1+3*d)/2) (3*((1+3*d)/2)+2) := by
  unfold S
  rw [move _ _ 2]
  have x : orbit (2+3*(2*d)) 2 = (1+3*d)/2 := by
    change shortcut (shortcut (2+3*(2*d))) = _
    rw [show shortcut (2+3*(2*d))=1+3*d by unfold shortcut; split <;> omega]
    unfold shortcut; split <;> omega
  have y : orbit (1+2*d) 2 = 3*((1+3*d)/2)+2 := by
    change shortcut (shortcut (1+2*d)) = _
    rw [show shortcut (1+2*d)=2+3*d by unfold shortcut; split <;> omega]
    unfold shortcut; split <;> omega
  rw [x,y]

theorem oddExit (d : Nat) (hd : d%2=1) :
    S d ↔ implication (9*((1+d)/2)-1) ((1+d)/2) := by
  unfold S
  rw [move _ _ 1]
  have x : orbit (2+3*d) 1 = 9*((1+d)/2)-1 := by
    simp only [orbit]
    unfold shortcut; split <;> omega
  have y : orbit (1+d) 1 = (1+d)/2 := by
    simp only [orbit]
    unfold shortcut; split <;> omega
  rw [x,y]

/-- At the exit that does not meet, the orientation is forward.
    The price/admission of j remains an independent check. -/
theorem forwardExit (j : Nat) :
    implication ((12*j+9)-1) (3*(12*j+9)-1) ↔ Transfer j := by
  rw [move _ _ 2]
  have x : orbit ((12*j+9)-1) 2 = X j := by
    change shortcut (shortcut ((12*j+9)-1)) = _
    rw [show shortcut ((12*j+9)-1)=6*j+4 by unfold shortcut; split <;> omega]
    unfold shortcut X; split <;> omega
  have y : orbit (3*(12*j+9)-1) 2 = Y j := by
    change shortcut (shortcut (3*(12*j+9)-1)) = _
    rw [show shortcut (3*(12*j+9)-1)=18*j+13 by unfold shortcut; split <;> omega]
    unfold shortcut Y; split <;> omega
  rw [x,y]; rfl

theorem oddRunTransfer (w k u : Nat) (hu : 0<u) (hw : w+1=2^k*u) :
    implication w (3*w+2) ↔ implication (3^k*u-1) (3*(3^k*u)-1) := by
  rw [move _ _ k]
  have ex : orbit w k=3^k*u-1 := by
    rw [show w=2^k*u-1 by omega, Nexo51R15Adaptive.oddRun k u hu]
  have ey : orbit (3*w+2) k=3*(3^k*u)-1 := by
    have hh : 2^k*(3*u)=3*(2^k*u) := by ac_rfl
    rw [show 3*w+2=2^k*(3*u)-1 by omega, Nexo51R15Adaptive.oddRun k (3*u) (by omega),
        show 3^k*(3*u)=3*(3^k*u) by ac_rfl]
  rw [ex,ey]

def Ready (a j : Nat) := Leaf a j ∨ Base0Direct27.Direct j ∨
    CollatzResidualBase0Rank0A11Favorable.Removed j ∨ Fusion701Pruned.NeighborGuard j

theorem readyPays {a j : Nat} (h : Ready a j) (ih : IH a) : Transfer j := by
  rcases h with h|h|h|h
  · exact ih j h
  · exact Base0Direct27.transfer _ h
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved h
  · exact P53Flex.neighborTransfer h

def ExitOK (a m : Nat) := m%4=3 ∨ ∃ j, m=12*j+9 ∧ Ready a j

theorem exitPays {a m : Nat} (ih : IH a) (hm : ExitOK a m) :
    implication (m-1) (3*m-1) := by
  rcases hm with hm|⟨j,rfl,hj⟩
  · rw [move _ _ 2,Nexo51R15Adaptive.twoMeet m hm]
    exact fun h => h
  · exact (forwardExit j).mpr (readyPays hj ih)

/-- Thus every odd valuation has a direct exit or an explicitly identified
    remaining transfer. This does not certify the latter's admissibility. -/
theorem exitShape (d k u : Nat) (hd : d%2=1) (ho : u%2=1)
    (hh : (1+3*d)/2+1=2^k*u) :
    (3^k*u)%4=3 ∨ ∃ j, 3^k*u=12*j+9 := by
  have mod2 (n : Nat) : (3^n : Nat)%2=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have hm : (3^k*u)%2=1 := by rw [Nat.mul_mod,mod2,ho]
  have ht : (3^k*u)%3=0 := by
    cases k with
    | zero => simp at hh ⊢; omega
    | succ k =>
      rw [Nat.pow_succ,show 3^k*3*u=3*(3^k*u) by ac_rfl]
      omega
  by_cases h : (3^k*u)%4=3
  · exact Or.inl h
  · exact Or.inr ⟨(3^k*u)/12,by omega⟩

def EvenOK (y : Nat) := y%64=25 ∨ y%512=79 ∨ y%1024=158

theorem evenPays (y : Nat) (hy : EvenOK y) : implication (9*y-1) y := by
  rcases hy with h|h|h
  · let t := y/64
    have eq : y=25+64*t := by unfold t; omega
    have p : Path 224 6 11 1 32 "EEEEEO" := by unfold Path; decide +kernel
    have q : Path 25 6 11 3 29 "OEOOEE" := by unfold Path; decide +kernel
    have l : Path (9*y-1) 6 (11+27*t) 1 32 "EEEEEO" := by
      rw [show 9*y-1=224+576*t by omega]
      exact liftAffine (z:=9) p (by decide) (by decide) t
    have r : Path y 6 (11+27*t) 3 29 "OEOOEE" := by
      rw [eq]
      exact liftAffine (z:=1) q (by decide) (by decide) t
    exact (P53Three.meeting l r).mp
  · let t := y/512
    have eq : y=79+512*t := by unfold t; omega
    have p : Path 710 9 38 3 286 "EOOEEEEEO" := by unfold Path; decide +kernel
    have q : Path 79 9 38 5 259 "OOOOEEOEE" := by unfold Path; decide +kernel
    have l : Path (9*y-1) 9 (38+243*t) 3 286 "EOOEEEEEO" := by
      rw [show 9*y-1=710+4608*t by omega]
      exact liftAffine (z:=9) p (by decide) (by decide) t
    have r : Path y 9 (38+243*t) 5 259 "OOOOEEOEE" := by
      rw [eq]
      exact liftAffine (z:=1) q (by decide) (by decide) t
    exact (P53Three.meeting l r).mp
  · let t := y/1024
    have eq : y=158+1024*t := by unfold t; omega
    have p : Path 1421 10 38 3 545 "OEEOEEEEEO" := by unfold Path; decide +kernel
    have q : Path 158 10 38 5 518 "EOOOOEEOEE" := by unfold Path; decide +kernel
    have l : Path (9*y-1) 10 (38+243*t) 3 545 "OEEOEEEEEO" := by
      rw [show 9*y-1=1421+9216*t by omega]
      exact liftAffine (z:=9) p (by decide) (by decide) t
    have r : Path y 10 (38+243*t) 5 518 "EOOOOEEOEE" := by
      rw [eq]
      exact liftAffine (z:=1) q (by decide) (by decide) t
    exact (P53Three.meeting l r).mp

/-- The parameter belongs to the original input, so it cannot be chosen
    to force any favourable digit after the split. -/
def Gate (t : Nat) : Prop :=
  ∃ r p, 55+2187*t=4^r*p ∧
   ((3^r*p%2=1 ∧ EvenOK ((1+3^r*p)/2)) ∨
    ∃ d k u, 3^r*p=2*d ∧ d%2=1 ∧ 0<u ∧ u%2=1 ∧
      (1+3*d)/2+1=2^k*u ∧ ExitOK (origin t) (3^k*u))

theorem pays (t : Nat) (hg : Gate t) (ih : IH (origin t)) : Transfer (origin t) := by
  obtain ⟨r,p,eq,h⟩ := hg
  rw [normalized,eq,peel]
  rcases h with ⟨ho,hy⟩|⟨d,k,u,hp,hd,hu,_,he,hm⟩
  · exact (oddExit _ ho).mpr (evenPays _ hy)
  · rw [hp,flip _ hd,oddRunTransfer _ k u hu he]
    exact exitPays ih hm

theorem firstFamily (q : Nat) : Gate (1+16*q) := by
  refine ⟨0,55+2187*(1+16*q),by simp,Or.inr ?_⟩
  refine ⟨1121+17496*q,0,1683+26244*q,?_,?_,?_,?_,?_,Or.inl ?_⟩ <;> (try simp only [Nat.pow_zero,Nat.one_mul]) <;> omega

end Adaptive51
