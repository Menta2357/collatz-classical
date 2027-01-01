import Mer273Bridge
import Mer271
import MER262Rank

namespace Mer273
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open NexoMersenneLiveNowV3 (oldLive noGuard1107 noCut85 noAdaptive noNine)

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

theorem mer262Bridge (r : Nat) (d : 2^398 ∣ 9*MER262.i r+7) :
    orbit (X (MER262.i r)) 398=(9*MER262.i r+7)/2^398 ∧
    orbit (X (MER262.j r)) 848=3*((9*MER262.i r+7)/2^398)+1 := by
  rw [←(K2Mer262.align r).1] at d ⊢
  rw [←(K2Mer262.align r).2]
  exact unified r d

theorem jRetained (r : Nat) : LiveNow (J r) ∧ ¬K2Mer262.Updated (J r) := by
  have pair := MER262.jFresh r
  rw [←(K2Mer262.align r).2] at pair
  refine ⟨pair.1,?_⟩
  rintro (old|⟨t,eq⟩)
  · exact pair.2 old
  · exact Mer271.cross81 r (Power263.r t) eq

theorem asHeight {h : Nat} (highH : 180<h) (r : Nat)
    (ex : Height267.Exact h (9*I r+7)) :
    r=Height267.R h (r/2^(h-179)) := by
  have e := (Height267.selector (Nat.le_of_lt highH) r).mp ex
  have E := Nat.mod_add_div r (2^(Height267.b h))
  rw [e] at E
  exact E.symm

private theorem iRetained {h : Nat} (highH : 180<h) (r : Nat)
    (ex : Height267.Exact h (9*I r+7)) :
    LiveNow (I r) ∧ ¬K2Mer262.Updated (I r) := by
  let t := r/2^(h-179)
  have he : I r=Height267.A h t := congrArg I (asHeight highH r ex)
  rw [he]
  exact (Mer271.outside highH t).1

def Ready (r : Nat) : Prop :=
  (LiveNow (I r) ∧ ¬K2Mer262.Updated (I r)) ∧
  (LiveNow (J r) ∧ ¬K2Mer262.Updated (J r)) ∧
  newRank (J r) < newRank (I r) ∧ (Transfer (J r) → Transfer (I r))

private theorem readyOf {h : Nat} (large : 180<h) (r : Nat)
    (ex : Height267.Exact h (9*I r+7)) (route : Transfer (J r) → Transfer (I r)) :
    Ready r := by
  have lt := MER262.newRank_lt r
  rw [←(K2Mer262.align r).1,←(K2Mer262.align r).2] at lt
  exact ⟨iRetained large r ex,jRetained r,lt,route⟩

theorem ready398 (t : Nat) : Ready (low t) :=
  readyOf (h:=398) (by decide) _ (lowHeight t) (route398 t)

theorem ready400 (t : Nat) (phase : t%64=31) : Ready (high t) :=
  readyOf (h:=400) (by decide) _ (exact400 t phase) (route400 t phase)

theorem ready (u : Nat) (guard : u%2=0 ∨ u%128=63) : Ready (line u) := by
  rcases guard with h|h
  · have e : line u=low (u/2) := by rw [lowLine,show 2*(u/2)=u by omega]
    rw [e]
    exact ready398 _
  · have e : line u=high (u/2) := by rw [highLine,show 1+2*(u/2)=u by omega]
    rw [e]
    exact ready400 _ (by omega)

private theorem firstCount (i h b : Nat) (E : 9*i+7=2^(h+1)*b) :
    oddCount (X i) (h+1)=1 := by
  rw [Nat.pow_succ',Nat.mul_assoc] at E
  have p : X i%2=1 := by unfold X; omega
  have s := K2Fresh108.firstStep i _ E
  have a1 : oddCount (X i) 1=1 := by simp only [oddCount,orbit,p,if_pos,Nat.zero_add]
  rw [Nat.add_comm h 1,oddCount_add,a1,s,(MCMinimum.pad b h).2]

theorem counts (u : Nat) :
    oddCount (X (I (line u))) 398=1 ∧ oddCount (X (J (line u))) 848=288 := by
  refine ⟨firstCount _ 397 _ (book u),?_⟩
  have cy : oddCount (X (J (line u))) 286=1 :=
    firstCount _ 285 _ (Pivot259.index (Power263.ap (line u))).1
  have init : Pivot259.w (Power263.ap (line u))=Pivot259.w Power263.N+2^344*(3^6*line u) := by
    unfold Pivot259.w Power263.ap
    omega
  have countW : oddCount (Pivot259.w (Power263.ap (line u))) 344=178 := by
    rw [init,(R370Cut149.liftOrbit _ _ _).1,Power263.trace344.2]
  have F : Power263.x+3^184*line u=Power263.x+3^184*c+2^218*(3^184*u) := by
    unfold line
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^184) (2^218)]
  rw [show 848=286+(344+218) by decide,oddCount_add,cy]
  unfold J
  rw [Pivot259.xHit,oddCount_add,countW,Power263.prefix344,F,
    (R370Cut149.liftOrbit _ _ _).1,trace.2]

private theorem countOne (n : Nat) : oddCount n 1 = if n%2=1 then 1 else 0 := by
  rw [oddCount,oddCount,orbit,Nat.zero_add]

theorem counts398 (t : Nat) :
    oddCount (X (I (low t))) 399=2 ∧ oddCount (X (J (low t))) 849=288 := by
  have p := lowOdd t
  rw [lowLine,show 399=398+1 by decide,show 849=848+1 by decide,
      oddCount_add _ 398 1,oddCount_add _ 848 1,(counts _).1,(counts _).2,(bridge _).1,(bridge _).2,
      countOne,countOne,if_pos p,if_neg (by omega : ¬(3*lam (2*t)+1)%2=1)]
  exact ⟨rfl,rfl⟩

theorem countsHigh (t : Nat) :
    oddCount (X (I (high t))) 399=1 ∧ oddCount (X (J (high t))) 849=289 := by
  rw [highLine,show 399=398+1 by decide,show 849=848+1 by decide,
      oddCount_add _ 398 1,oddCount_add _ 848 1,(counts _).1,(counts _).2,(bridge _).1,(bridge _).2,highLam,
      countOne,countOne,if_neg (by omega : ¬(2*q t)%2=1),if_pos (by omega : (3*(2*q t)+1)%2=1)]
  exact ⟨rfl,rfl⟩

-- Adaptación de la admisión de K2Fresh108 al residuo ternario de a.
private theorem live21 (v : Nat) (ph : v%2048=1137) (tr : v%27=21) : LiveNow v := by
  have safe : P53Three.Safe v := by
    unfold P53Three.Safe
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  have avoid : ¬R107Adaptive.Added135 v := by
    rintro ⟨t,h⟩
    rw [h] at tr
    unfold R107Adaptive.index61 at tr
    rw [Nat.add_mod,Nat.mul_mod] at tr
    norm_num at tr
  have ol := oldLive (Or.inl ph) safe
  refine ⟨⟨⟨ol,avoid,by omega,by omega,?_⟩,?_,noAdaptive ph⟩,noNine ph⟩
  · unfold Phase829.Removed MultiPhase523.Block
    omega
  · rintro (h|h|h)
    · omega
    · exact noGuard1107 ph h
    · exact noCut85 ph h

theorem aAdmitted (t : Nat) (phase : t%2048=1494) :
    LiveNow (a t) ∧ AutoRank.wt weights522 (a t)=1 := by
  have ph := (aPhase t).2.mpr phase
  have tr := (aPhase t).1
  exact ⟨live21 _ ph (by omega),Mer265.weight1137 ph⟩

private theorem updated43 (v : Nat) (live : LiveNow v)
    (hit : orbit (X v) 43=orbit (Y v) 43) : K2Mer262.Updated v := by
  have D : R370Async360.Updated v := by
    by_cases h : R370Async360.Prior v
    · exact .inl h
    · exact .inr ⟨live,h,43,43,by decide,by decide,hit⟩
  have a1 : K2Live438.Updated v := .inl (.inl D)
  have a2 : K2Delta140.Updated v := .inl (.inl (.inl (.inl a1)))
  have a3 : GGComp2957.Updated v := .inl (.inl (.inl (.inl a2)))
  exact .inl a3

def witness : Nat := 1004522350038

/-- El testigo de MER272-R impide deducir retención universal de la fase de a. -/
theorem aVeto : ∃ t, t%2048=1494 ∧ LiveNow (a t) ∧ K2Mer262.Updated (a t) := by
  have ph : witness%2048=1494 := by decide +kernel
  have live := (aAdmitted witness ph).1
  refine ⟨witness,ph,live,updated43 _ live ?_⟩
  decide +kernel

end Mer273

