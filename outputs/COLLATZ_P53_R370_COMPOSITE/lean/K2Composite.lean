import K2Delayed
namespace K2Composite
open CentralBridge (LiveNow Rest)
open K2Delayed CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open P53Balance (newRank weights522 NewDown)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
inductive Leaf where | w | j1 | j2 | j3
def base : Leaf → Nat
 | .w => 15924052370091147249
 | .j1 => 8292376621959839169
 | .j2 => 583057731231551191
 | .j3 => 276724665408724491
def step : Leaf → Nat
 | .w => 2059880640477928185217019125021854290889670656
 | .j1 => 1072673316448598243935753136324271141084463104
 | .j2 => 75422342562792064026732642397800314607501312
 | .j3 => 35796150864762639762687562700518508690669568
def L (r : Leaf) (v : Nat) := base r + step r*v
def a (v : Nat) := K .nine v
def P (v : Nat) := 9*a v+8
theorem split (v : Nat) : a v=4*L .w v+2 ∧ L .w v=(a v-2)/4 := by
  simp only [a,K,b,d,L,base,step]
  omega

theorem first (v : Nat) : orbit (X (a v)) 2=X (L .w v) ∧ orbit (P v) 2=Y (L .w v) := by
  unfold P X Y
  rw [(split v).1]
  simp only [orbit,TerrasClock.shortcut]
  split_ifs <;> omega

inductive Route where | one | two | three
def leaf : Route → Leaf | .one => .j1 | .two => .j2 | .three => .j3
def p : Route → Nat | .one => 63 | .two => 67 | .three => 76
def x : Route → Nat | .one => 3 | .two => 0 | .three => 0
def y : Route → Nat | .one => 85 | .two => 94 | .three => 120
def z : Route → Nat | .one => 25 | .two => 27 | .three => 44
def pb := 9*b .nine+8
def pd := 9*d .nine
theorem second (r : Route) (v : Nat) :
    orbit (P v) (p r)=orbit (X (L (leaf r) v)) (x r) ∧
    orbit (Y (a v)) (y r)=orbit (Y (L (leaf r) v)) (z r) := by
  have cert : pd%2^(p r)=0 ∧ (3*step (leaf r))%2^(x r)=0 ∧
      (27*d .nine)%2^(y r)=0 ∧ (27*step (leaf r))%2^(z r)=0 ∧
      orbit pb (p r)=orbit (X (base (leaf r))) (x r) ∧
      slope pb pd (p r)=slope (X (base (leaf r))) (3*step (leaf r)) (x r) ∧
      orbit (Y (b .nine)) (y r)=orbit (Y (base (leaf r))) (z r) ∧
      slope (Y (b .nine)) (27*d .nine) (y r)=slope (Y (base (leaf r))) (27*step (leaf r)) (z r) := by
    cases r <;> decide +kernel
  obtain ⟨f,g,h,j,e1,e2,e3,e4⟩ := cert
  have ep : P v=pb+pd*v := by unfold P a K pb pd; ring
  have ax (u c : Nat) : X (u+c*v)=X u+3*c*v := by unfold X; ring
  have ay (u c : Nat) : Y (u+c*v)=Y u+27*c*v := by unfold Y; ring
  unfold L a K
  rw [ep,ax,ay,ay,affine _ _ _ _ f,affine _ _ _ _ g,affine _ _ _ _ h,affine _ _ _ _ j,e1,e2,e3,e4]
  exact ⟨rfl,rfl⟩

theorem compose (r : Route) (v : Nat) (hw : Transfer (L .w v))
    (hj : Transfer (L (leaf r) v)) : Transfer (I v) := by
  apply uniform .nine v
  change Transfer (a v)
  intro hx
  have c := (converges_shift (X (a v)) 2).mpr hx
  rw [(first v).1] at c
  have cp := hw c
  rw [← (first v).2] at cp
  have cx := (converges_shift (P v) (p r)).mpr ((converges_shift (P v) 2).mp cp)
  rw [(second r v).1] at cx
  have cy := (converges_shift (Y (L (leaf r) v)) (z r)).mpr
    (hj ((converges_shift _ (x r)).mp cx))
  rw [← (second r v).2] at cy
  exact (converges_shift _ (y r)).mp cy

theorem weights (r : Leaf) : AutoRank.low weights522 (base r) (step r)=1 ∧
    AutoRank.high weights522 (base r) (step r)=1 := by cases r <;> decide +kernel

theorem price (r : Leaf) (v : Nat) : NewDown (I v) (L r v) := by
  have hi : AutoRank.high weights522 A D=1 := by decide +kernel
  unfold NewDown I L
  rw [rankOne _ _ v hi,rankOne _ _ v (weights r).2]
  cases r <;> simp only [A,D,base,step] <;> omega

def avoids (u c : Nat) : Nat → Bool
  | 0 => decide (u≠c)
  | n+1 => decide (u≠c) && avoids u (TerrasClock.shortcut c) n

theorem avoids_sound (u c n : Nat) (ok : avoids u c n=true) (k : Nat) (hk : k≤n) :
    u≠orbit c k := by
  induction n generalizing c k with
  | zero =>
    have : k=0 := by omega
    subst k
    exact of_decide_eq_true ok
  | succ n ih =>
    rw [avoids,Bool.and_eq_true] at ok
    cases k with
    | zero => exact of_decide_eq_true ok.1
    | succ k =>
      rw [Nat.add_comm k 1,TerrasClock.orbit_add]
      exact ih _ ok.2 k (by omega)

theorem ordered (u c n : Nat) (ok : avoids (orbit u n) (orbit c n) n=true)
    (l m : Nat) (le : l≤m) (hm : m≤n) : orbit u l ≠ orbit c m := by
  intro eq
  apply avoids_sound _ _ _ ok (m-l) (by omega)
  rw [← TerrasClock.orbit_add,show n+(m-l)=m+(n-l) by omega,TerrasClock.orbit_add c,
    ← eq,← TerrasClock.orbit_add,Nat.add_sub_of_le (le.trans hm)]

theorem noMeet : ¬R370Async360.Meet 360 (I 41) := by
  have f : avoids (orbit (X (I 41)) 360) (orbit (Y (I 41)) 360) 360=true := by decide +kernel
  have g : avoids (orbit (Y (I 41)) 360) (orbit (X (I 41)) 360) 360=true := by decide +kernel
  rintro ⟨l,m,hl,hm,eq⟩
  rcases Nat.le_total l m with e|e
  · exact ordered _ _ _ f l m e hm eq
  · exact ordered _ _ _ g m l e hl eq.symm

abbrev Old := R370Async360.Updated
theorem fresh : LiveNow (I 41) ∧ ¬Old (I 41) := by
  apply (R370Async360.residual_iff _).mpr
  refine ⟨(R370GlobalSync160.residual_iff _).mpr ⟨?_,fun eq=>noMeet ⟨160,160,by decide,by decide,eq⟩⟩,noMeet⟩
  have ne : orbit (X (I 41)) 149 ≠ orbit (Y (I 41)) 149 :=
    fun eq=>noMeet ⟨149,149,by decide,by decide,eq⟩
  rw [origin] at ne ⊢
  refine ⟨K2LocalHistory.live _,?_⟩
  rintro (old|⟨v,hv,g⟩)
  · exact absurd ((R370Cut149.oldIff 41).mp old) (by decide)
  · have eq : 41=v := R370Cut149.injective hv
    subst v
    exact ne g.1.1

def Paid (v : Nat) (r : Route) :=
  R370Async360.Meet 360 (L .w v) ∧ R370Async360.Meet 360 (L (leaf r) v)
def Added (i : Nat) := LiveNow i ∧ ¬Old i ∧ ∃ v r, i=I v ∧ Paid v r
def Next (i : Nat) := Old i ∨ Added i
def Residual := Rest Next
theorem pay (i : Nat) (h : Added i) : Transfer i := by
  obtain ⟨_,_,v,r,rfl,f,g⟩ := h
  exact compose r v (R370Async360.direct _ _ f) (R370Async360.direct _ _ g)
theorem preserve (i : Nat) (h : Old i) : Next i := .inl h
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Old i ∧ Next i) ↔ Added i := by
  constructor
  · rintro ⟨_,o,old|hit⟩
    · exact (o old).elim
    · exact hit
  · exact fun h => ⟨h.1,h.2.1,.inr h⟩
theorem restoreOld (h : Residual) : R370Async360.Remaining := by
  intro i l o
  by_cases a' : Added i
  · exact pay i a'
  · exact h i l (fun e=>e.elim o a')
theorem equivalent : R370Async360.Remaining ↔ Residual :=
  ⟨fun h i l o => h i l (fun a'=>o (.inl a')),restoreOld⟩
theorem convergence : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  R370Async360.convergence_iff_remaining.trans equivalent

theorem terminals : Paid 41 .three := by
  refine ⟨⟨199,199,by decide,by decide,?_⟩,⟨278,278,by decide,by decide,?_⟩⟩ <;> decide +kernel
theorem witness : Added 711786245348356682536224946182911606384240885637 :=
  ⟨fresh.1,fresh.2,41,.three,rfl,terminals⟩
end K2Composite
