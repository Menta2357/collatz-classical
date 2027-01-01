import Job96PaletteGuardedIx2Delta1021
namespace NexoUniformIx2Bridge
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open NexoPaletteHistoricalBridge63 (Good payLeaf)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
structure Row where
  r : Nat
  b : Nat
  deriving DecidableEq, Repr
def bank : List Row := [⟨0,3⟩,⟨4,7⟩,⟨36,6⟩,⟨20,5⟩,⟨12,4⟩,⟨2,5⟩,⟨18,6⟩,⟨114,7⟩,⟨10,5⟩,⟨90,7⟩,⟨58,6⟩,⟨6,3⟩,⟨65,7⟩,⟨33,6⟩,⟨17,6⟩,⟨49,7⟩,⟨73,7⟩,⟨105,7⟩,⟨25,5⟩,⟨5,4⟩,⟨13,7⟩,⟨45,6⟩,⟨61,6⟩,⟨3,2⟩]
def lift (p : Prog) (g : Row) : Prog := ⟨p.at g.r,p.d*2^g.b⟩
def O (g : Row) := lift ⟨10976344567366118397,11673330234144325632⟩ g
def J2 (g : Row) := lift ⟨3097566112026117,3294258113514384⟩ g
def J0 (g : Row) := lift ⟨293363905320114771,311992186885373952⟩ g
def J (g : Row) := lift ⟨16520352597472627,17569376605410048⟩ g
def OK (g : Row) : Prop :=
  Good (O g) (J2 g) ∧ Good (O g) (J g) ∧ Good (O g) (J0 g) ∧
  meet (xp (O g)) 53 (xp (J2 g)) 0 = true ∧
  meet (yp (J2 g)) 0 (xp (J g)) 4 = true ∧
  meet (yp (J g)) 8 (xp (J0 g)) 28 = true ∧
  meet (yp (J0 g)) 7 (yp (O g)) 36 = true
instance (g : Row) : Decidable (OK g) := by unfold OK; infer_instance
theorem bankOK : bank.all (fun g => decide (OK g)) = true := by decide +kernel
theorem paidOfOK (g : Row) (h : OK g) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) := by
  rcases h with ⟨g1,gj,g0,hx,hm,hn,hy⟩
  have Hx := shift_meet (xp (O g)) 53 (xp (J2 g)) 0 hx v
  have Hm := shift_meet (yp (J2 g)) 0 (xp (J g)) 4 hm v
  have Hn := shift_meet (yp (J g)) 8 (xp (J0 g)) 28 hn v
  have Hy := shift_meet (yp (J0 g)) 7 (yp (O g)) 36 hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at Hm Hn
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (payLeaf (O g) (J0 g) g0 v get (Hn (payLeaf (O g) (J g) gj v get (Hm (payLeaf (O g) (J2 g) g1 v get (Hx H))))))
theorem paid (g : Row) (h : g∈bank) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) :=
  paidOfOK g (of_decide_eq_true (List.all_eq_true.mp bankOK g h)) v get
#print axioms bankOK
#print axioms paidOfOK
#print axioms paid
end NexoUniformIx2Bridge
