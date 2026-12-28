import Job96PaletteGuardedIx2Delta1021
namespace NexoPaletteTripleCommonBank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open NexoPaletteHistoricalBridge63 (Good payLeaf)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
structure Row where
  r : Nat
  b : Nat
  src : Nat
  k1 : Nat
  l1 : Nat
  k2 : Nat
  l2 : Nat
  deriving DecidableEq, Repr
def bank : List Row := [⟨9,4,0,17,12,8,28⟩,
⟨29,5,0,18,13,8,28⟩,
⟨21,6,0,19,14,8,28⟩,
⟨45,6,1,19,14,10,30⟩,
⟨101,7,0,20,15,8,28⟩,
⟨67,7,0,20,15,8,28⟩,
⟨69,8,0,21,16,8,28⟩,
⟨99,8,0,21,16,8,28⟩]
def lift (p : Prog) (g : Row) : Prog := ⟨p.at g.r,p.d*2^g.b⟩
def O (g : Row) := lift ⟨10976344567366118397,11673330234144325632⟩ g
def J1 (g : Row) := lift ⟨19579677152560149,20822964865671168⟩ g
def J0 (g : Row) := lift ⟨293363905320114771,311992186885373952⟩ g
def J (g : Row) : Prog := lift (if g.src=0 then ⟨16520352597472627,17569376605410048⟩ else ⟨49561057792417885,52708129816230144⟩) g
def OK (g : Row) : Prop :=
  Good (O g) (J1 g) ∧ Good (O g) (J g) ∧ Good (O g) (J0 g) ∧
  meet (xp (O g)) 53 (xp (J1 g)) 9 = true ∧
  meet (yp (J1 g)) g.k1 (xp (J g)) g.l1 = true ∧
  meet (yp (J g)) g.k2 (xp (J0 g)) g.l2 = true ∧
  meet (yp (J0 g)) 7 (yp (O g)) 36 = true
instance (g : Row) : Decidable (OK g) := by unfold OK; infer_instance
theorem bankOK : bank.all (fun g => decide (OK g)) = true := by decide +kernel
theorem paidOfOK (g : Row) (h : OK g) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) := by
  rcases h with ⟨g1,gj,g0,hx,hm,hn,hy⟩
  have Hx := shift_meet (xp (O g)) 53 (xp (J1 g)) 9 hx v
  have Hm := shift_meet (yp (J1 g)) g.k1 (xp (J g)) g.l1 hm v
  have Hn := shift_meet (yp (J g)) g.k2 (xp (J0 g)) g.l2 hn v
  have Hy := shift_meet (yp (J0 g)) 7 (yp (O g)) 36 hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at Hm Hn
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (payLeaf (O g) (J0 g) g0 v get (Hn (payLeaf (O g) (J g) gj v get (Hm (payLeaf (O g) (J1 g) g1 v get (Hx H))))))
theorem paid (g : Row) (h : g∈bank) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) :=
  paidOfOK g (of_decide_eq_true (List.all_eq_true.mp bankOK g h)) v get
#print axioms bankOK
#print axioms paidOfOK
#print axioms paid
end NexoPaletteTripleCommonBank
