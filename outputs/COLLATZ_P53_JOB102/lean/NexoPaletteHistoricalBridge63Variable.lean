import NexoPaletteHistoricalBridge63
namespace NexoPaletteHistoricalBridge63Variable
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open NexoPaletteHistoricalBridge63 (Good leaf payLeaf payHistory)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
structure Row where
  r : Nat
  b : Nat
  k : Nat
  deriving DecidableEq, Repr
def O (g : Row) : Prog := ⟨10976344567366118397+11673330234144325632*g.r,11673330234144325632*2^g.b⟩
def J1 (g : Row) : Prog := ⟨19579677152560149+20822964865671168*g.r,20822964865671168*2^g.b⟩
def J0 (g : Row) : Prog := ⟨293363905320114771+311992186885373952*g.r,311992186885373952*2^g.b⟩
def M (g : Row) : Prog := ⟨14127255699725+22876792454961*(g.r/8),22876792454961*2^(g.b-3)⟩
def OK (g : Row) : Prop :=
  Good (O g) (J1 g) ∧ Good (O g) (leaf 1813 4608 (M g)) ∧
  Good (O g) (leaf 87051 221184 (M g)) ∧ Good (O g) (leaf 146899 373248 (M g)) ∧
  Good (O g) (leaf 38685 98304 (M g)) ∧
  meet (xp (O g)) 53 (xp (J1 g)) 9 = true ∧
  meet (yp (J1 g)) 16 (xp (leaf 63 162 (M g))) 1 = true ∧
  meet (yp (leaf 63 162 (M g))) g.k (yp (J0 g)) (g.k+30) = true ∧
  meet (yp (J0 g)) 7 (yp (O g)) 36 = true
instance (g : Row) : Decidable (OK g) := by unfold OK; infer_instance
def bank : List Row := [⟨12,6,4⟩, ⟨124,7,5⟩, ⟨28,8,6⟩, ⟨4,9,7⟩, ⟨220,9,7⟩, ⟨388,10,8⟩, ⟨348,10,8⟩, ⟨1668,11,9⟩, ⟨68,11,9⟩, ⟨92,11,9⟩]
theorem bankOK : bank.all (fun g => decide (OK g)) = true := by decide +kernel
theorem paidOfOK (g : Row) (h : OK g) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) := by
  rcases h with ⟨g1,gb,gf,gs,gu,hx,hm,hy,he⟩
  have Hx := shift_meet (xp (O g)) 53 (xp (J1 g)) 9 hx v
  have Hm := shift_meet (yp (J1 g)) 16 (xp (leaf 63 162 (M g))) 1 hm v
  have Hy := shift_meet (yp (leaf 63 162 (M g))) g.k (yp (J0 g)) (g.k+30) hy v
  have He := shift_meet (yp (J0 g)) 7 (yp (O g)) 36 he v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at Hm
  rw [yp_at,yp_at] at Hy He
  exact fun H => He (Hy (payHistory (O g) (M g) gb gf gs gu v get (Hm (payLeaf (O g) (J1 g) g1 v get (Hx H)))))
theorem paid (g : Row) (h : g∈bank) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) :=
  paidOfOK g (of_decide_eq_true (List.all_eq_true.mp bankOK g h)) v get
#print axioms bankOK
#print axioms paidOfOK
#print axioms paid
end NexoPaletteHistoricalBridge63Variable
