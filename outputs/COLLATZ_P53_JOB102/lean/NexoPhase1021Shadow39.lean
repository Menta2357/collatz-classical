import Job99WholeEvenRest28Delta1021
namespace NexoPhase1021Shadow39
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open NexoPaletteHistoricalBridge63 (Good payLeaf)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def O (r : Nat) : Prog := ⟨1125899906841597+1125899906842624*r,3377699720527872⟩
def J (r : Nat) : Prog := ⟨133590662774661+133590662774784*r,400771988324352⟩
def OK (r : Fin 3) : Prop := Good (O r.val) (J r.val) ∧ meet (xp (O r.val)) 17 (xp (J r.val)) 6 = true ∧ meet (yp (J r.val)) 39 (yp (O r.val)) 50 = true
instance (r : Fin 3) : Decidable (OK r) := by unfold OK; infer_instance
theorem okAll : ∀ r : Fin 3, OK r := by decide +kernel
theorem paid (r : Fin 3) (v : Nat) (get : Get ((O r.val).at v)) : Transfer ((O r.val).at v) := by
  obtain ⟨good,hx,hy⟩ := okAll r
  have Hx := shift_meet (xp (O r.val)) 17 (xp (J r.val)) 6 hx v
  have Hy := shift_meet (yp (J r.val)) 39 (yp (O r.val)) 50 hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (payLeaf (O r.val) (J r.val) good v get (Hx H))
def Whole (w : Nat) : Nat := 1125899906841597+1125899906842624*w
theorem whole (w : Nat) (get : Get (Whole w)) : Transfer (Whole w) := by
  let r : Fin 3 := ⟨w%3, Nat.mod_lt _ (by decide)⟩
  have he : (O r.val).at (w/3) = Whole w := by
    change 1125899906841597+1125899906842624*(w%3)+3377699720527872*(w/3)=1125899906841597+1125899906842624*w
    omega
  rw [← he] at get ⊢
  exact paid r (w/3) get
#print axioms okAll
#print axioms paid
#print axioms whole
end NexoPhase1021Shadow39
