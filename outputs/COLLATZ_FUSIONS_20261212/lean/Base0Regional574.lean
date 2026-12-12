import NexoRegion

namespace Base0Regional574
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock

def w (t : Nat) := 63484 + 73728*t
def a (t : Nat) := 627 + 729*t
def B (t : Nat) := 1883 + 2187*t

-- Intercept and slope after i steps on t = r + 1024*j.
def coeff (r i : Nat) : Affine :=
  ⟨orbit (B r) i, 3^(oddCount (B r) i) * (2^(10-i)*2187)⟩

theorem affine_sound (r j i : Nat) (hi : i≤10) :
    orbit (B (r+1024*j)) i = (coeff r i).eval j := by
  have pow : 2^i*2^(10-i)=1024 := by rw [← Nat.pow_add]; rw [show i+(10-i)=10 by omega]
  have input : B (r+1024*j)=B r + 2^i*((2^(10-i)*2187)*j) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc,pow]
    unfold B; omega
  rw [input,(CoberturaInverted.cylinder _ _ _).1]
  simp [coeff,Affine.eval,Nat.mul_assoc]

def paid (r i : Nat) : Bool :=
  let f := coeff r i
  decide (0<f.base ∧ 171*(f.base+1)<w r ∧ 171*f.slope≤73728*1024)

def covered (r : Nat) : Bool := (List.range 11).any (paid r)

theorem price (r j : Nat) (hc : covered r=true) :
    ∃ i, i≤10 ∧ 0<orbit (B (r+1024*j)) i ∧
        171*(orbit (B (r+1024*j)) i+1)<w (r+1024*j) := by
  obtain ⟨i,hi,hp⟩ := List.any_eq_true.mp hc
  have bound : i≤10 := by have := List.mem_range.mp hi; omega
  let f := coeff r i
  have h : 0<f.base ∧ 171*(f.base+1)<w r ∧ 171*f.slope≤73728*1024 := of_decide_eq_true hp
  refine ⟨i,bound,?_⟩
  rw [affine_sound r j i bound]
  change 0<f.base+f.slope*j ∧ 171*(f.base+f.slope*j+1)<w (r+1024*j)
  have slope := Nat.mul_le_mul_right j h.2.2
  rw [Nat.mul_assoc] at slope
  unfold w at *
  omega

theorem book13 (t : Nat) : orbit (Y (w t)) 13 = Y (a t) ∧
    oddCount (Y (w t)) 13=4 ∧ additive (Y (w t)) 13=5080 := by
  have e : Y (w t)=1714088+2^13*(243*t) := by unfold Y CoberturaInverted.Y w; omega
  rw [e]
  obtain ⟨x,o,c⟩ := CoberturaInverted.cylinder 1714088 13 (243*t)
  rw [x,o,c]
  change 16949+81*(243*t)=27*(627+729*t)+20 ∧ 4=4 ∧ 5080=5080
  omega

theorem book4 (j : Nat) : orbit (B (7+16*j)) 4=3224+6561*j ∧
    oddCount (B (7+16*j)) 4=1 ∧ additive (B (7+16*j)) 4=8 := by
  have e : B (7+16*j)=17192+2^4*(2187*j) := by unfold B; omega
  rw [e]
  obtain ⟨x,o,c⟩ := CoberturaInverted.cylinder 17192 4 (2187*j)
  rw [x,o,c]
  change 3224+3*(2187*j)=3224+6561*j ∧ 1=1 ∧ 8=8
  omega

theorem regional (t : Nat) (hc : covered (t%1024)=true) (ih : IH (w t)) : C (Y (w t)) := by
  obtain ⟨i,_,pos,bound⟩ := price (t%1024) (t/1024) hc
  rw [Nat.mod_add_div] at pos bound
  have atK := NexoRegion.converges_of_le ih _ pos (Nat.le_of_lt bound)
  have atB := (CoberturaInverted.converges_shift (B t) i).mp atK
  have hx : X (a t)=B t := by unfold X CoberturaInverted.X a B; omega
  rw [← hx] at atB
  have atY := ih (a t) (by unfold a w; omega) atB
  apply (CoberturaInverted.converges_shift _ 13).mp
  rwa [(book13 t).1]

-- The 32 consecutive blocks partition [0,1024).
def blockCount (b : Nat) := ((List.range 32).filter (fun j => covered (32*b+j))).length
def total := ((List.range 32).map blockCount).sum

set_option maxRecDepth 8192 in
theorem cardinality : total=574 := by decide +kernel

end Base0Regional574
