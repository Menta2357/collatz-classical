import J22Rest28W173Even770Table

namespace Even594ParametricPort
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

def c (t : Nat) := 594+1024*t
def k (t : Nat) := 55+96*t

theorem route (t : Nat) (hk : Transfer (k t)) : Transfer (c t) := by
  have H := shift_meet (xp ⟨594,1024⟩) 10 (xp ⟨55,96⟩) 5 (by decide +kernel) t
  have G := shift_meet (yp ⟨55,96⟩) 3 (yp ⟨594,1024⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  unfold c k at *
  exact fun hx => G (hk (H hx))

theorem source_formula (t : Nat) : k t=(3*c t-22)/32 := by
  unfold c k
  omega

theorem source_properties (t : Nat) :
    (k t)%2=1 ∧ (k t)%3=1 ∧
    4096*(2*k t+1)<729*(2*c t+1) := by
  unfold c k
  omega

theorem mod_route (n : Nat) (hn : n%1024=594)
    (hk : Transfer ((3*n-22)/32)) : Transfer n := by
  let t:=n/1024
  have eq : n=c t := by unfold c t; omega
  rw [eq,←source_formula] at hk
  rw [eq]
  exact route t hk

end Even594ParametricPort
