import Even594ParametricPort
namespace Even2AlternatePorts
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

theorem route822 (t : Nat) (hk : Transfer (115+144*t)) : Transfer (822+1024*t) := by
  have H := shift_meet (xp ⟨822,1024⟩) 10 (xp ⟨115,144⟩) 4 (by decide +kernel) t
  have G := shift_meet (yp ⟨115,144⟩) 3 (yp ⟨822,1024⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (hk (H hx))

theorem route586 (t : Nat) (hk : Transfer (13+24*t)) : Transfer (586+1024*t) := by
  have H := shift_meet (xp ⟨586,1024⟩) 10 (xp ⟨13,24⟩) 3 (by decide +kernel) t
  have G := shift_meet (yp ⟨13,24⟩) 1 (yp ⟨586,1024⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (hk (H hx))

theorem mod822 (c : Nat) (hc : c%1024=822)
    (hk : Transfer ((9*c-38)/64)) : Transfer c := by
  have eq : c=822+1024*(c/1024) := by omega
  rw [eq]
  apply route822
  rw [eq,show (9*(822+1024*(c/1024))-38)/64=115+144*(c/1024) by omega] at hk
  exact hk

theorem mod586 (c : Nat) (hc : c%1024=586)
    (hk : Transfer ((3*c-94)/128)) : Transfer c := by
  have eq : c=586+1024*(c/1024) := by omega
  rw [eq]
  apply route586
  rw [eq,show (3*(586+1024*(c/1024))-94)/128=13+24*(c/1024) by omega] at hk
  exact hk

theorem unit822 (t : Nat) :
    (115+144*t)%2=1 ∧ (115+144*t)%3=1 ∧
    4096*(2*(115+144*t)+1)<729*(2*(822+1024*t)+1) := by omega

theorem unit586 (t : Nat) :
    (13+24*t)%2=1 ∧ (13+24*t)%3=1 ∧
    4096*(2*(13+24*t)+1)<729*(2*(586+1024*t)+1) := by omega

end Even2AlternatePorts
