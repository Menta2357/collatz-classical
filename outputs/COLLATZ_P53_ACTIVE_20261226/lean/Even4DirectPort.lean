import Even594NineUnion
namespace Even4DirectPort
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

def rows : List (Nat×Nat×Nat) := [(148,256,8),(64,1024,10),(36,64,6),(52,128,7),(124,256,8),(212,512,9),(192,512,9),(316,512,9),(956,1024,10),(596,1024,10),(924,1024,10)]
def ok (row : Nat×Nat×Nat) : Bool :=
  meet (xp ⟨row.1,row.2.1⟩) row.2.2 (yp ⟨row.1,row.2.1⟩) row.2.2
theorem rowsPass : rows.all ok=true := by decide +kernel
def Domain (c : Nat) : Prop :=
  ∃ r∈rows, ∃ t, c=r.1+r.2.1*t
theorem direct (c : Nat) (hc : Domain c) : Transfer c := by
  obtain ⟨r,hr,t,rfl⟩ := hc
  have H := shift_meet (xp ⟨r.1,r.2.1⟩) r.2.2 (yp ⟨r.1,r.2.1⟩) r.2.2 (List.all_eq_true.mp rowsPass _ hr) t
  rw [xp_at,yp_at] at H
  exact H

def guard (u : Nat) : Bool :=
  rows.any (fun r => decide (4*u%r.2.1=r.1))
theorem count : ((List.range 256).filter guard).length=42 := by decide +kernel
end Even4DirectPort
