import CollatzResidualBase0Rank0P53Phase51

namespace R23EvenRule
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def a (w : Nat) : Nat := 47110604851 + 231928233984*w
def M (w : Nat) : Nat := 708255823 + 3486784401*w

/-- The two original arms, with their physical clocks and additive books. -/
theorem prefixX (w : Nat) :
    Path (X (a w)) 33 (M w+1) 16 12990239653
      "OOEOOOOEOEEEEEEEOEEOEEOOOEOOOEOEE" := by
  have book : Path 141331814555 33 708255824 16 12990239653
      "OOEOOOOEOEEEEEEEOEEOEEOOOEOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (a w) = 141331814555+695784701952*w by unfold X a; omega,
      show M w+1 = 708255824+3486784401*w by unfold M; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) w

theorem prefixY (w : Nat) :
    Path (Y (a w)) 33 (3*M w-1) 15 4582282777
      "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEE" := by
  have book : Path 1271986330997 33 2124767468 15 4582282777
      "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (a w) = 1271986330997+6262062317568*w by unfold Y a; omega,
      show 3*M w-1 = 2124767468+10460353203*w by unfold M; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) w

/-- A later physical join can consume one admitted, lower-rank leaf. -/
theorem viaLeaf {w j lx ly lz lr sx sy ox oy oz orr b1 b2 b3 b4 : Nat}
    {wx wy wz wr : String}
    (ih : Dual51.IH (a w)) (leaf : Dual51.Leaf (a w) j)
    (left : Path (M w+1) lx sx ox b1 wx)
    (sourceX : Path (X j) ly sx oy b2 wy)
    (sourceY : Path (Y j) lz sy oz b3 wz)
    (right : Path (3*M w-1) lr sy orr b4 wr) : Transfer (a w) := by
  intro hx
  have hm := (Dual51.pathConv (prefixX w)).mp hx
  have hjx := (P53Three.meeting left sourceX).mp hm
  have hjy := ih j leaf hjx
  have hright := (P53Three.meeting sourceY right).mp hjy
  exact (Dual51.pathConv (prefixY w)).mpr hright

def directA (v : Nat) : Nat := a (60+64*v)

theorem directX (v : Nat) : Path (X (directA v)) 39
    (29519341859+31381059609*v) 18 288710848717
    "OOEOOOOEOEEEEEEEOEEOEEOOOEOOOEOEEEEOOEE" := by
  have book : Path 41888413931675 39 29519341859 18 288710848717
      "OOEOOOOEOEEEEEEEOEEOEEOOOEOOOEOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show X (directA v) = 41888413931675+44530220924928*v by unfold X directA a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) v

theorem directY (v : Nat) : Path (Y (directA v)) 39
    (29519341859+31381059609*v) 16 288624755275
    "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEEEEEEEO" := by
  have book : Path 376995725385077 39 29519341859 16 288624755275
      "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (directA v) = 376995725385077+400771988324352*v by unfold Y directA a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) v

/-- A genuine terminal meeting: no recursive leaf is used. -/
theorem directPay (v : Nat) : Transfer (directA v) := by
  intro hx
  have ht := (Dual51.pathConv (directX v)).mp hx
  exact (Dual51.pathConv (directY v)).mpr ht

def Added (i : Nat) : Prop := ∃ v, i=directA v
def Remaining0 : Prop := Dual51.Rest (fun i => Joint51.Extra i ∨ Added i)

theorem phase {i : Nat} (h : Added i) : i%2048=51 := by
  obtain ⟨v,rfl⟩ := h
  unfold directA a
  omega

theorem select (i : Nat) (h : Joint51.Extra i ∨ Added i)
    (ih : Dual51.IH i) : Transfer i := by
  rcases h with old | ⟨v,rfl⟩
  · exact Joint51.select i old ih
  · exact directPay v

theorem residual_iff :
    CollatzResidualBase0Rank0P53Phase51.Remaining0 ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase51.remaining_iff.symm.trans
    (Dual51.combine (fun i => Joint51.Extra i ∨ Added i)
      (by intro i h; rcases h with h | h; exact Joint51.is51 i h; exact phase h)
      select)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase51.convergence_iff_remaining.trans residual_iff

end R23EvenRule
