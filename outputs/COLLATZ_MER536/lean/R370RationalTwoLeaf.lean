import R370RationalCenterSwap

namespace R370RationalTwoLeaf
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard
open TerrasClock (orbit)
open K2Delayed (affine slope)

theorem two_leaf_hard {i k j : Nat}
    (a : Joined (X i) (Y k)) (b : Joined (X k) (X j))
    (c : Joined (Y j) (Y i)) (h : Hard i) : Hard k ∨ Hard j := by
  classical
  by_cases hk : Hard k
  · exact Or.inl hk
  · right
    intro hj
    exact h (joinedTrans a (joinedTrans (joinedSymm (not_not.mp hk))
      (joinedTrans b (joinedTrans hj c))))

def origin (v : Nat) := 1791+5184*v
def left (v : Nat) := 707+2048*v
def right (v : Nat) := 1061+3072*v

theorem lower (v : Nat) : left v<origin v ∧ right v<origin v := by
  unfold left right origin
  omega

theorem physical (v : Nat) :
    orbit (Y (left v)) 5=X (origin v) ∧
    orbit (Y (right v)) 4=Y (origin v) ∧
    orbit (X (left v)) 1=X (right v) := by
  have ay : Y (left v)=Y 707+(27*2048)*v := by unfold Y left; ring
  have ax : X (left v)=X 707+(3*2048)*v := by unfold X left; ring
  have by' : Y (right v)=Y 1061+(27*3072)*v := by unfold Y right; ring
  have bx : X (right v)=X 1061+(3*3072)*v := by unfold X right; ring
  have cx : X (origin v)=X 1791+(3*5184)*v := by unfold X origin; ring
  have cy : Y (origin v)=Y 1791+(27*5184)*v := by unfold Y origin; ring
  rw [ay,ax,by',bx,cx,cy,affine _ _ _ _ (by decide),affine _ _ _ _ (by decide),
      affine _ _ _ _ (by decide)]
  have he : orbit (Y 707) 5=X 1791 ∧ orbit (Y 1061) 4=Y 1791 ∧
      orbit (X 707) 1=X 1061 := by decide +kernel
  have hs : slope (Y 707) (27*2048) 5=3*5184 ∧
      slope (Y 1061) (27*3072) 4=27*5184 ∧
      slope (X 707) (3*2048) 1=3*3072 := by decide +kernel
  rw [he.1,he.2.1,he.2.2,hs.1,hs.2.1,hs.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem hard_selector (v : Nat) (h : Hard (origin v)) : Hard (left v) ∨ Hard (right v) :=
  two_leaf_hard ⟨0,5,(physical v).1.symm⟩ ⟨1,0,(physical v).2.2⟩
      ⟨4,0,(physical v).2.1⟩ h

theorem excludes_least (v : Nat) (ih : ∀ j<origin v,¬Hard j) : ¬Hard (origin v) := by
  intro h
  rcases hard_selector v h with hl|hr
  · exact ih _ (lower v).1 hl
  · exact ih _ (lower v).2 hr
end R370RationalTwoLeaf
