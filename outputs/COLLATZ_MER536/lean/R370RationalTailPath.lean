import R370RationalTwoLeaf
namespace R370RationalTailPath
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard
open TerrasClock (orbit)
open K2Delayed (affine slope)

inductive Edge (i : Nat) : Nat → Nat → Prop
  | physical {a b : Nat} : Joined a b → Edge i a b
  | lowerXY {k : Nat} : k<i → Edge i (X k) (Y k)
  | lowerYX {k : Nat} : k<i → Edge i (Y k) (X k)

inductive Walk (i : Nat) : Nat → Nat → Prop
  | nil (a : Nat) : Walk i a a
  | cons {a b c : Nat} : Edge i a b → Walk i b c → Walk i a c

theorem edge_joined {i a b : Nat} (ih : ∀ k<i,¬Hard k) (h : Edge i a b) : Joined a b := by
  classical
  cases h with
  | physical h => exact h
  | lowerXY hk => exact not_not.mp (ih _ hk)
  | lowerYX hk => exact joinedSymm (not_not.mp (ih _ hk))

theorem walk_joined {i a b : Nat} (ih : ∀ k<i,¬Hard k) (h : Walk i a b) : Joined a b := by
  induction h with
  | nil a => exact joinedRefl a
  | cons h _ hw => exact joinedTrans (edge_joined ih h) hw

theorem walk_excludes_least {i : Nat} (w : Walk i (X i) (Y i)) (ih : ∀ k<i,¬Hard k) : ¬Hard i :=
  fun h=>h (walk_joined ih w)

def origin (v : Nat) := 303038463+1146617856*v
def k (v : Nat) := 179578348+679477248*v
def j (v : Nat) := 141889065+536870912*v
def l (v : Nat) := 12626602+47775744*v

theorem lower (v : Nat) : k v<origin v ∧ j v<origin v ∧ l v<origin v := by
  unfold k j l origin
  omega

theorem physical (v : Nat) :
    orbit (Y (k v)) 4=X (origin v) ∧
    orbit (Y (j v)) 10=Y (origin v) ∧
    orbit (X (j v)) 14=orbit (Y (l v)) 1 ∧
    orbit (X (k v)) 7=X (l v) := by
  have ak : X (k v)=X 179578348+(3*679477248)*v := by unfold X k; ring
  have bk : Y (k v)=Y 179578348+(27*679477248)*v := by unfold Y k; ring
  have aj : X (j v)=X 141889065+(3*536870912)*v := by unfold X j; ring
  have bj : Y (j v)=Y 141889065+(27*536870912)*v := by unfold Y j; ring
  have al : X (l v)=X 12626602+(3*47775744)*v := by unfold X l; ring
  have bl : Y (l v)=Y 12626602+(27*47775744)*v := by unfold Y l; ring
  have ai : X (origin v)=X 303038463+(3*1146617856)*v := by unfold X origin; ring
  have bi : Y (origin v)=Y 303038463+(27*1146617856)*v := by unfold Y origin; ring
  rw [ak,bk,aj,bj,al,bl,ai,bi,affine _ _ _ _ (by decide),affine _ _ _ _ (by decide),
      affine _ _ _ _ (by decide),affine _ _ _ _ (by decide),affine _ _ _ _ (by decide)]
  have he : orbit (Y 179578348) 4=X 303038463 ∧ orbit (Y 141889065) 10=Y 303038463 ∧
      orbit (X 141889065) 14=orbit (Y 12626602) 1 ∧ orbit (X 179578348) 7=X 12626602 := by decide +kernel
  have hs : slope (Y 179578348) (27*679477248) 4=3*1146617856 ∧
      slope (Y 141889065) (27*536870912) 10=27*1146617856 ∧
      slope (X 141889065) (3*536870912) 14=slope (Y 12626602) (27*47775744) 1 ∧
      slope (X 179578348) (3*679477248) 7=3*47775744 := by decide +kernel
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem family_walk (v : Nat) : Walk (origin v) (X (origin v)) (Y (origin v)) :=
  .cons (.physical ⟨0,4,(physical v).1.symm⟩)
  (.cons (.lowerYX (lower v).1)
  (.cons (.physical ⟨7,0,(physical v).2.2.2⟩)
  (.cons (.lowerXY (lower v).2.2)
  (.cons (.physical ⟨1,14,(physical v).2.2.1.symm⟩)
  (.cons (.lowerXY (lower v).2.1)
  (.cons (.physical ⟨10,0,(physical v).2.1⟩) (.nil _)))))))

theorem family_excludes_least (v : Nat) (ih : ∀ j<origin v,¬Hard j) : ¬Hard (origin v) :=
  walk_excludes_least (family_walk v) ih
end R370RationalTailPath
