import MersenneFirstGate

namespace MersenneRecover
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut shortcut_even shortcut_odd oddCount orbit_add oddCount_add)
open MersenneFirstGate (Paid Source)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-- A lower arm can be used only with a paid companion. -/
def Terminal (i p : Nat) : Prop :=
  Paid i p ∨ (p/27 < i ∧ p=Y (p/27) ∧ Paid i (X (p/27))) ∨
    (p/3 < i ∧ p=X (p/3) ∧ Paid i (Y (p/3)))

instance (i p : Nat) : Decidable (Terminal i p) := by
  unfold Terminal Paid
  infer_instance

theorem relaxed {i p : Nat} (h : Terminal i p) : Source i p := by
  rcases h with price | ⟨lt,e,_⟩ | ⟨lt,e,_⟩
  · exact Or.inl price
  · exact Or.inr ⟨_,lt,Or.inr e⟩
  · exact Or.inr ⟨_,lt,Or.inl e⟩

def takeHere (i n : Nat) : List Nat := if Terminal i n then [n] else []

/-- Branch on *both* inverse edges. Fuel decreases even on a doubling.
    h counts the remaining odd steps, not the length of the path. -/
def recover (i h n : Nat) : Nat → List Nat
  | 0 => takeHere i n
  | f+1 => takeHere i n ++ recover i h (2*n) f ++
      (if 0 < h ∧ n%3=2 then recover i (h-1) ((2*n-1)/3) f else [])

theorem immediate {i n p : Nat} : p ∈ takeHere i n ↔ Terminal i p ∧ p=n := by
  unfold takeHere
  split
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by assumption,rfl⟩
    · exact fun h => h.2
  · simp only [List.not_mem_nil,false_iff]
    rintro ⟨h,rfl⟩
    contradiction

theorem recover_exact (i p h n f : Nat) :
    p ∈ recover i h n f ↔
      Terminal i p ∧ ∃ k ≤ f, orbit p k=n ∧ oddCount p k ≤ h := by
  induction f generalizing h n with
  | zero =>
    simp [recover,immediate,orbit,oddCount]
  | succ f ih =>
    simp only [recover,List.mem_append,immediate]
    constructor
    · rintro ((⟨t,rfl⟩ | even) | odd)
      · exact ⟨t,0,by omega,rfl,Nat.zero_le _⟩
      · obtain ⟨t,k,le,e,c⟩ := (ih h (2*n)).mp even
        refine ⟨t,k+1,by omega,?_,?_⟩
        · rw [TerrasClock.orbit_succ,e]
          have eq := shortcut_even (x:=2*n) (by omega)
          omega
        · simp [oddCount,e,c]
      · split at odd
        next ok =>
          obtain ⟨t,k,le,e,c⟩ := (ih (h-1) ((2*n-1)/3)).mp odd
          have parity : orbit p k%2=1 := by omega
          refine ⟨t,k+1,by omega,?_,?_⟩
          · rw [TerrasClock.orbit_succ]
            have eq := shortcut_odd parity
            omega
          · simp only [oddCount,if_pos parity]
            omega
        next => simp at odd
    · rintro ⟨t,k,le,e,c⟩
      cases k with
      | zero => exact Or.inl (Or.inl ⟨t,e⟩)
      | succ k =>
        rw [TerrasClock.orbit_succ] at e
        rcases Nat.mod_two_eq_zero_or_one (orbit p k) with even | odd
        · have eq := shortcut_even even
          refine Or.inl (Or.inr ((ih h (2*n)).mpr ⟨t,k,by omega,by omega,?_⟩))
          simpa [oddCount,even] using c
        · have eq := shortcut_odd odd
          simp only [oddCount,if_pos odd] at c
          right
          rw [if_pos (show 0<h ∧ n%3=2 by omega)]
          exact (ih _ _).mpr ⟨t,k,by omega,by omega,by omega⟩

theorem propagate {x y : Nat} (meet : ∃ a b, orbit x a=orbit y b)
    (cx : Converges x) : Converges y := by
  obtain ⟨a,b,e⟩ := meet
  have c := (converges_shift x a).mpr cx
  rw [e] at c
  exact (converges_shift y b).mp c

/-- The two inputs are the lower meetings and their region theorem. -/
theorem valid {i p h k f : Nat} (found : p ∈ recover i h (orbit (Y i) k) f)
    (small : ∀ j < i, ∃ a b, orbit (X j) a=orbit (Y j) b)
    (region : ∀ x, Paid i x → Converges x) (xc : Converges (X i)) :
    ∃ a b, orbit (X i) a=orbit (Y i) b := by
  obtain ⟨terminal,r,_,e,_⟩ := (recover_exact _ _ _ _ _).mp found
  have cp : Converges p := by
    rcases terminal with paid | ⟨lt,eq,paid⟩ | ⟨lt,eq,paid⟩
    · exact region _ paid
    · exact eq.symm ▸ propagate (small _ lt) (region _ paid)
    · obtain ⟨a,b,ab⟩ := small _ lt
      have c := propagate ⟨b,a,ab.symm⟩ (region _ paid)
      exact eq.symm ▸ c
  obtain ⟨s,hs⟩ := xc
  obtain ⟨t,ht⟩ := propagate ⟨r,k,e⟩ cp
  exact ⟨s,t,hs.trans ht.symm⟩

theorem gate_hits :
    Y 65 ∈ recover 113 11 (orbit (Y 113) 53) 11 ∧
    169 ∈ recover 113 0 (orbit (Y 113) 66) 0 := by
  constructor
  · rw [recover_exact]
    exact ⟨by unfold Terminal Paid; decide +kernel,11,Nat.le_refl _,by decide +kernel,by decide +kernel⟩
  · rw [recover_exact]
    exact ⟨by unfold Terminal Paid; decide +kernel,0,Nat.le_refl _,by decide +kernel,by decide +kernel⟩

theorem gate_closed (small : ∀ j < 113, ¬¬ (∃ a b, orbit (X j) a=orbit (Y j) b)) :
    ∃ a b, orbit (X 113) a=orbit (Y 113) b :=
  MersenneFirstGate.descend (Classical.byContradiction (small 65 (by decide)))
    ⟨19,by decide +kernel⟩

end MersenneRecover
