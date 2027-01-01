import ShadowOrientedHeightVariableEdge
namespace ShadowOrientedHeightPhysicalWords
open ShadowOrientedHeightVariableEdge ShadowOrientedHeightFiniteWords ShadowOrientedHeightPeriod CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

def books : Nat → List (Nat×Nat) → List Book
  | _,[] => []
  | n,(m,s)::ss => edge n m s::books m ss

def Valid (ss : List (Nat×Nat)) : Prop := ∀ w∈ss, w.2<6

def Actual (n m s c d : Nat) : Prop :=
  Core n c ∧ Core m d ∧ Holds (edge n m s) c d ∧
  3*X (idx n c)+1=2^(n+20)*c ∧
  3*X (idx m d)+1=2^(m+20)*d ∧
  ∃ i, (if (3^(n+15)*c)%4=1 then 3^(n+15)*c else 3*(3^(n+15)*c))=4*X i+1 ∧
    idx m d=atRung (s/2) i

def ActualRun : Nat → List (Nat×Nat) → Nat → Nat → Prop
  | n,[],c,d => c=d ∧ Core n c
  | n,(m,s)::ss,c,d => ∃ v, Actual n m s c v ∧ ActualRun m ss v d

theorem booksOK (n : Nat) (ss : List (Nat×Nat)) :
    ∀ w∈books n ss, OK w := by
  induction ss generalizing n with
  | nil => simp [books]
  | cons p ps ih =>
    rcases p with ⟨m,s⟩
    intro w hw
    simp only [books,List.mem_cons] at hw
    rcases hw with eq|rest
    · subst w; unfold OK edge; simp [Nat.pow_mod]
    · exact ih m w rest

theorem oddStart (ws : List Book) (c d : Nat) (H : OddExec ws c d) : c%2=1 := by
  cases ws <;> exact (by first | exact H.2 | exact H.1)

theorem realize : ∀ ss : List (Nat×Nat), Valid ss → ∀ n c d,
    Core n c → OddExec (books n ss) c d → ActualRun n ss c d := by
  intro ss
  induction ss with
  | nil =>
    intro _ n c d C H
    exact ⟨H.1,C⟩
  | cons p ps ih =>
    rcases p with ⟨m,s⟩
    intro valid n c d C H
    obtain ⟨_,v,edgeH,rest⟩ := H
    have hs : s<6 := valid (m,s) (by simp)
    have V : Valid ps := by intro w hw; exact valid w (by simp [hw])
    have vo : v%2=1 := oddStart (books m ps) v d rest
    have A := realEdge hs C vo edgeH
    exact ⟨v,⟨C,A.1,edgeH,A.2.1,A.2.2.1,A.2.2.2⟩,ih V m v d A.1 rest⟩

def base (n : Nat) : Nat := 7*5^(n+20)

theorem baseOdd (n : Nat) : base n%2=1 := by
  simp [base,Nat.mul_mod,Nat.pow_mod]

theorem baseMod (n : Nat) : (2^(n+20)*base n)%9=7 := by
  have E : 2^(n+20)*base n=7*10^(n+20) := by
    unfold base
    rw [← Nat.mul_assoc (2^(n+20)) 7 (5^(n+20)),
      Nat.mul_comm (2^(n+20)) 7, Nat.mul_assoc,
      ← Nat.mul_pow 2 5 (n+20)]
  rw [E,Nat.mul_mod,Nat.pow_mod]
  rw [show (10:Nat)%9=1 by decide,Nat.one_pow]

theorem baseCore (n x : Nat) : Core n (base n+18*x) := by
  refine ⟨?_,?_⟩
  · have H := baseOdd n
    omega
  · have E : 2^(n+20)*(18*x)=9*(2*(2^(n+20)*x)) := by
      rw [← Nat.mul_assoc (2^(n+20)) 18 x,Nat.mul_comm (2^(n+20)) 18,Nat.mul_assoc]
      rw [← Nat.mul_assoc 9 2 (2^(n+20)*x)]
    rw [Nat.mul_add,E,Nat.add_comm (2^(n+20)*base n) (9*(2*(2^(n+20)*x))),
        Nat.mul_comm 9 (2*(2^(n+20)*x)),Nat.mul_add_mod']
    exact baseMod n

/-- All finite high-mode words with completely variable heights and any
    of the six modes (equivalently one of three genuine rungs). -/
theorem finitePhysical (n : Nat) (ss : List (Nat×Nat)) (V : Valid ss) :
    ∃ t K C S, 0<K ∧ C%2=1 ∧ S%2=1 ∧
      ∀ z, ActualRun n ss (base n+18*(t+K*z)) (C+2*S*z) := by
  obtain ⟨t,K,C,S,kp,co,so,L⟩ :=
    finiteCylinder (books n ss) (booksOK n ss) (base n) 9 (baseOdd n) (by decide)
  refine ⟨t,K,C,S,kp,co,so,?_⟩
  intro z
  exact realize ss V n _ _ (baseCore n (t+K*z)) (L z)
end ShadowOrientedHeightPhysicalWords
