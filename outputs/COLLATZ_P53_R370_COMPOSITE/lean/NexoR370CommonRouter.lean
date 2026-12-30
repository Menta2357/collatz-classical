import NexoR370Q27Offset2Q3
namespace NexoR370CommonRouter
open Pruned370 NexoReserveMinimalOneArm
set_option maxHeartbeats 500000
inductive Kind where | q3 | o2 | q27 deriving DecidableEq
structure State where
  kind : Kind
  x : Nat
def right (s : State) : Nat :=
  match s.kind with
  | .q3 => 3*s.x-1
  | .o2 => 3*s.x-2
  | .q27 => 27*s.x-1
def tag : Kind → Nat
 | .q3 => 2
 | .o2 => 1
 | .q27 => 0
def rank (s : State) := 3*s.x+tag s.kind
inductive Edge : State → State → Nat → Prop
 | q3four (u : Nat) (pos : 0<u) : Edge ⟨.q3,4*u⟩ ⟨.q27,u⟩ 2
 | q3two (u : Nat) : Edge ⟨.q3,2+4*u⟩ ⟨.o2,2+3*u⟩ 2
 | q3one (u : Nat) (pos : 0<u) : Edge ⟨.q3,1+4*u⟩ ⟨.q3,1+3*u⟩ 2
 | o2even (u : Nat) (pos : 0<u) : Edge ⟨.o2,2*u⟩ ⟨.q3,u⟩ 1
 | o2one (u : Nat) (pos : 0<u) : Edge ⟨.o2,1+4*u⟩ ⟨.o2,1+3*u⟩ 2
 | q27loop (u : Nat) : Edge ⟨.q27,113+128*u⟩ ⟨.q27,8+9*u⟩ 7
theorem drop {s t : State} {n : Nat} (e : Edge s t n) : rank t<rank s := by
  cases e <;> simp [rank,tag] <;> omega
theorem physical {s t : State} {n : Nat} (e : Edge s t n) :
    orbit s.x n=t.x ∧ orbit (right s) n=right t := by
  cases e with
  | q3four u pos =>
    have A := trace_sound 2 ⟨0,4⟩ ⟨0,1⟩ (by decide +kernel) u
    have B := trace_sound 2 ⟨11,12⟩ ⟨26,27⟩ (by decide +kernel) (u-1)
    change orbit (0+4*u) 2=0+1*u at A
    change orbit (11+12*(u-1)) 2=26+27*(u-1) at B
    constructor
    · simpa using A
    · dsimp [right]
      rw [show 3*(4*u)-1=11+12*(u-1) by omega,B]; omega
  | q3two u =>
    have A := trace_sound 2 ⟨2,4⟩ ⟨2,3⟩ (by decide +kernel) u
    have B := trace_sound 2 ⟨5,12⟩ ⟨4,9⟩ (by decide +kernel) u
    constructor
    · exact A
    · dsimp [right]
      rw [show 3*(2+4*u)-1=5+12*u by omega]
      change orbit (5+12*u) 2=4+9*u at B
      rw [B]; omega
  | q3one u pos =>
    have A := trace_sound 2 ⟨1,4⟩ ⟨1,3⟩ (by decide +kernel) u
    have B := trace_sound 2 ⟨2,12⟩ ⟨2,9⟩ (by decide +kernel) u
    constructor
    · exact A
    · dsimp [right]
      rw [show 3*(1+4*u)-1=2+12*u by omega]
      change orbit (2+12*u) 2=2+9*u at B
      rw [B]; omega
  | o2even u pos =>
    constructor
    · change step (2*u)=u
      unfold step; split <;> omega
    · change step (3*(2*u)-2)=3*u-1
      unfold step; split <;> omega
  | o2one u pos =>
    have A := NexoR370Q27Offset2Q3.block u
    have B := NexoR370Q27Offset2Q3.block (3*u)
    refine ⟨A,?_⟩
    dsimp [right]
    have E : 3*(1+4*u)-2=1+4*(3*u) := by omega
    rw [E,B]; omega
  | q27loop u =>
    have A := trace_sound 7 ⟨113,128⟩ ⟨8,9⟩ (by decide +kernel) u
    have B := trace_sound 7 ⟨3050,3456⟩ ⟨215,243⟩ (by decide +kernel) u
    constructor
    · exact A
    · dsimp [right]
      rw [show 27*(113+128*u)-1=3050+3456*u by omega]
      change orbit (3050+3456*u) 7=215+243*u at B
      rw [B]; omega
def Paid (s : State) : Prop := Conv s.x → Conv (right s)
theorem payStep {s t : State} {n : Nat} (e : Edge s t n) : Paid t → Paid s := by
  intro pay c
  obtain ⟨a,b⟩ := physical e
  have C := (conv_shift s.x n).mpr c
  rw [a] at C
  have D := pay C
  apply (conv_shift (right s) n).mp
  rwa [b]
inductive Reach : State → State → Prop
 | nil (s : State) : Reach s s
 | cons {s t u : State} {n : Nat} : Edge s t n → Reach t u → Reach s u
theorem payReach {s t : State} (r : Reach s t) : Paid t → Paid s := by
  induction r with
  | nil => exact id
  | cons e r ih => intro p; exact payStep e (ih p)
theorem sink (s : State) : ∃ t, Reach s t ∧ ¬∃ (u : State) (n : Nat), Edge t u n := by
  classical
  have P : ∀ k (s : State), rank s=k → ∃ t, Reach s t ∧ ¬∃ (u : State) (n : Nat), Edge t u n := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hs
      by_cases h : ∃ (u : State) (n : Nat), Edge s u n
      · obtain ⟨u,n,e⟩ := h
        have D := drop e
        rw [hs] at D
        obtain ⟨t,r,stop⟩ := ih (rank u) D u rfl
        exact ⟨t,Reach.cons e r,stop⟩
      · exact ⟨s,Reach.nil s,h⟩
  exact P (rank s) s rfl
#print axioms drop
#print axioms physical
#print axioms payReach
#print axioms sink
end NexoR370CommonRouter
