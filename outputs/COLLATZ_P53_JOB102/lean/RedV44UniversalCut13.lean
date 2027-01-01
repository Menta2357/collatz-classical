import AffineTrace
namespace RedV44UniversalCut13
open TerrasClock
set_option maxHeartbeats 1500000
def U (w : Nat) :=93+243*w
def K (w : Nat) :=3133+8192*w
theorem left (w : Nat) : orbit (K w+2) 13=27*U w+1 := by
  have E := AffineTrace.sound 13 3135 8192 2512 6561 (by decide +kernel) w
  dsimp [K,U]
  rw [show 3133+8192*w+2=3135+8192*w by omega,show 27*(93+243*w)+1=2512+6561*w by omega]
  exact E
theorem right (w : Nat) : orbit (3*K w+2) 13=243*U w-1 := by
  have E := AffineTrace.sound 13 9401 24576 22598 59049 (by decide +kernel) w
  dsimp [K,U]
  rw [show 3*(3133+8192*w)+2=9401+24576*w by omega,show 243*(93+243*w)-1=22598+59049*w by omega]
  exact E
theorem fromRelation (u k : Nat) (E : 243*(k+2)+51=8192*u) :
    orbit (k+2) 13=27*u+1 ∧ orbit (3*k+2) 13=243*u-1 := by
  have hu : u%243=93 := by omega
  have H : u=U (u/243) := by unfold U;omega
  have K' : k=K (u/243) := by rw [H] at E; unfold U K at *;omega
  rw [H,K']
  exact ⟨left _,right _⟩
#print axioms fromRelation
end RedV44UniversalCut13
