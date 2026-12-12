import TerrasClock

namespace CollatzCharacterBridge.CoberturaInverted

open TerrasClock (shortcut orbit orbit_add orbit_succ oddCount additive)

set_option maxHeartbeats 850000
set_option maxRecDepth 14000

def X (v : Nat) : Nat := 3*v+2
def Y (v : Nat) : Nat := 27*v+20

/-- All clocks are measured in the existing shortcut map. -/
def Converges (x : Nat) : Prop := ∃ k, orbit x k=1
def Transfer (v : Nat) : Prop := Converges (X v) → Converges (Y v)

private theorem shortcut_shift (x d : Nat) :
    shortcut (x+2*d)=shortcut x+(if x%2=1 then 3 else 1)*d := by
  have parity : (x+2*d)%2=x%2 := by omega
  by_cases odd : x%2=1
  · simp only [shortcut,parity,if_pos odd]
    omega
  · simp only [shortcut,parity,if_neg odd,Nat.one_mul]
    omega

/-- The arithmetic cylinder changes the input while keeping the observed
odd count and additive at the same shortcut clock. -/
theorem cylinder (x n q : Nat) :
    orbit (x+2^n*q) n=orbit x n+3^oddCount x n*q ∧
      oddCount (x+2^n*q) n=oddCount x n ∧
      additive (x+2^n*q) n=additive x n := by
  induction n generalizing q with
  | zero => simp [orbit,oddCount,additive]
  | succ n ih =>
    have scale : 2^(n+1)*q=2^n*(2*q) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [scale]
    obtain ⟨state,cnt,cost⟩ := ih (2*q)
    rw [show 3^oddCount x n*(2*q)=2*(3^oddCount x n*q) by ac_rfl] at state
    have parity : orbit (x+2^n*(2*q)) n%2=orbit x n%2 := by rw [state]; omega
    constructor
    · rw [orbit_succ,orbit_succ,state,shortcut_shift]
      by_cases odd : orbit x n%2=1
      · simp only [oddCount,odd,if_pos,Nat.pow_succ]
        ac_rfl
      · simp only [oddCount,if_neg odd,Nat.one_mul,Nat.add_zero]
    · constructor <;> simp only [oddCount,additive,cnt,cost,parity]

private theorem converges_step (x : Nat) : Converges (shortcut x) ↔ Converges x := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨1+k,by rw [orbit_add]; exact h⟩
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      change x=1 at h
      rw [h]
      exact ⟨1,by decide⟩
    | succ k =>
      rw [show k+1=1+k by omega,orbit_add] at h
      exact ⟨k,h⟩

theorem converges_shift (x n : Nat) : Converges (orbit x n) ↔ Converges x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ,converges_step]; exact ih

/-- The single swap transports both original clocks. The two sides
use different numbers of odd steps and different additives. -/
theorem single_swap (m : Nat) :
    orbit (X (448+512*m)) 9=Y (23+27*m) ∧
    orbit (Y (448+512*m)) 9=X (23+27*m) ∧
    oddCount (X (448+512*m)) 9=5 ∧ additive (X (448+512*m)) 9=1114 ∧
    oddCount (Y (448+512*m)) 9=1 ∧ additive (Y (448+512*m)) 9=4 := by
  have lx : X (448+512*m)=1346+2^9*(3*m) := by
    dsimp only [X]; simp only [Nat.reducePow]; omega
  have ry : Y (448+512*m)=12116+2^9*(27*m) := by
    dsimp only [Y]; simp only [Nat.reducePow]; omega
  obtain ⟨left,ln,lc⟩ := cylinder 1346 9 (3*m)
  obtain ⟨right,rn,rc⟩ := cylinder 12116 9 (27*m)
  have nx : oddCount 1346 9=5 := by decide
  have ny : oddCount 12116 9=1 := by decide
  refine ⟨?_,?_,lx.symm ▸ ln.trans nx,lx.symm ▸ lc.trans (by decide),
    ry.symm ▸ rn.trans ny,ry.symm ▸ rc.trans (by decide)⟩
  · rw [lx,left,show orbit 1346 9=641 by decide,nx]
    dsimp only [Y]; simp only [Nat.reducePow]; omega
  · rw [ry,right,show orbit 12116 9=71 by decide,ny]
    dsimp only [X]; simp only [Nat.reducePow]; omega

/-- With one swap, forward transfer becomes the reverse arrow. -/
theorem single_direction (m : Nat) :
    Transfer (448+512*m) ↔ (Converges (Y (23+27*m)) → Converges (X (23+27*m))) := by
  obtain ⟨left,right,_⟩ := single_swap m
  have lx := converges_shift (X (448+512*m)) 9
  have ry := converges_shift (Y (448+512*m)) 9
  rw [left] at lx
  rw [right] at ry
  exact ⟨fun h hy => ry.mpr (h (lx.mp hy)),fun h hx => ry.mp (h (lx.mpr hx))⟩

/-- On this residue the smaller pair is another physical swap.
Composing the two clocks restores the forward direction. -/
theorem double_swap (q : Nat) :
    563+729*q<202688+262144*q ∧
    orbit (X (202688+262144*q)) 18=X (563+729*q) ∧
    orbit (Y (202688+262144*q)) 18=Y (563+729*q) := by
  have first : 202688+262144*q=448+512*(395+512*q) := by omega
  have middle : 23+27*(395+512*q)=448+512*(20+27*q) := by omega
  have last : 23+27*(20+27*q)=563+729*q := by omega
  have ⟨lx,ry,_⟩ := single_swap (395+512*q)
  have ⟨rx,ly,_⟩ := single_swap (20+27*q)
  refine ⟨by omega,?_,?_⟩
  · rw [show (18:Nat)=9+9 by decide,orbit_add,first,lx,middle,ly,last]
  · rw [show (18:Nat)=9+9 by decide,orbit_add,first,ry,middle,rx,last]

theorem double_transfer (q : Nat) :
    Transfer (202688+262144*q) ↔ Transfer (563+729*q) := by
  obtain ⟨_,left,right⟩ := double_swap q
  have lx := converges_shift (X (202688+262144*q)) 18
  have ry := converges_shift (Y (202688+262144*q)) 18
  rw [left] at lx
  rw [right] at ry
  exact ⟨fun h hx => ry.mpr (h (lx.mp hx)),fun h hx => ry.mp (h (lx.mpr hx))⟩

theorem residue_transfer {v : Nat} (phase : v%262144=202688)
    (smaller : ∀ r<v, Transfer r) : Transfer v := by
  let q := v/262144
  have form : v=202688+262144*q := by dsimp only [q]; omega
  specialize smaller (563+729*q) (by rw [form]; exact (double_swap q).1)
  exact form.symm ▸ (double_transfer q).mpr smaller

private theorem fixed_merge (q : Nat) :
    orbit (X (36+64*q)) 6=47+81*q ∧ orbit (Y (36+64*q)) 6=47+81*q := by
  have lx : X (36+64*q)=110+2^6*(3*q) := by dsimp only [X]; simp only [Nat.reducePow]; omega
  have ry : Y (36+64*q)=992+2^6*(27*q) := by dsimp only [Y]; simp only [Nat.reducePow]; omega
  have left := (cylinder 110 6 (3*q)).1
  have right := (cylinder 992 6 (27*q)).1
  constructor
  · rw [lx,left,show orbit 110 6=47 by decide,show oddCount 110 6=3 by decide]
    simp only [Nat.reducePow]; omega
  · rw [ry,right,show orbit 992 6=47 by decide,show oddCount 992 6=1 by decide]
    simp only [Nat.reducePow]; omega

/-- When the swapped pair is already a symmetric physical merge,
the original pair merges as well, without any induction premise. -/
theorem single_then_merge (q : Nat) :
    orbit (X (28608+32768*q)) 15=1910+2187*q ∧
    orbit (Y (28608+32768*q)) 15=1910+2187*q := by
  have first : 28608+32768*q=448+512*(55+64*q) := by omega
  have middle : 23+27*(55+64*q)=36+64*(23+27*q) := by omega
  have ⟨left,right,_⟩ := single_swap (55+64*q)
  have ⟨ml,mr⟩ := fixed_merge (23+27*q)
  constructor
  · rw [show (15:Nat)=9+6 by decide,orbit_add,first,left,middle,mr]
    omega
  · rw [show (15:Nat)=9+6 by decide,orbit_add,first,right,middle,ml]
    omega

theorem direct_transfer (q : Nat) : Transfer (28608+32768*q) := by
  intro hx
  obtain ⟨left,right⟩ := single_then_merge q
  have terminal := (converges_shift (X (28608+32768*q)) 15).mpr hx
  rw [left,←right] at terminal
  exact (converges_shift (Y (28608+32768*q)) 15).mp terminal

end CollatzCharacterBridge.CoberturaInverted
