import ShadowOrientedAtlas1024Macros
namespace ShadowOrientedHeightLadder
open TerrasClock CollatzCharacterBridge.CoberturaInverted ShadowOrientedMinimum
set_option maxHeartbeats 1500000

def Bi (a : Nat) : Prop := Converges (X a) ↔ Converges (Y a)
def next (i : Nat) : Nat := 9*i+6
def rung (i : Nat) : Nat := 3*X i+1

theorem nextX (i : Nat) : X (next i)=Y i := by unfold X Y next; omega

theorem peel4 (m : Nat) : Converges (4*m) ↔ Converges m := by
  have E := converges_shift (4*m) 2
  rw [show 4*m=2^2*m by rfl, Shadow17Suffix.evenPeel] at E
  exact E.symm

theorem samePair {u : Nat} (h : u%4=3) :
    Converges (u-1) ↔ Converges (3*u-1) := by
  let m := u/4
  have hf : u=4*m+3 := by unfold m; omega
  have C : 3*u-1=8+2^2*(3*m) := by omega
  have D : u-1=2+2^2*m := by omega
  have ltail : orbit (3*u-1) 2=2+3*m := by
    rw [C,(cylinder 8 2 (3*m)).1]
    simp only [show orbit 8 2=2 by decide,show oddCount 8 2=0 by decide,Nat.pow_zero,Nat.one_mul]
  have rtail : orbit (u-1) 2=2+3*m := by
    rw [D,(cylinder 2 2 m).1]
    simp only [show orbit 2 2=2 by decide,show oddCount 2 2=1 by decide,Nat.pow_one]
  rw [← converges_shift (u-1) 2, ← converges_shift (3*u-1) 2, rtail,ltail]

theorem ladder {u : Nat} (hp : u%4=1) (hm : u%3=0) :
    ∃ i, (Bi i → Bi (next i) → Bi (next (next i)) →
      (Converges (u-1) ↔ Converges (729*u-1))) := by
  let m := u/4
  have H : u=4*m+1 := by unfold m; omega
  have M : m%3=2 := by omega
  let i := (m-2)/3
  have I : X i=m := by unfold X i; omega
  have F : u-1=4*X i := by omega
  have T : 729*u-1=4*Y (next (next i)) := by unfold Y next X at *; omega
  refine ⟨i,?_⟩
  intro b0 b1 b2
  rw [F,T,peel4,peel4]
  unfold Bi at b0 b1 b2
  rw [nextX] at b1 b2
  exact b0.trans (b1.trans b2)

theorem ladderOdd {u : Nat} (hp : u%2=1) (hm : u%3=0) :
    ∃ i, (Bi i → Bi (next i) → Bi (next (next i)) →
      (Converges (u-1) ↔ Converges (729*u-1))) := by
  have phases : u%4=1 ∨ u%4=3 := by omega
  rcases phases with h|h
  · exact ladder h hm
  · have H := samePair h
    have H2 := samePair (u:=729*u) (by omega)
    obtain ⟨i,L⟩ := ladder (u:=3*u) (by omega) (by omega)
    refine ⟨i,?_⟩
    intro b0 b1 b2
    have E := L b0 b1 b2
    rw [show 729*(3*u)=3*(729*u) by omega] at E
    exact H.trans (E.trans H2.symm)

/-- In the three rungs, at most one can have height >=3. -/
theorem oneHigh (i : Nat) :
    (rung i%8=0 → rung (next i)%8≠0 ∧ rung (next (next i))%8≠0) ∧
    (rung (next i)%8=0 → rung (next (next i))%8≠0) := by
  unfold rung next X
  omega

/-- Two heights, differing by six, with the same core c. The lower root
    and three explicit transfer obligations suffice, irrespective of size.
    No assertion that any of these obligations is paid. -/
theorem sixHeight {a b n c : Nat} (hc : 0<c) (odd : c%2=1)
    (low : 3*X b+1=2^(n+5)*c)
    (high : 3*X a+1=2^(n+11)*c) :
    ∃ i, Bi b → Bi i → Bi (next i) → Bi (next (next i)) → Bi a := by
  have L := ShadowOriented17Reduce.reduction hc low
  have H := ShadowOriented17Reduce.reduction (a:=a) (n:=n+6) hc (by
    rw [show n+6+5=n+11 by omega]; exact high)
  let u := 3^(n+6)*c
  have Hpow : 3^(n+12)*c=729*u := by
    unfold u
    rw [show n+12=n+6+6 by omega, Nat.pow_add,show (3:Nat)^6=729 by decide]
    ac_rfl
  have u3 : u%3=0 := by
    unfold u
    rw [show n+6=(n+5)+1 by omega,Nat.pow_succ, show 3^(n+5)*3*c=3*(3^(n+5)*c) by ac_rfl]
    omega
  have uodd : u%2=1 := by
    unfold u
    simp [Nat.mul_mod, Nat.pow_mod, odd]
  obtain ⟨i,HL⟩ := ladderOdd uodd u3
  refine ⟨i,?_⟩
  intro B B0 B1 B2
  have IA := HL B0 B1 B2
  have Lx := converges_shift (X b) (n+5)
  have Ly := converges_shift (Y b) (n+5)
  rw [L.1] at Lx
  rw [L.2] at Ly
  have Hx := converges_shift (X a) (n+6+5)
  have Hy := converges_shift (Y a) (n+6+5)
  rw [H.1] at Hx
  rw [H.2,show n+6+6=n+12 by omega,Hpow] at Hy
  exact Hx.symm.trans (Lx.trans (B.trans (Ly.symm.trans (IA.trans Hy))))
theorem lowerExists {a n c : Nat} (hc : 0<c)
    (high : 3*X a+1=2^(n+11)*c) :
    ∃ b, b<a ∧ 3*X b+1=2^(n+5)*c := by
  let V := 2^(n+5)*c
  have E : 2^(n+11)*c=64*V := by
    unfold V
    rw [show n+11=n+5+6 by omega, Nat.pow_add,show (2:Nat)^6=64 by decide]
    ac_rfl
  have H : 9*a+7=64*V := by rw [← E,← high]; unfold X; omega
  have M := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 5≤n+5 by omega)
  have L := Nat.mul_le_mul_right c M
  have P : 32≤V := by unfold V; rw [show (2:Nat)^5=32 by decide] at L; omega
  let b := (V-7)/9
  have B : 9*b+7=V := by unfold b; omega
  refine ⟨b,by omega,?_⟩
  unfold X
  omega

theorem descendOrThree {a n c : Nat} (hc : 0<c) (odd : c%2=1)
    (high : 3*X a+1=2^(n+11)*c) :
    ∃ b i, b<a ∧ 3*X b+1=2^(n+5)*c ∧
      (Bi b → Bi i → Bi (next i) → Bi (next (next i)) → Bi a) := by
  obtain ⟨b,lt,low⟩ := lowerExists hc high
  obtain ⟨i,H⟩ := sixHeight hc odd low high
  exact ⟨b,i,lt,low,H⟩
end ShadowOrientedHeightLadder
