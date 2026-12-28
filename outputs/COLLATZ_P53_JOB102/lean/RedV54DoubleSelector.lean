import RedV54GapCombined
import RedV45Congruence
namespace RedV54
open AdaptiveOddRun
set_option maxHeartbeats 1500000
private theorem powOdd (b k : Nat) (hb:b%2=1) : b^k%2=1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,hb]
theorem doubleSelector (j n B D : Nat) (hD:D%2=1) :
    ∃ r : Nat, r<2^(3*j+2*n+8) ∧ ∀ t : Nat,
      orbit (B+D*(r+2^(3*j+2*n+8)*t)) (3*j+2*n+8) =
      orbit (B+D*(r+2^(3*j+2*n+8)*t)-3) (3*j+2*n+8) := by
  let m:=2*n+3
  let g:=3*j+2
  let M:=2^m
  let H:=2^(m+3)
  let G:=2^g
  let L:=2^(g+m+3)
  have HM:H=M*8 := by dsimp [H,M];rw [Nat.pow_add]
  have LG:L=G*H := by dsimp [L,G,H];rw [show g+m+3=g+(m+3) by omega,Nat.pow_add]
  have LL:L=2^(3*j+2*n+8) := by dsimp [L,g,m];congr 1;omega
  have MP:M=2*(4^n*4) := by
    dsimp [M,m]
    rw [Nat.pow_add,Nat.pow_mul]
    change 4^n*8=2*(4^n*4)
    omega
  have GP:G=8^j*4 := by
    dsimp [G,g]
    rw [Nat.pow_add,Nat.pow_mul]
  have hM:8≤M := by
    change 2^3≤2^(2*n+3)
    exact Nat.pow_le_pow_right (show 0<(2:Nat) from by decide) (by omega)
  obtain ⟨s0,z0,hs0,Es0⟩:=RedV45.solve 3 0 (3^(n+1)) 1 (powOdd 3 _ (by decide)) (by decide)
  simp only [Nat.zero_add] at Es0
  let T:=3+M*s0
  have hT:T<H := by
    have Hs:M*(s0+1)≤M*8 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,Nat.mul_one] at Hs
    rw [HM];dsimp [T];omega
  obtain ⟨v0,z,hv0,Ev0⟩:=RedV45.solve (m+3) 0 (9^j) T (powOdd 9 _ (by decide)) hT
  simp only [Nat.zero_add] at Ev0
  have v0pos:0<v0 := by
    by_cases E:v0=0
    · rw [E,Nat.mul_zero] at Ev0
      dsimp [T] at Ev0
      omega
    · omega
  have hG:0<G := Nat.pow_pos (by decide)
  have htarget:G*v0<L := by rw [LG];exact Nat.mul_lt_mul_of_pos_left hv0 hG
  obtain ⟨r,q,hr,E⟩:=RedV45.solve (g+m+3) (B+7) D (G*v0) hD htarget
  rw [←LL]
  refine ⟨r,hr,?_⟩
  intro t
  let v:=v0+H*(q+D*t)
  let s:=s0+8*(z+9^j*(q+D*t))
  have hv:0<v := by dsimp [v];omega
  have Eq:B+D*(r+L*t)+7=G*v := by
    have P:B+D*(r+L*t)+7=B+7+D*r+L*(D*t) := by rw [Nat.mul_add];ac_rfl
    change B+7+D*r=G*v0+L*q at E
    rw [P,E,LG]
    dsimp [v]
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have Link:9^j*v=3+M*s := by
    dsimp [v,s]
    rw [Nat.mul_add,Ev0]
    change T+H*z+9^j*(H*(q+D*t))=3+M*(s0+8*(z+9^j*(q+D*t)))
    rw [HM]
    dsimp [T]
    simp only [Nat.mul_add]
    ac_rfl
  have S:s%8=s0%8 := by dsimp [s];omega
  have Phi0:(3^(n+1)*s0)%8=1 := by rw [Es0];omega
  have Phi:(3^n*(3*s))%8=1 := by
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.mul_mod,S,←Nat.mul_mod]
    exact Phi0
  have E1:B+D*(r+L*t)=8^j*(4*v)-7 := by
    rw [GP,Nat.mul_assoc] at Eq
    omega
  have E2:B+D*(r+L*t)-3=8^j*(4*v)-10 := by omega
  rw [E1,show 8^j*(4*v)-7-3=8^j*(4*v)-10 by omega,show 3*j+2*n+8=3*j+3+(2*n+5) by omega]
  rw [MP] at Link
  rw [show 2*(4^n*4)*s=2*(4^n*(4*s)) by ac_rfl] at Link
  exact combined j n v s hv Link Phi
#print axioms doubleSelector
end RedV54
