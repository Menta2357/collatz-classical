import AffineGap1175Barrier
namespace AffineGapClockPhaseV2
open TerrasClock AffineGapUniversalLiftV2
set_option maxHeartbeats 1000000
private theorem pow3odd (j : Nat) : 3^j%2=1 := by
  induction j with
  | zero=>decide
  | succ j ih=>rw [Nat.pow_succ,Nat.mul_mod,ih]
-- Fixed asynchronous clocks cannot connect an entire cylinder when both
-- input slopes have identical dyadic valuation.
theorem equalClocks (p q a b k l N t0 : Nat)
    (F : ∀ t, orbit (X p a (t0+2^N*t)) k=
      orbit (X q b (t0+2^N*t)) l) : k=l := by
  obtain ⟨P,A,AL,AU,L⟩ := AffineGapClockBarrierV2.bookBound k (X p a t0) a 0
  obtain ⟨Q,B,BL,BU,R⟩ := AffineGapClockBarrierV2.bookBound l (X q b t0) b 0
  have E (p a t : Nat) : X p a (t0+2^N*(2^(k+l)*t))=
      X (X p a t0) a (0+2^k*(2^(N+l)*t)) := by
    unfold X
    rw [Nat.mul_add,Nat.zero_add,Nat.add_assoc,Nat.pow_add,Nat.pow_add]
    ac_rfl
  have E' (q b t : Nat) : X q b (t0+2^N*(2^(k+l)*t))=
      X (X q b t0) b (0+2^l*(2^(N+k)*t)) := by
    unfold X
    rw [Nat.mul_add,Nat.zero_add,Nat.add_assoc,Nat.pow_add,Nat.pow_add]
    ac_rfl
  have F' (t : Nat) : X P A (2^(N+l)*t)=X Q B (2^(N+k)*t) := by
    have H := F (2^(k+l)*t)
    rw [E p a t,E' q b t,L,R] at H
    exact H
  have Z0 : P=Q := by simpa [X] using F' 0
  have Z1 := F' 1
  unfold X at Z1
  rw [Z0] at Z1
  simp only [Nat.mul_one] at Z1
  have eq : 3^A*2^(N+l)=3^B*2^(N+k) := Nat.add_left_cancel Z1
  rw [Nat.mul_comm (3^A),Nat.mul_comm (3^B)] at eq
  have H := (ShadowBurdaDyadicGapDisjoint.oddUnique (N+l) (N+k) (3^A) (3^B) (pow3odd A) (pow3odd B) eq).1
  omega
theorem opposite (k : Nat) : orbit 1 k≠orbit 2 k := by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw [show k+1=1+k by omega,orbit_add,orbit_add]
    change orbit (shortcut 1) k≠orbit (shortcut 2) k
    have U : shortcut 1=2 := by decide
    have V : shortcut 2=1 := by decide
    rw [U,V]
    exact Ne.symm ih
theorem noSync (x y m : Nat) (X : orbit x m=1) (Y : orbit y m=2) : ∀ k, orbit x k≠orbit y k := by
  intro k H
  by_cases K : k≤m
  · have E : m=k+(m-k) := by omega
    rw [E,orbit_add,H,←orbit_add,←E] at X
    omega
  · have E : k=m+(k-m) := by omega
    rw [E,orbit_add,orbit_add,X,Y] at H
    exact opposite _ H
def i1175 := 326901822144528716796165271
theorem witness :
    orbit (3*i1175+2) 437=1 ∧ orbit (27*i1175+20) 437=2 ∧
    ∀ k, orbit (3*i1175+2) k≠orbit (27*i1175+20) k := by
  have X : orbit (3*i1175+2) 437=1 := by decide +kernel
  have Y : orbit (27*i1175+20) 437=2 := by decide +kernel
  exact ⟨X,Y,noSync _ _ _ X Y⟩
def w0 : Nat := 6+16*60704
def q0 : Nat := 506569406531497952+1350851717672992089*60704
def param0 : Nat := 7350593136+50031545098999707*w0
theorem filters : i1175%2048=1175 ∧ i1175%3=1 ∧ i1175%54≠9 ∧
    i1175=1803397266583+2507653251072*(19+256*(65536*(8*w0))) ∧
    q0%131072=65536 ∧
    orbit (9*q0-1) 16≠orbit q0 16 ∧
    orbit (27*param0+22) 16≠orbit (27*param0+26) 16 := by decide +kernel
end AffineGapClockPhaseV2
