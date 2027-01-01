import ExponentLadder
namespace ExponentCompress
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 600000
set_option linter.unnecessarySimpa false

private theorem evenStep (v : Nat) : Converges (2*v) → Converges v := by
  have h := shift_meet ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) v
  simpa only [Prog.at,Nat.zero_add,Nat.one_mul] using h

theorem evenRun (H d : Nat) : Converges (2^H*d) → Converges d := by
  induction H with
  | zero => simpa using (id : Converges d → Converges d)
  | succ H ih =>
    have h := evenStep (2^H*d)
    simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      (fun x => ih (h x))

private theorem oddStep (v : Nat) (hv : 0<v) :
    Converges (3*v-1) → Converges (2*v-1) := by
  have h := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) (v-1)
  change Converges (2+3*(v-1)) → Converges (1+2*(v-1)) at h
  rw [show 2+3*(v-1)=3*v-1 by omega,
      show 1+2*(v-1)=2*v-1 by omega] at h
  exact h

theorem oddRun (l d : Nat) (hd : 0<d) :
    Converges (3^(l+1)*d-1) → Converges (3*2^l*d-1) := by
  induction l generalizing d with
  | zero => simpa using (id : Converges (3*d-1) → Converges (3*d-1))
  | succ l ih =>
    have hp : 0<3^(l+1)*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    have step := oddStep (3^(l+1)*d) hp
    have rest := ih (2*d) (by omega)
    intro x
    have x0 : Converges (3*(3^(l+1)*d)-1) := by
      simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
        Nat.add_assoc] using x
    have x1 := step x0
    have x2 : Converges (3^(l+1)*(2*d)-1) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using x1
    have x3 := rest x2
    simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_assoc] using x3

theorem choose (H : Nat) (hH : 99≤H) :
    ∃ k l, k≠7 ∧ 99≤l ∧ l≤102 ∧ H=2*k+l := by
  let k0 := (H-99)/2
  have div := Nat.mod_add_div (H-99) 2
  have rem : (H-99)%2<2 := Nat.mod_lt _ (by decide)
  by_cases hk : k0=7
  · refine ⟨6,H-12,by decide,by omega,by omega,by omega⟩
  · refine ⟨k0,H-2*k0,hk,by omega,by omega,by omega⟩

theorem conditional (t H d k l : Nat) (hd : 0<d)
    (nk : k≠7) (hl : 99≤l) (eqH : H=2*k+l)
    (e : 128*(2^H*d)=9*Q19Second.z.at t+7)
    (get : Get (Q19Second.org t))
    (bridge : Converges d → Converges (3^(l+1)*d-1)) :
    Converges (2^H*d) → Converges (27*(2^H*d)-1) := by
  have poweq : 2^H=4^k*2^l := by
    rw [eqH,Nat.pow_add]
    have h : 2^(2*k)=4^k := by
      calc 2^(2*k) = (2^2)^k := Nat.pow_mul 2 2 k
        _ = 4^k := by rw [show 2^2=4 by decide]
    rw [h]
  have pos : 0<2^l*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have dy : 2^99∣2^l*d := by
    obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 hl
    exact ⟨v*d,by rw [hv];ac_rfl⟩
  have ee : 128*4^k*(2^l*d)=9*Q19Second.z.at t+7 := by
    calc 128*4^k*(2^l*d) = 128*((4^k*2^l)*d) := by ac_rfl
      _ = 128*(2^H*d) := by rw [←poweq]
      _ = 9*Q19Second.z.at t+7 := e
  have finish := ExponentLadder.real_finish t k (2^l*d) nk pos dy ee get
  intro start
  have c : Converges d := evenRun H d start
  have b := oddRun l d hd (bridge c)
  have endEq : 4^k*(2^l*d)=2^H*d := by rw [←Nat.mul_assoc,←poweq]
  rw [endEq] at finish
  exact finish (by simpa only [Nat.mul_assoc] using b)
end ExponentCompress
