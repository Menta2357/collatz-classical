import R370Y58Terminal62

namespace R370ReserveXVeto62
open Pruned370 NexoReserveShiftedSeedRouter
set_option maxHeartbeats 0
set_option maxRecDepth 1048576

def oddCount : Nat → Nat → Nat
  | _,0 => 0
  | a,k+1 => oddCount (step a) k + a%2

theorem trace_slope (s : Nat) (p q : Prog) (h : trace s p=some q) :
    2^s*q.d=3^(oddCount p.a s)*p.d := by
  induction s generalizing p with
  | zero =>
    simp only [trace,Option.some.injEq] at h
    subst q
    simp [oddCount]
  | succ s ih =>
    simp only [trace] at h
    split at h
    next even =>
      have P := ih (nxt p) h
      have ha : (nxt p).a=step p.a := by
        unfold nxt step
        split <;> rfl
      have hd : 2*(nxt p).d=3^(p.a%2)*p.d := by
        have E : 2*(p.d/2)=p.d := by omega
        have H := Nat.mod_lt p.a (by decide : 0<2)
        unfold nxt
        split
        next odd =>
          simp only [odd,Nat.pow_one]
          calc
            2*(3*(p.d/2)) = 3*(2*(p.d/2)) := by ac_rfl
            _ = 3*p.d := by rw [E]
        next notOdd =>
          have hz : p.a%2=0 := by omega
          simpa only [hz,Nat.pow_zero,Nat.one_mul] using E
      rw [ha] at P
      calc
        2^(s+1)*q.d = 2*(2^s*q.d) := by rw [Nat.pow_succ]; ac_rfl
        _ = 3^(oddCount (step p.a) s)*(2*(nxt p).d) := by rw [P]; ac_rfl
        _ = _ := by rw [hd,oddCount,Nat.pow_add,Nat.mul_assoc]
    next hn => contradiction

def seed (u : Nat) : Nat := 8192*(319+512*u)-1

theorem necessary (n : Nat) (p : NexoReserveShiftedSeedRouter.Route) (v : Nat)
    (eq : n=(O p).eval v) (hx : meet (X (O p)) p.tx (X (K p)) p.sx=true) :
    let x := orbit (3*n+2) p.tx
    let y := orbit (3*seed p.u+2) p.sx
    y≤x ∧ (x-y)*2^p.sx % (3^(oddCount (3*seed p.u+2) p.sx+1)*2^22)=0 := by
  have H := meet_sound _ _ _ _ hx v
  rw [x_eval,x_eval,←eq] at H
  unfold meet at hx
  split at hx
  next qx q hx' hs =>
    have hv := trace_sound p.sx (X (K p)) q hs v
    have h0 := trace_sound p.sx (X (K p)) q hs 0
    rw [x_eval, ←H] at hv
    change orbit (3*seed p.u+2) p.sx=q.a at h0
    have sl := trace_slope p.sx (X (K p)) q hs
    change 2^p.sx*q.d=3^(oddCount (3*seed p.u+2) p.sx)*(3*(8192*512*p.V)) at sl
    change orbit (3*n+2) p.tx=q.a+q.d*v at hv
    simp only [h0,hv]
    refine ⟨by omega,?_⟩
    rw [show (q.a+q.d*v)-q.a=q.d*v by omega]
    have factor :
        q.d*v*2^p.sx=(3^(oddCount (3*seed p.u+2) p.sx+1)*2^22)*(p.V*v) := by
      calc
        q.d*v*2^p.sx = (2^p.sx*q.d)*v := by ac_rfl
        _ = _ := by
          rw [sl,Nat.pow_succ,show (2:Nat)^22=8192*512 by decide]
          ac_rfl
    rw [factor,Nat.mul_mod_right]
  next => contradiction

def noPair (n u t s : Nat) : Bool :=
  let x := orbit (3*n+2) t
  let y := orbit (3*seed u+2) s
  decide (x<y ∨ (x-y)*2^s % (3^(oddCount (3*seed u+2) s+1)*2^22)≠0)

def checkSeed (n u : Nat) : Bool :=
  (List.range 134).all (fun t => (List.range 134).all (fun s => noPair n u t s))

theorem exclude (n : Nat) (ok : ∀ u<8, checkSeed n u=true) :
    ¬ R370ReserveShiftedSeedActive.Cut n := by
  rintro ⟨p,h,v,eq⟩
  have need := necessary n p v eq h.2.2.2.2.2.2.2.1
  have ht : p.tx<134 := by have H := h.2.2.2.1; omega
  have hs : p.sx<134 := by have H := h.2.2.2.2.1; omega
  have yes := List.all_eq_true.mp (ok p.u h.1) p.tx (List.mem_range.mpr ht)
  have no := List.all_eq_true.mp yes p.sx (List.mem_range.mpr hs)
  have bad := of_decide_eq_true no
  exact bad.elim (Nat.not_lt_of_ge need.1) (fun off => off need.2)

private theorem A0 : checkSeed R370Y58Terminal62.A 0=true := by decide +kernel
private theorem A1 : checkSeed R370Y58Terminal62.A 1=true := by decide +kernel
private theorem A2 : checkSeed R370Y58Terminal62.A 2=true := by decide +kernel
private theorem A3 : checkSeed R370Y58Terminal62.A 3=true := by decide +kernel
private theorem A4 : checkSeed R370Y58Terminal62.A 4=true := by decide +kernel
private theorem A5 : checkSeed R370Y58Terminal62.A 5=true := by decide +kernel
private theorem A6 : checkSeed R370Y58Terminal62.A 6=true := by decide +kernel
private theorem A7 : checkSeed R370Y58Terminal62.A 7=true := by decide +kernel

theorem noCutA : ¬R370ReserveShiftedSeedActive.Cut R370Y58Terminal62.A := by
  apply exclude
  intro u hu
  have disj : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
  rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact A0
  · exact A1
  · exact A2
  · exact A3
  · exact A4
  · exact A5
  · exact A6
  · exact A7
private theorem J0 : checkSeed R370Y58Terminal62.J 0=true := by decide +kernel
private theorem J1 : checkSeed R370Y58Terminal62.J 1=true := by decide +kernel
private theorem J2 : checkSeed R370Y58Terminal62.J 2=true := by decide +kernel
private theorem J3 : checkSeed R370Y58Terminal62.J 3=true := by decide +kernel
private theorem J4 : checkSeed R370Y58Terminal62.J 4=true := by decide +kernel
private theorem J5 : checkSeed R370Y58Terminal62.J 5=true := by decide +kernel
private theorem J6 : checkSeed R370Y58Terminal62.J 6=true := by decide +kernel
private theorem J7 : checkSeed R370Y58Terminal62.J 7=true := by decide +kernel

theorem noCutJ : ¬R370ReserveShiftedSeedActive.Cut R370Y58Terminal62.J := by
  apply exclude
  intro u hu
  have disj : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
  rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact J0
  · exact J1
  · exact J2
  · exact J3
  · exact J4
  · exact J5
  · exact J6
  · exact J7

end R370ReserveXVeto62
