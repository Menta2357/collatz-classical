import R370OddTernaryInverseActive
namespace NexoOddTernaryNoCut
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoOddTernaryInverseRouter TerrasClock
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem sourceEq (p : Route) (v : Nat) (g : Grammar p) :
    3^p.q*((NexoOddTernaryInverseRouter.K p).at v)+p.c=2^p.m*((O p).at v) := by
  obtain ⟨ha,hlt,ho,hb,hb',hq,hq',hm,hm',rat,hc,hc',hco,hsmall,div,hy⟩ := g
  have Ebase : 3^p.q*(NexoOddTernaryInverseRouter.K p).a+p.c=2^p.m*p.a := by
    have H := Nat.mod_add_div (2^p.m*p.a-p.c) (3^p.q)
    rw [div,Nat.zero_add] at H
    change 3^p.q*((2^p.m*p.a-p.c)/3^p.q)+p.c=2^p.m*p.a
    omega
  have Ed : 3^p.q*(NexoOddTernaryInverseRouter.K p).d=2^p.m*(O p).d := by
    have P : 3^(p.q+3)=3^p.q*27 := by rw [Nat.pow_add]
    simp only [NexoOddTernaryInverseRouter.K,O]
    rw [P]
    have H : 3^p.q ∣ 2^p.m*(2^p.b*(3^p.q*27)) := by
      exact ⟨2^p.m*2^p.b*27,by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]⟩
    exact Nat.mul_div_cancel' H
  unfold Prog.at
  calc
    3^p.q*((NexoOddTernaryInverseRouter.K p).a+(NexoOddTernaryInverseRouter.K p).d*v)+p.c =
      (3^p.q*(NexoOddTernaryInverseRouter.K p).a+p.c)+(3^p.q*(NexoOddTernaryInverseRouter.K p).d)*v := by
        simp only [Nat.mul_add,Nat.mul_assoc]; omega
    _ = 2^p.m*((O p).a+(O p).d*v) := by rw [Ebase,Ed,Nat.mul_add,Nat.mul_assoc]; rfl
theorem candidate (p : Route) (v : Nat) (g : Grammar p) :
    (NexoOddTernaryInverseRouter.K p).at v=(2^p.m*((O p).at v)-p.c)/3^p.q := by
  have H := sourceEq p v g
  have E : 3^p.q*((NexoOddTernaryInverseRouter.K p).at v)=2^p.m*((O p).at v)-p.c := by omega
  exact Nat.eq_div_of_mul_eq_right (by exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3))) E
def Check (i : Nat) : Bool :=
  (List.range 6).all (fun q => (List.range 6).all (fun m => (List.range 266).all (fun c =>
    let k := (2^m*i-c)/3^q
    if 1≤q ∧ 1≤m ∧ 2^m<3^q ∧ 0<c ∧ c%2=1 ∧ c≤2^m*i ∧ (2^m*i-c)%3^q=0 ∧
        orbit (3*i+2) 4=orbit (3*k+2) (4+m)
    then (List.range 17).all (fun y => decide (orbit (27*k+20) (y+m)≠orbit (27*i+20) y))
    else true)))
theorem sound (i : Nat) (h : Check i=true) : ¬R370OddTernaryInverseActive.Cut i := by
  rintro ⟨p,⟨g,leaf,hx,hy⟩,v,E⟩
  have Kform := candidate p v g
  have X := meet_sound (xp (O p)) 4 (xp (NexoOddTernaryInverseRouter.K p)) (4+p.m) hx v
  have Y := meet_sound (yp (NexoOddTernaryInverseRouter.K p)) (p.y+p.m) (yp (O p)) p.y hy v
  rw [xp_at,xp_at] at X
  rw [yp_at,yp_at] at Y
  rw [Kform,←E] at X Y
  obtain ⟨ha,hlt,ho,hb,hb',hq,hq',hm,hm',rat,hc,hc',hco,hsmall,div,hy'⟩ := g
  have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h p.q (List.mem_range.mpr (by omega))) p.m (List.mem_range.mpr (by omega))) p.c (List.mem_range.mpr (by omega))
  let k := (2^p.m*i-p.c)/3^p.q
  change (if 1≤p.q ∧ 1≤p.m ∧ 2^p.m<3^p.q ∧ 0<p.c ∧ p.c%2=1 ∧ p.c≤2^p.m*i ∧ (2^p.m*i-p.c)%3^p.q=0 ∧
        orbit (3*i+2) 4=orbit (3*k+2) (4+p.m)
    then (List.range 17).all (fun y => decide (orbit (27*k+20) (y+p.m)≠orbit (27*i+20) y))
    else true)=true at H
  have S := sourceEq p v ⟨ha,hlt,ho,hb,hb',hq,hq',hm,hm',rat,hc,hc',hco,hsmall,div,hy'⟩
  rw [←E] at S
  have cpos : p.c≤2^p.m*i := by omega
  have divi : (2^p.m*i-p.c)%3^p.q=0 := by
    have W : 2^p.m*i-p.c=3^p.q*((NexoOddTernaryInverseRouter.K p).at v) := by omega
    rw [W,Nat.mul_mod_right]
  rw [if_pos ⟨hq,hm,rat,hc,hco,cpos,divi,X⟩] at H
  have N := of_decide_eq_true (List.all_eq_true.mp H p.y (List.mem_range.mpr (by omega)))
  exact N Y
#print axioms sourceEq
#print axioms candidate
#print axioms sound
end NexoOddTernaryNoCut
