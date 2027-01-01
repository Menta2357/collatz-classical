import NexoOddTernaryNoCut

namespace O2Odd232
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoOddTernaryInverseRouter TerrasClock

set_option maxHeartbeats 400000
set_option maxRecDepth 8192

-- The two clocks are affine when the strides are divisible by 2^4 and
-- 2^(4+m), respectively.  3888 = 16 * 3^5 handles every denominator.
private theorem linear (a n d : Nat) :
    ∃ b e, AffineTrace.go n a (2^n*d) = some (b,e) := by
  induction n generalizing a d with
  | zero => exact ⟨a, 2^0*d, rfl⟩
  | succ n ih =>
    rw [AffineTrace.go, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
    rw [if_pos (by omega), show 2*(2^n*d)/2 = 2^n*d by omega]
    split
    · exact ih _ _
    · rw [show 3*(2^n*d)=2^n*(3*d) by ac_rfl]
      exact ih _ _

private theorem linX (i n d : Nat) :
    ∃ e, ∀ t, orbit (X (i + 2^n*d*t)) n = orbit (X i) n + e*t := by
  obtain ⟨b,e,g⟩ := linear (X i) n (3*d)
  have eq := AffineTrace.sound _ _ _ _ _ g 0
  simp only [Nat.mul_zero, Nat.add_zero] at eq
  refine ⟨e,fun t => ?_⟩
  rw [eq, ← AffineTrace.sound _ _ _ _ _ g t]
  unfold X
  rw [Nat.mul_add, Nat.add_right_comm _ _ 2]
  congr 2
  ac_rfl

private def Check (r : Nat) : Bool :=
  (List.range 6).all (fun q => (List.range 6).all (fun m =>
    if 1≤q ∧ 1≤m ∧ 2^m<3^q then
      (List.range 266).all (fun c =>
        if c%2=1 ∧ (2^m*r-c)%3^q=0 then
          decide (orbit (3*r+2) 4 ≠ orbit (3*((2^m*r-c)/3^q)+2) (4+m))
        else true)
    else true))

private theorem exclude (i r : Nat) (hr : 266 ≤ r) (res : i%3888=r) (ok : Check r=true) :
    ¬ R370OddTernaryInverseActive.Cut i := by
  rintro ⟨p,⟨g,_,mx,_⟩,v,hv⟩
  have src := NexoOddTernaryNoCut.sourceEq p v g
  have exp := NexoOddTernaryNoCut.sourceEq p (v+3888) g
  have ev := meet_sound _ _ _ _ mx v
  have ev' := meet_sound _ _ _ _ mx (v+3888)
  rw [xp_at,xp_at,←hv] at ev
  rw [xp_at,xp_at] at ev'
  obtain ⟨_,_,_,_,_,hq,hq',hm,hm',rat,_,hc',hco,_,_,_⟩ := g
  let t := i/3888
  let D := (O p).d
  let f := 2^(4+p.m) * 3^(5-p.q)
  let k := (2^p.m*r-p.c)/3^p.q
  have hD : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hi : i=r+3888*t := by
    rw [← res]
    exact (Nat.mod_add_div i 3888).symm
  have hi' : (O p).at (v+3888)=r+3888*(t+D) := by
    unfold Prog.at at hv ⊢
    rw [Nat.mul_add, Nat.mul_add 3888, Nat.mul_comm _ 3888]
    change (O p).a + ((O p).d*v + 3888*D) = _
    omega
  have scale : 3^p.q*f=2^p.m*3888 := by
    unfold f
    rw [Nat.pow_add,show 3888=2^4*3^5 by decide, show 3^5=3^p.q*3^(5-p.q) by
      rw [← Nat.pow_add, show p.q+(5-p.q)=5 by omega]]
    ac_rfl
  have pos : 0<3^p.q := Nat.pow_pos (by decide)
  have e0 : p.c ≤ 2^p.m*r := by
    have H := Nat.mul_le_mul_right r (show 1 ≤ 2^p.m from Nat.pow_pos (by decide))
    omega
  rw [←hv,hi,Nat.mul_add,← Nat.mul_assoc (2^p.m) 3888 t,←scale,Nat.mul_assoc] at src
  have rem : (2^p.m*r-p.c)%3^p.q=0 := by
    have h : 2^p.m*r-p.c + 3^p.q*(f*t)=3^p.q*((NexoOddTernaryInverseRouter.K p).at v) := by omega
    rw [← Nat.add_mul_mod_self_left (2^p.m*r-p.c) (3^p.q) (f*t),h,Nat.mul_mod_right]
  have base : 3^p.q*k+p.c = 2^p.m*r := by
    have h := Nat.mod_add_div (2^p.m*r-p.c) (3^p.q)
    rw [rem,Nat.zero_add] at h
    unfold k
    omega
  have ks (x y : Nat) (hs : 3^p.q*x+p.c=2^p.m*r+3^p.q*(f*y)) : x=k+f*y := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_add]
    omega
  have s1 := ks _ _ src
  rw [hi',Nat.mul_add,← Nat.mul_assoc (2^p.m) 3888 (t+D),← scale,Nat.mul_assoc] at exp
  have s2 := ks _ _ exp
  obtain ⟨b,hb⟩ := linX r 4 243
  obtain ⟨a,ha⟩ := linX k (4+p.m) (3^(5-p.q))
  change ∀ t, orbit (X (r+3888*t)) 4=orbit (X r) 4+b*t at hb
  change ∀ t, orbit (X (k+f*t)) (4+p.m)=orbit (X k) (4+p.m)+a*t at ha
  rw [hi,s1,hb,ha] at ev
  rw [hi',s2,hb,ha,Nat.mul_add,Nat.mul_add] at ev'
  have sl : b=a := Nat.eq_of_mul_eq_mul_right hD (by omega)
  rw [sl] at ev
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok p.q (List.mem_range.mpr (by omega)))
    p.m (List.mem_range.mpr (by omega))
  rw [if_pos ⟨hq,hm,rat⟩] at test
  have nope := List.all_eq_true.mp test p.c (List.mem_range.mpr (by omega))
  rw [if_pos ⟨hco,rem⟩] at nope
  exact of_decide_eq_true nope (Nat.add_right_cancel ev)

theorem noI (i : Nat) (phase : i%3888=1647) :
    ¬R370OddTernaryInverseActive.Cut i :=
  exclude i 1647 (by decide) phase (by decide +kernel)

theorem noD (w : Nat) (odd : w%2=1) :
    ¬R370OddTernaryInverseActive.Cut (1+8*3^13*w) := by
  apply exclude _ 1945 (by decide) _ (by decide +kernel)
  obtain ⟨u,rfl⟩ : ∃u, w=1+2*u := ⟨w/2,by omega⟩
  rw [show 1+8*3^13*(1+2*u)=1945+3888*(3280+6561*u) by
        change 1 + 12754584*(1+2*u)=_
        omega, Nat.add_mul_mod_self_left]

end O2Odd232

