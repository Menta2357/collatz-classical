import GapSixPortableCore
namespace NexoGapSixPortable
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
theorem linear_residue (w v : Nat) (q : 1099511627776*w=531441*v+1980482) :
    w%531441=318791 := by
  have z : w+176153*1980482+531441*(176153*v)=531441*(364447364369*w) := by omega
  have m := congrArg (fun x : Nat => x%531441) z
  change (w+176153*1980482+531441*(176153*v))%531441 =
    (531441*(364447364369*w))%531441 at m
  rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right, Nat.add_mod] at m
  have cm : (176153*1980482)%531441=212650 := by decide
  rw [cm] at m
  have hw := Nat.mod_lt w (by decide : 0<531441)
  clear q z
  omega

theorem suffix_crt_linear (a d : Nat) (ha : a%3=2) (hd : d%65536=0)
    (eq : 50331648*d+2097152=531441*a+6975716) : ∃ t, d=DP t := by
  let w := d/65536
  let v := a/3
  have dw : d=65536*w := by unfold w; omega
  have av : a=3*v+2 := by unfold v; omega
  have q : 1099511627776*w=531441*v+1980482 := by
    rw [dw,av] at eq
    clear ha hd
    omega
  have mz := linear_residue w v q
  refine ⟨w/531441,?_⟩
  have mm := Nat.mod_add_div w 531441
  rw [mz] at mm
  unfold DP
  clear eq q av ha hd
  omega

theorem suffix_eq (a b c e d : Nat)
    (h1 : 32*b=27*a+76) (h2 : 32*c=27*b+76)
    (h3 : 32*e=27*c+76) (h4 : 32*(48*d+2)=27*e+49) :
    50331648*d+2097152=531441*a+6975716 := by
  have h12 : 1024*c=729*a+4484 := by
    calc
      1024*c = 32*(32*c) := by rw [←Nat.mul_assoc]
      _ = 32*(27*b+76) := by rw [h2]
      _ = 27*(32*b)+2432 := by simp only [Nat.mul_add, ←Nat.mul_assoc] <;> rfl
      _ = 27*(27*a+76)+2432 := by rw [h1]
      _ = 729*a+4484 := by simp only [Nat.mul_add, ←Nat.mul_assoc, Nat.add_assoc] <;> rfl
  have h123 : 32768*e=19683*a+198892 := by
    calc
      32768*e = 1024*(32*e) := by rw [←Nat.mul_assoc]
      _ = 1024*(27*c+76) := by rw [h3]
      _ = 27*(1024*c)+77824 := by simp only [Nat.mul_add, ←Nat.mul_assoc] <;> rfl
      _ = 27*(729*a+4484)+77824 := by rw [h12]
      _ = 19683*a+198892 := by simp only [Nat.mul_add, ←Nat.mul_assoc,Nat.add_assoc] <;> rfl
  calc
    50331648*d+2097152 = 32768*(32*(48*d+2)) := by simp only [Nat.mul_add,←Nat.mul_assoc] <;> rfl
    _ = 32768*(27*e+49) := by rw [h4]
    _ = 27*(32768*e)+1605632 := by simp only [Nat.mul_add,←Nat.mul_assoc] <;> rfl
    _ = 27*(19683*a+198892)+1605632 := by rw [h123]
    _ = 531441*a+6975716 := by simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] <;> rfl

theorem suffix_crt (a b c e d : Nat)
    (ha : a%3=2) (hd : d%65536=0)
    (h1 : 32*b=27*a+76) (h2 : 32*c=27*b+76)
    (h3 : 32*e=27*c+76) (h4 : 32*(48*d+2)=27*e+49) :
    ∃ t, d=DP t := by
  exact suffix_crt_linear a d ha hd (suffix_eq a b c e d h1 h2 h3 h4)

theorem one28 (a b : Nat) (ra : a%32=28) (h : 32*b=27*a+76) : Trail a b := by
  have ea : a=28+32*(a/32) := by omega
  have eb : b=26+27*(a/32) := by omega
  rw [ea,eb]
  exact Trail.step28 _ _ (Trail.stop _)

theorem one29 (a b : Nat) (ra : a%32=29) (h : 32*b=27*a+49) : Trail a b := by
  have ea : a=29+32*(a/32) := by omega
  have eb : b=26+27*(a/32) := by omega
  rw [ea,eb]
  exact Trail.step29 _ _ (Trail.stop _)

theorem suffix_budget (a d : Nat) (hp : 2≤d)
    (heq : 50331648*d+2097152=531441*a+6975716) : 15000*d ≤ 174*a := by
  have eq : 531441*a+4878564=50331648*d := by omega
  have mul : 531441*(15000*d)+174*4878564 ≤ 174*(50331648*d) := by
    clear heq eq
    omega
  rw [←eq,Nat.mul_add] at mul
  have hm := Nat.le_of_add_le_add_right mul
  have hm' : 531441*(15000*d) ≤ 531441*(174*a) := by
    simpa only [←Nat.mul_assoc, Nat.mul_comm 174 531441] using hm
  exact Nat.le_of_mul_le_mul_left hm' (by decide)

theorem dp_pos (t : Nat) : 2≤DP t := by unfold DP; omega

theorem arbitrary_prefix (s a b c e d org : Nat)
    (tr : Trail s a) (hs : s%3=2) (hd : d%65536=0)
    (h1 : 32*b=27*a+76) (h2 : 32*c=27*b+76)
    (h3 : 32*e=27*c+76) (h4 : 32*(48*d+2)=27*e+49)
    (ra : a%32=28) (rb : b%32=28) (rc : c%32=28) (re : e%32=29)
    (ho : 174*s ≤ org) :
    ∃ t, d=DP t ∧ 4096*rank (J t)<729*rank org ∧
        4096*rank (K t)<729*rank org ∧
        (P (J t) → P (K t) → C (s-6) → C s) := by
  obtain ⟨t,dt⟩ := suffix_crt a b c e d (trail_mod3 tr hs) hd h1 h2 h3 h4
  have heq := suffix_eq a b c e d h1 h2 h3 h4
  have hle := trail_le tr
  have hp : 2≤d := by rw [dt]; exact dp_pos t
  have hb' := suffix_budget a d hp heq
  have hbudget : 15000*DP t ≤ org := by
    rw [←dt]
    exact Nat.le_trans hb' (Nat.le_trans (Nat.mul_le_mul_left 174 hle) ho)
  refine ⟨t,dt,budgetJ t org hbudget,budgetK t org hbudget,?_⟩
  intro hj hk h
  have ta := one28 a b ra h1
  have tb := one28 b c rb h2
  have tc := one28 c e rc h3
  have te := one29 e (48*d+2) re h4
  have hA := (trail_sound tr).1.mp h
  have hB := (trail_sound ta).1.mp hA
  have hC := (trail_sound tb).1.mp hB
  have hE := (trail_sound tc).1.mp hC
  have hR := (trail_sound te).1.mp hE
  rw [dt] at hR
  have hR' := portable t hj hk hR
  rw [←dt] at hR'
  exact (trail_sound tr).2.mpr ((trail_sound ta).2.mpr ((trail_sound tb).2.mpr ((trail_sound tc).2.mpr ((trail_sound te).2.mpr hR'))))

#print axioms arbitrary_prefix
#print axioms portable
#print axioms suffix_crt
#print axioms budgetJ
#print axioms budgetK
end NexoGapSixPortable
