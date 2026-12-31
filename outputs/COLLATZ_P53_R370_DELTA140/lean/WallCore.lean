import K2Paid57
namespace Wall41
open TerrasClock CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

def check (b a : Nat) : List Nat → Nat → Nat → Bool
 | [], x, s => (b == x) && (a == s)
 | t::ts, x, s => (b%2 == t) && (a%2 == 0) &&
     check (shortcut b) (if b%2=1 then 3*(a/2) else a/2) ts x s

theorem sound (w : List Nat) (b a x s v : Nat) (ok : check b a w x s = true) :
    orbit (b+a*v) w.length = x+s*v := by
 induction w generalizing b a with
 | nil =>
   simp [check] at ok
   rw [ok.1,ok.2]
   rfl
 | cons t ts ih =>
   simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
   have ha : a*v = 2*((a/2)*v) := by
     rw [← Nat.mul_assoc, show 2*(a/2)=a by omega]
   have step : shortcut (b+a*v) = shortcut b + (if b%2=1 then 3*(a/2) else a/2)*v := by
     rw [ha]
     simp only [shortcut, Nat.mul_assoc]
     split <;> split <;> (try simp only [Nat.mul_assoc]) <;> omega
   rw [List.length_cons, Nat.add_comm ts.length, orbit_add]
   change orbit (shortcut (b+a*v)) ts.length = _
   rw [step]
   exact ih _ _ ok.2

theorem sync (p r x y s : Nat) (u w : List Nat)
    (hx : check (3*r+2) (3*p) u x s = true)
    (hy : check (27*r+20) (27*p) w y s = true)
    (len : u.length = w.length)
    (tail : check x s (if x%8=5 then [1,0,0] else [0,0,1]) (3*(x/8)+2) (3*(s/8)) = true ∧
            check y s (if y%8=5 then [1,0,0] else [0,0,1]) (3*(x/8)+2) (3*(s/8)) = true)
    (i : Nat) (hi : i%p=r) :
    orbit (X i) (u.length+3) = orbit (Y i) (u.length+3) := by
 have eq := Nat.mod_add_div i p
 rw [hi] at eq
 have ex : X i = 3*r+2+3*p*(i/p) := by unfold X; rw [Nat.mul_assoc]; omega
 have ey : Y i = 27*r+20+27*p*(i/p) := by unfold Y; rw [Nat.mul_assoc]; omega
 rw [ex,ey,orbit_add,orbit_add,sound _ _ _ _ _ _ hx,len,sound _ _ _ _ _ _ hy]
 have a := sound _ _ _ _ _ (i/p) tail.1
 have b := sound _ _ _ _ _ (i/p) tail.2
 split at a <;> split at b <;> exact a.trans b.symm

theorem pay (i h : Nat) (e : orbit (X i) h = orbit (Y i) h) : Transfer i := by
 intro c
 apply (converges_shift (Y i) h).mp
 rw [← e]
 exact (converges_shift (X i) h).mpr c
end Wall41
