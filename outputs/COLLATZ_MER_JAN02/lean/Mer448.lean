import Mer447

namespace Mer448
open Mer447

def sums : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sums n f + f n

def phase (c : Word → Nat) (b : Nat) (w : Word) (r : Nat) :=
  (costs c 48 b (w.drop r)).sum

def majorant (c : Word → Nat) (b : Nat) (w : Word) :=
  47*3072 + sums 48 (phase c b w)

def bad (c : Word → Nat) (b : Nat) (w : Word) :=
  if 25*majorant c b w > 1536*(48*b+47) then 1 else 0

def over (c : Word → Nat) (b n : Nat) (w : Word) :=
  if sums n (phase c b w) > n*(61*b-1) then 1 else 0

theorem cover (c : Word → Nat) {b : Nat} (hb : 6698≤b) (w : Word) :
    bad c b w ≤ over c b 48 w := by
  unfold bad majorant over
  split <;> split <;> omega

theorem unionSum (n : Nat) (f g h : Word → Nat)
    (point : ∀ w, f w ≤ g w + h w) :
    total n f ≤ total n g + total n h := by
  unfold total
  generalize words n = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons]
    have := point w
    omega

theorem unionBound (c : Word → Nat) (b n : Nat) (hn : n≤48)
    (cap : ∀ w : Word, w.length=48 → c w≤3072)
    (avg : (alphabet c 48).sum≤60*2^48) :
    276520501248^b*total (48*b+47) (over c b n) ≤
      n*(276520161280^b*2^(48*b+47)) := by
  induction n with
  | zero =>
    have eq : over c b 0 = fun _ => 0 := by funext w; simp [over,sums]
    rw [eq,constTotal,Nat.mul_zero,Nat.mul_zero,Nat.zero_mul]
    exact Nat.le_refl _
  | succ n ih =>
    let g := fun w => if b*61 ≤ phase c b w n then 1 else 0
    have pt (w : Word) : over c b (n+1) w ≤ over c b n w + g w := by
      unfold over g
      rw [sums,Nat.succ_mul]
      split <;> split <;> split <;> omega
    have one : 276520501248^b*total (48*b+47) g ≤
        276520161280^b*2^(48*b+47) := concentration48 c b n (by omega) cap avg
    apply Nat.le_trans (Nat.mul_le_mul_left _ (unionSum _ _ _ _ pt))
    rw [Nat.mul_add,Nat.succ_mul n]
    exact Nat.add_le_add (ih (by omega)) one

theorem mono (n : Nat) (f g : Word → Nat) (h : ∀ w, f w ≤ g w) :
    total n f ≤ total n g := by
  have cmp := unionSum n f g (fun _ => 0) (fun w => by rw [Nat.add_zero]; exact h w)
  rw [constTotal,Nat.mul_zero,Nat.add_zero] at cmp
  exact cmp

theorem concentration (c : Word → Nat) (b : Nat) (hb : 6698≤b)
    (cap : ∀ w : Word, w.length=48 → c w≤3072)
    (avg : (alphabet c 48).sum≤60*2^48) :
    276520501248^b*total (48*b+47) (bad c b) ≤
      48*276520161280^b*2^(48*b+47) := by
  have cmp := mono (48*b+47) (bad c b) (over c b 48) (cover c hb)
  exact Nat.le_trans (Nat.mul_le_mul_left (276520501248^b) cmp)
    (Nat.le_trans (unionBound c b 48 (by decide) cap avg)
      (Nat.le_of_eq (Nat.mul_assoc 48 (276520161280^b) (2^(48*b+47))).symm))

theorem splitSum (n m : Nat) (f : Nat → Nat) :
    sums (n+m) f = sums n f + sums m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [sums]
  | succ m ih => rw [← Nat.add_assoc,sums,ih,sums,Nat.add_assoc]

theorem windows (c : Word → Nat) (b : Nat) (w : Word) :
    sums 48 (phase c b w) = sums (48*b) (fun i => c ((w.drop i).take 48)) := by
  induction b generalizing w with
  | zero =>
    have h : phase c 0 w = fun _ => 0 := by funext r; simp [phase,costs]
    rw [h,Nat.mul_zero]
    rfl
  | succ b ih =>
    have aux (n : Nat) : sums n (phase c (b+1) w) =
        sums n (fun i => c ((w.drop i).take 48)) + sums n (phase c b (w.drop 48)) := by
      induction n with
      | zero => rfl
      | succ n hn =>
        rw [sums,hn,sums,sums]
        simp only [phase,costs,List.sum_cons,List.drop_drop,Nat.add_comm n 48]
        omega
    rw [aux,ih,Nat.mul_succ,Nat.add_comm (48*b),splitSum]
    simp only [List.drop_drop]

end Mer448
