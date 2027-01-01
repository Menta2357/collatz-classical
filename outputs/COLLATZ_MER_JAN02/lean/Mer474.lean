import Mer473
namespace Mer474
open TerrasClock Mer449 Mer422

def Band (q w : Nat) := 3^q ≤ w ∧ w < 3^(q+1)

theorem locate {x k : Nat} (lo : 2^k≤x) (hi : x<2^(k+1)) :
    Band (oddCount x k) (orbit x k) := by
  rw [Nat.pow_succ] at hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<2^k from Nat.pow_pos (by decide))
    rw [exact_book,Nat.mul_comm (2^k)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lo) (Nat.le_add_right ..)
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    rw [exact_book,Nat.pow_succ]
    calc
      _ < 3^oddCount x k*x+2^k*3^oddCount x k := Nat.add_lt_add_left (Mer465.error x k) _
      _ = (x+2^k)*3^oddCount x k := by rw [Nat.add_mul,Nat.mul_comm x]
      _ ≤ (2^k*3)*3^oddCount x k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl

theorem unique {q p w : Nat} (a : Band q w) (b : Band p w) : q=p := by
  have le {s t : Nat} (h : Band s w) (g : Band t w) : s≤t := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt) h.1) g.2
  exact Nat.le_antisymm (le a b) (le b a)

theorem two {q w : Nat} (h : Band q w) :
    w=3^q+w%3^q ∨ w=2*3^q+w%3^q := by
  obtain ⟨lo,hi⟩ := h
  rw [Nat.pow_succ] at hi
  by_cases b : w<2*3^q
  · left
    have e : w%3^q=w-3^q := by
      rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (by omega : w-3^q<3^q)]
    omega
  · right
    have e : w%3^q=w-3^q-3^q := by
      rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_sub_mod (by omega : 3^q≤w-3^q),
        Nat.mod_eq_of_lt (by omega : w-3^q-3^q<3^q)]
    omega

theorem inject {x y k : Nat} (dest : orbit x k=orbit y k)
    (same : trace x k=trace y k) : x=y := by
  have h := physical x k
  rw [same,dest,physical y k] at h
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) (Nat.add_right_cancel h)).symm

theorem cancel (k q x y : Nat) :
    (2^k*x)%3^q=(2^k*y)%3^q ↔ x%3^q=y%3^q := by
  have odd : 3^q%2=1 := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.pow_succ]; omega
  have one (a b : Nat) (h : (2*a)%3^q=(2*b)%3^q) : a%3^q=b%3^q := by
    let d := (3^q+1)/2
    have eq (z : Nat) : (d*((2*z)%3^q))%3^q=z%3^q := by
      rw [Nat.mul_mod_mod,← Nat.mul_assoc,show d*2=3^q+1 by unfold d; omega,
        Nat.add_mul,Nat.one_mul,Nat.add_comm,Nat.add_mul_mod_self_left]
    rw [← eq a,h,eq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,Nat.mul_assoc]
    apply Iff.trans _ ih
    exact ⟨one _ _,fun h => by rw [Nat.mul_mod 2, h, ← Nat.mul_mod]⟩

def tag (k q r : Nat) (w : Mer447.Word) : Bool :=
  decide ((readWord w).q=q ∧ (readWord w).A%3^q=(2^k*r)%3^q)

def hist (k q r : Nat) := Mer447.total k (fun w => if tag k q r w then 1 else 0)

theorem label (x k q r : Nat) :
    tag k q r (trace x k)=true ↔ oddCount x k=q ∧ orbit x k%3^q=r%3^q := by
  simp only [tag,decide_eq_true_eq,(tracks x k).2.1,(tracks x k).2.2]
  apply and_congr_right
  intro h
  rw [← cancel k q (orbit x k) r,exact_book,h,Nat.add_comm,Nat.add_mul_mod_self_left]

def fiber (k y : Nat) := count (2^k) (fun j => decide (orbit (2^k+j) k=y))

theorem histogram (k q r : Nat) (hr : r<3^q) :
    hist k q r = fiber k (3^q+r) + fiber k (2*3^q+r) := by
  unfold hist fiber
  rw [← Mer451.transport k (2^k) 1 (by decide),asTotal,asTotal]
  simp only [Nat.one_mul,decide_eq_true_eq]
  suffices aux : ∀ N≤2^k, total N (fun j => if tag k q r (trace (2^k+j) k) then 1 else 0) =
      total N (fun j => if orbit (2^k+j) k=3^q+r then 1 else 0) +
      total N (fun j => if orbit (2^k+j) k=2*3^q+r then 1 else 0) from aux _ (Nat.le_refl _)
  intro N
  induction N with
  | zero => intro; rfl
  | succ j ih =>
    intro h
    rw [Mer422.succ,Mer422.succ,Mer422.succ,ih (by omega)]
    simp only [label,Nat.mod_eq_of_lt hr]
    have loc := locate (x:=2^k+j) (k:=k) (by omega) (by rw [Nat.pow_succ]; omega)
    have iff : oddCount (2^k+j) k=q ∧ orbit (2^k+j) k%3^q=r ↔
        orbit (2^k+j) k=3^q+r ∨ orbit (2^k+j) k=2*3^q+r := by
      constructor
      · rintro ⟨a,b⟩
        rw [a] at loc
        simpa only [b] using two loc
      · intro hit
        have b : Band q (orbit (2^k+j) k) := by unfold Band; rw [Nat.pow_succ]; omega
        refine ⟨unique loc b,?_⟩
        rcases hit with e|e
        · rw [e,Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
        · rw [e,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
    simp only [iff]
    split <;> split <;> split <;> omega

theorem multiplicity (k q w : Nat) (hw : Band q w) :
    fiber k w ≤ hist k q (w%3^q) := by
  rw [histogram k q _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  rcases two hw with h | h
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (fiber k) h)) (Nat.le_add_right ..)
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (fiber k) h)) (Nat.le_add_left ..)

end Mer474
