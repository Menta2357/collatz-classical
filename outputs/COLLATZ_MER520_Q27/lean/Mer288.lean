import K2Mer285

namespace Mer288
open Mer273 (I J high q q0)
open Mer273.Rest (F row win)
open TerrasClock (orbit oddCount)
open CollatzCharacterBridge.CoberturaInverted (X Transfer)
open CentralBridge (LiveNow)
open P53Balance (NewDown)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

/-- x is the small orbit input. b is a proposed preimage in the t coordinate. -/
structure Cell where
  x : Nat
  k : Nat
  e : Nat
  b : Nat

def cells : List Cell := [
  ⟨126,9,1,175⟩, ⟨411,9,0,316⟩, ⟨438,9,1,103⟩, ⟨194,10,1,947⟩,
  ⟨539,10,0,956⟩, ⟨747,10,0,908⟩, ⟨766,10,1,303⟩, ⟨822,10,1,999⟩,
  ⟨823,10,0,536⟩, ⟨281,11,0,1626⟩, ⟨283,11,0,700⟩, ⟨510,11,1,47⟩,
  ⟨770,11,1,499⟩, ⟨939,11,0,76⟩, ⟨962,11,1,1715⟩, ⟨1003,11,0,1164⟩,
  ⟨1015,11,0,1752⟩, ⟨1078,11,1,1255⟩, ⟨1079,11,0,792⟩, ⟨1267,11,0,1812⟩,
  ⟨1494,11,1,1159⟩, ⟨2015,11,0,1600⟩, ⟨258,12,1,4083⟩, ⟨562,12,1,2595⟩,
  ⟨566,12,1,743⟩, ⟨567,12,0,280⟩, ⟨665,12,0,4058⟩, ⟨793,12,0,2138⟩,
  ⟨795,12,0,1212⟩, ⟨1451,12,0,588⟩, ⟨1878,12,1,3591⟩, ⟨2006,12,1,1671⟩,
  ⟨2143,12,0,3776⟩, ⟨2311,12,0,3816⟩, ⟨2534,12,1,2967⟩, ⟨2539,12,0,652⟩,
  ⟨2665,12,0,3754⟩, ⟨3070,12,1,559⟩, ⟨3522,12,1,179⟩, ⟨3551,12,0,3136⟩,
  ⟨3575,12,0,216⟩, ⟨3699,12,0,148⟩, ⟨3827,12,0,2324⟩]

def width (a : Cell) : Nat := min 10 (min a.k (row (a.b%64)).k)

def good (a : Cell) : Bool :=
  let x := a.x
  let k := a.k
  let e := a.e
  let b := a.b
  decide (6 ≤ k ∧ k ≤ 12 ∧ x < 2^k ∧ b < 2^k ∧
    (3487+2769*b)%2^k = x ∧ b%64 ≠ 31 ∧ b%64 ≠ 22 ∧
    x%2^(e+1) = 2^e ∧ e+1 ≤ k ∧ orbit x k = orbit (F x) k ∧
    oddCount x k = oddCount (F x) k + 2 ∧
    orbit (F x) (e+1)%2^(k-(e+1)) ≠ 0 ∧
    x%2^(width a) ≠ (row (b%64)).good%2^(width a))

theorem verified : cells.all good = true := by decide +kernel

def expand (a : Cell) : List Nat :=
  (List.range (2^(12-a.k))).map fun i => a.b + 2^a.k*i

def codes : List Nat := cells.flatMap expand

theorem size : cells.length = 43 ∧ codes.length = 95 ∧ codes.Nodup ∧
    codes.all (fun b => decide (b < 4096)) = true := by decide +kernel

def Selected (t : Nat) : Prop := t%4096 ∈ codes

instance (t : Nat) : Decidable (Selected t) :=
  inferInstanceAs (Decidable (t%4096 ∈ codes))

/-- The extra bit is needed to recognize the union itself. -/
theorem need12 : 2595%2048 = 547%2048 ∧ 2595 ∈ codes ∧ 547 ∉ codes := by
  decide +kernel

/-- At nine bits the old winning prefix 35 cannot be excluded. -/
theorem need10 :
    (562:Nat)%512 = (row 35).good%512 ∧ 562%1024 ≠ (row 35).good%1024 ∧
    2595%64 = 35 ∧ (3487+2769*2595)%4096 = 562 := by decide +kernel

private theorem spec {a : Cell} (mem : a ∈ cells) :
    6 ≤ a.k ∧ a.k ≤ 12 ∧ a.x < 2^a.k ∧ a.b < 2^a.k ∧
    (3487+2769*a.b)%2^a.k = a.x ∧ a.b%64 ≠ 31 ∧ a.b%64 ≠ 22 ∧
    a.x%2^(a.e+1) = 2^a.e ∧ a.e+1 ≤ a.k ∧ orbit a.x a.k = orbit (F a.x) a.k ∧
    oddCount a.x a.k = oddCount (F a.x) a.k + 2 ∧
    orbit (F a.x) (a.e+1)%2^(a.k-(a.e+1)) ≠ 0 ∧
    a.x%2^(width a) ≠ (row (a.b%64)).good%2^(width a) := by
  have v := List.all_eq_true.mp verified a mem
  simp only [good, decide_eq_true_eq] at v
  exact v

theorem lifted {a : Cell} (mem : a ∈ cells) (t : Nat) :
    t%4096 ∈ expand a ↔ t%2^a.k = a.b := by
  obtain ⟨_,hi,_,lt,_⟩ := spec mem
  have dv : 2^a.k ∣ 4096 := Nat.pow_dvd_pow 2 hi
  have rem := Nat.mod_mod_of_dvd t dv
  unfold expand
  rw [List.mem_map]
  constructor
  · rintro ⟨i,_,e⟩
    rw [←rem,←e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  · intro h
    refine ⟨(t%4096)/2^a.k,List.mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<2)),←Nat.pow_add,
          Nat.sub_add_cancel hi]
      exact Nat.mod_lt _ (by decide)
    · rw [←h,←rem]
      exact Nat.mod_add_div _ _

theorem qPrefix {a : Cell} (mem : a ∈ cells) (t : Nat) :
    t%2^a.k = a.b ↔ q t%2^a.k = a.x := by
  obtain ⟨_,hi,_,lt,eq,_⟩ := spec mem
  have z : Nat.ModEq 4096 q0 3487 := by decide +kernel
  have d : Nat.ModEq 4096 (3^292) 2769 := by decide +kernel
  have qb : q a.b%2^a.k = a.x := by
    have dv : 2^a.k ∣ 4096 := Nat.pow_dvd_pow 2 hi
    exact Eq.trans (show q a.b%2^a.k=(3487+2769*a.b)%2^a.k from
      (z.add (d.mul_right a.b)).of_dvd dv) eq
  rw [←qb]
  constructor
  · intro e
    have tr : Nat.ModEq (2^a.k) t a.b := e.trans (Nat.mod_eq_of_lt lt).symm
    exact (Nat.ModEq.refl q0).add (tr.mul_left (3^292))
  · intro e
    have co : Nat.Coprime (2^a.k) (3^292) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have tr : Nat.ModEq (2^a.k) t a.b :=
      Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' q0 e)
    exact (show t%2^a.k=a.b%2^a.k from tr).trans (Nat.mod_eq_of_lt lt)

theorem exactCodes (t : Nat) :
    Selected t ↔ ∃ a ∈ cells, q t%2^a.k = a.x := by
  unfold Selected codes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a,ma,e⟩
    exact ⟨a,ma,(qPrefix ma t).mp ((lifted ma t).mp e)⟩
  · rintro ⟨a,ma,e⟩
    exact ⟨a,ma,(lifted ma t).mpr ((qPrefix ma t).mpr e)⟩

private theorem winForm {r : Nat} (hr : r<64) (ne : r≠31) (s : Nat) :
    ∃ v, q (win r s) = (row r).good+2^(row r).k*v := by
  have data := Mer273.Rest.spec hr ne
  simp only [Mer273.Rest.ok,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨_,_,_,_,_,lt,_,_,ph,lo,hi,_⟩ := data
  have small := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0<2) hi)
  obtain ⟨_,v,_,form⟩ := Mer273.Rest.realize small lo hr ph s
  exact ⟨v,form⟩

private theorem truncate {n y k l : Nat} (e : n%2^k=y) (le : l≤k) :
    n%2^l = y%2^l := by
  rw [←e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]

private theorem offWin {a : Cell} {t : Nat} (mem : a ∈ cells)
    (eq : t%2^a.k = a.b) : ¬K2Mer285.Wins (I (high t)) := by
  obtain ⟨lo,_,_,_,_,_,_,_,_,_,_,_,sep⟩ := spec mem
  rintro ⟨r,s,hr,ne,hit⟩
  have same := Mer272R.distinct (show Mer272R.A t = Mer272R.A (win r s) from hit)
  have old : t%64=r := same.symm ▸ (K2Mer285.gainWin hr ne s).1
  have res : t%64=a.b%64 := truncate (l := 6) eq lo
  have er : r=a.b%64 := old.symm.trans res
  obtain ⟨v,form⟩ := winForm hr ne s
  rw [←same,er] at form
  have le : width a ≤ (row (a.b%64)).k :=
    Nat.le_trans (min_le_right _ _) (min_le_right _ _)
  have lk : width a ≤ a.k := Nat.le_trans (min_le_right _ _) (min_le_left _ _)
  apply sep
  rw [←truncate ((qPrefix mem t).mp eq) lk,form]
  obtain ⟨u,eu⟩ := Nat.pow_dvd_pow 2 le
  rw [eu,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem offAux {a : Cell} {t : Nat} (mem : a ∈ cells)
    (eq : t%2^a.k = a.b) : ¬Mer283.Added (I (high t)) := by
  obtain ⟨lo,_,_,_,_,_,diff,_⟩ := spec mem
  rintro ⟨u,dom,hit⟩
  have same := Mer272R.distinct (show Mer272R.A t = Mer272R.A u from hit)
  have ph : t%2048=1494 := same.symm ▸ Mer272R.phase dom
  have res : t%64=a.b%64 := truncate (l := 6) eq lo
  apply diff
  rw [←res,←Nat.mod_mod_of_dvd t (by decide : 64 ∣ 2048),ph]

def Ready (t k : Nat) : Prop :=
  (LiveNow (I (high t)) ∧ ¬K2Mer285.Updated (I (high t))) ∧
  (LiveNow (J (high t)) ∧ ¬K2Mer285.Updated (J (high t))) ∧
  NewDown (I (high t)) (J (high t)) ∧
  orbit (X (I (high t))) (399+k) = orbit (X (J (high t))) (849+k) ∧
  (Transfer (J (high t)) → Transfer (I (high t)))

theorem admission {a : Cell} {t : Nat} (mem : a ∈ cells) (eq : t%2^a.k = a.b) :
    Ready t a.k := by
  obtain ⟨lo,hi,lt,_,_,ne,_,ve,ge,base,gap,rem,_⟩ := spec mem
  have res : t%64=a.b%64 := truncate (l := 6) eq lo
  have qx := (qPrefix mem t).mp eq
  have small : a.x < q t := by
    have sm : a.x < 4096 := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0<2) hi)
    exact Nat.lt_of_lt_of_le (Nat.lt_trans sm (by decide +kernel : 4096<q0))
      (Nat.le_add_right q0 _)
  have pos : 0 < q t / 2^a.k := by
    by_contra hn
    have z : q t / 2^a.k = 0 := Nat.eq_zero_of_not_pos hn
    have line := Nat.mod_add_div (q t) (2^a.k)
    rw [qx,z,Nat.mul_zero,Nat.add_zero] at line
    exact (Nat.ne_of_lt small) line
  have form : q t=a.x+2^a.k*(q t/2^a.k) := by
    rw [←qx]
    exact (Nat.mod_add_div _ _).symm
  obtain ⟨old,meet,pay⟩ := Mer273.Rest.leaf (fun h => ne (res.symm.trans h))
    form pos ve ge (Nat.le_refl _) base gap rem
  refine ⟨⟨old.1.1,?_⟩,K2Mer285.retained _,old.2.2,meet,pay⟩
  rintro (p|h|w)
  · exact old.1.2 p
  · exact offAux mem eq h
  · exact offWin mem eq w

theorem progression {a : Cell} (mem : a ∈ cells) (s : Nat) :
    Ready (a.b+2^a.k*s) a.k := by
  apply admission mem
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (spec mem).2.2.2.1]

theorem selected {t : Nat} (h : Selected t) :
    ∃ a ∈ cells, q t%2^a.k = a.x ∧ Ready t a.k := by
  obtain ⟨a,ma,e⟩ := (exactCodes t).mp h
  exact ⟨a,ma,e,admission ma ((qPrefix ma t).mpr e)⟩

/-- A direct interface for an external checker. No change of the active mask. -/
theorem ready {t : Nat} (h : Selected t) :
    (LiveNow (I (high t)) ∧ ¬K2Mer285.Updated (I (high t))) ∧
    (LiveNow (J (high t)) ∧ ¬K2Mer285.Updated (J (high t))) ∧
    NewDown (I (high t)) (J (high t)) ∧
    (Transfer (J (high t)) → Transfer (I (high t))) := by
  obtain ⟨_,_,_,l,r,d,_,p⟩ := selected h
  exact ⟨l,r,d,p⟩

theorem witness (s : Nat) : Ready (175+512*s) 9 :=
  progression (a := ⟨126,9,1,175⟩) (by exact List.Mem.head _) s

theorem mutations :
    good ⟨126,9,1,175⟩ = true ∧
    good ⟨127,9,1,175⟩ = false ∧ good ⟨126,9,0,175⟩ = false ∧
    good ⟨126,9,1,174⟩ = false ∧ good ⟨126,8,1,175⟩ = false ∧
    (¬(175::codes).Nodup) := by decide +kernel

end Mer288
