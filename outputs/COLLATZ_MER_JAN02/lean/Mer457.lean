import Mer456
import Mer454

namespace Mer457
open Mer447 Mer449 Mer453 Mer454 Mer455 Mer456

def item (w : Word) : Item := ((readWord w).A%6561,(readWord w).last)
def raw (l : Mer452.Labels) (w : Word) :=
  Mer452.table l (item w).1 (item w).2

theorem lastSum (F0 F1 t : Nat) :
    packedSum F0 F1 ((words (t+1)).map item) =
      finalSum B 8 t false*F0 + finalSum B 8 t true*F1 := by
  let f := fun w => B^(item w).1 * arm F0 F1 (item w).2
  have split : packedSum F0 F1 ((words (t+1)).map item) = total (t+1) f := by
    simp only [packedSum,total,List.map_map,Function.comp_def,f]
  rw [split,splitWord t 1]
  have term (w : Word) : total 1 (fun v => f (w++v)) =
      B^e 8 (w++[false])*F0 + B^e 8 (w++[true])*F1 := by
    have last (d : Bool) : (readWord (w++[d])).last=d := by
      simp [readWord,List.foldl_append,push]
    simp [total,words,f,item,last,arm,e]
  have aux (ws : List Word) :
      (ws.map (fun w => total 1 (fun v => f (w++v)))).sum =
        (ws.map (fun w => B^e 8 (w++[false]))).sum*F0 +
        (ws.map (fun w => B^e 8 (w++[true]))).sum*F1 := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.map_cons,List.sum_cons,term w,ih,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons,Nat.add_mul,Nat.add_mul]
      ac_rfl
  exact aux (words t)

theorem prices {D F0 F1 : Nat} {l : Mer452.Labels} (hl : Aligned D F0 F1 l)
    (wide : 6560≤D) (t : Nat) (len : t+1≤48) :
    total (t+1) (raw l) =
      (finalSum B 8 t false*F0 + finalSum B 8 t true*F1)/B^D%B := by
  rw [← lastSum]
  have valid (x : Item) (hx : x ∈ (words (t+1)).map item) : x.1≤D := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<6561))) wide
  have count : ((words (t+1)).map item).length≤2^48 := by
    rw [List.length_map,size]
    exact Nat.pow_le_pow_right (by decide) len
  rw [digit hl _ valid count]
  simp only [priceSum,total,List.map_map,Function.comp_def,raw]
  rfl

def few (n : Nat) := total n (fun w => if (readWord w).q<8 then 1 else 0)

theorem surcharge (l : Mer452.Labels) (n : Nat) :
    (alphabet (cost (Mer452.table l)) n).sum ≤ total n (raw l) + 3072*few n := by
  unfold alphabet few total
  generalize words n = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h : cost (Mer452.table l) w ≤ raw l w + 3072*(if (readWord w).q<8 then 1 else 0) := by
      unfold cost raw item
      dsimp only
      split <;> omega
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

def central (F0 F1 : Nat) := (U0 B*F0+U1 B*F1)/B^6560%B

theorem joint {F0 F1 : Nat} (good : Good 6561 F0 F1) :
    ∃ l : Mer452.Labels, Aligned 6560 F0 F1 l ∧
      total 48 (raw l) = central F0 F1 ∧
      (alphabet (cost (Mer452.table l)) 48).sum ≤ central F0 F1 + 3072*few 48 := by
  obtain ⟨l,hl⟩ := labels (D:=6560) good
  have eq := prices hl (Nat.le_refl _) 47 (by decide)
  obtain ⟨h0,h1⟩ := byBit (B:=B) (by decide)
  rw [h0,h1] at eq
  refine ⟨l,hl,eq,?_⟩
  exact Nat.le_trans (surcharge l 48) (Nat.le_of_eq (congrArg (fun x => x+3072*few 48) eq))

end Mer457
