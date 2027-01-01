import ShadowBurdaDyadicEvenReturn
namespace ShadowBurdaDyadicEvenReturnFreshV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 600000
private theorem valuationLower (h k b d : Nat) (lt : h<k) (B : b%4≠0)
    (E : 4^h*b=4^k*d) : False := by
  have P : (4:Nat)^k=4^h*(4*4^(k-h-1)) := by
    rw [Nat.mul_comm 4,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [P,Nat.mul_assoc] at E
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4)) E
  rw [Nat.mul_assoc] at G
  omega
theorem unique4 (h k b d : Nat) (B : b%4≠0) (D : d%4≠0)
    (E : 4^h*b=4^k*d) : h=k ∧ b=d := by
  have hk : h=k := by
    rcases Nat.lt_trichotomy h k with lt|eq|gt
    · exact (valuationLower h k b d lt B E).elim
    · exact eq
    · exact (valuationLower k h d b gt D E.symm).elim
  rw [←hk] at E
  exact ⟨hk,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4)) E⟩
theorem rowOK : ShadowBurdaAdjacentEvenV2.rows.all (fun r => decide
    (r.root.d∣8192 ∧ 4∣r.root.d ∧ r.root.a<r.root.d ∧ r.root.a%4≠0 ∧ 8190%r.root.d≠r.root.a))=true := by
  decide +kernel
theorem outside (u v k d : Nat) (hh : 11≤k) (E : u=4*v+2) (F : v+1=2^k*d) :
    ∀ r : ShadowBurdaGroup1Minus1.PairRow, r∈ShadowBurdaAdjacentEvenV2.rows → ∀ s : Nat, u≠r.root.at s := by
  have P : (2:Nat)^k=2048*2^(k-11) := by
    calc
      2^k=2^(11+(k-11)) := by congr 1; omega
      _=2048*2^(k-11) := by rw [Nat.pow_add]
  have S : u+2=8192*(2^(k-11)*d) := by
    rw [P,Nat.mul_assoc] at F
    omega
  let z:=2^(k-11)*d
  have zp : 0<z := by omega
  have U : u=8190+8192*(z-1) := by omega
  have M : u%8192=8190 := by rw [U,Nat.add_mul_mod_self_left]
  intro r rm s A
  obtain ⟨D,D4,al,br,ne⟩ := of_decide_eq_true (List.all_eq_true.mp rowOK r rm)
  have L := Nat.mod_mod_of_dvd u D
  rw [M] at L
  rw [A] at L
  unfold Prog.at at L
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt al] at L
  exact ne L
end ShadowBurdaDyadicEvenReturnFreshV2
