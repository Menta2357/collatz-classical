import ShadowBurdaAdjacentEvenV2
namespace ShadowBurdaAdjacentEvenCRTV3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaAdjacentAdaptiveV3
open ShadowBurdaAdjacentEvenV2 (rows)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def bits : Nat → Nat
  | 16 => 4
  | 32 => 5
  | 64 => 6
  | 128 => 7
  | 256 => 8
  | 512 => 9
  | 1024 => 10
  | 2048 => 11
  | 4096 => 12
  | 8192 => 13
  | _ => 0
theorem rowOK : rows.all (fun r => decide (r.root.d=2^(bits r.root.d) ∧ r.root.a<r.root.d ∧ 2≤bits r.root.d))=true := by
  decide +kernel
theorem odd3 (h : Nat) : (3:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp

theorem uniform (e : Entry) (em : e∈entries) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈rows) (h : Nat) :
    ∃ t₀ : Nat, t₀<2^(2*h+1+bits r.root.d) ∧ ∀ w : Nat,
      ∃ b s : Nat, e.base.at (t₀+2^(2*h+1+bits r.root.d)*w)=2*(4^h*b) ∧
        3^h*b=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp rowOK r rm)
  let k := bits r.root.d
  let d := r.root.d
  let F := 2*4^h
  let M := (2:Nat)^(2*h+1+k)
  have D : d=2^k := ro.1
  have Mform : M=F*d := by
    unfold M F
    rw [D,Nat.pow_add,Nat.pow_succ,Nat.pow_mul]
    change (4^h*2)*2^k=(2*4^h)*2^k
    ac_rfl
  obtain ⟨b₀,blt,bc⟩ := DyadicSelector.existsAffine 0 (3^h) r.root.a k (odd3 h)
  have br : (3^h*b₀)%d=r.root.a := by
    have ar : r.root.a < 2^k := by rw [←D]; exact ro.2.1
    rw [D]
    simpa [Nat.zero_add,Nat.mod_eq_of_lt ar] using bc
  have blt' : b₀<d := by rw [D]; exact blt
  have od := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaAdjacentCRTV3.slope e em)
  have lt0 : F*b₀<M := by
    rw [Mform]
    exact Nat.mul_lt_mul_of_pos_left blt' (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  obtain ⟨t₀,lt,cong⟩ := DyadicSelector.existsAffine e.base.a e.base.d (F*b₀) (2*h+1+k) od
  refine ⟨t₀,lt,?_⟩
  intro w
  let t:=t₀+M*w
  let v:=e.base.at t/M
  let b:=b₀+d*v
  have C : (e.base.at t₀)%M=F*b₀ := cong.trans (Nat.mod_eq_of_lt lt0)
  have Rem : e.base.at t%M=F*b₀ := by
    have ex : e.base.at t=e.base.at t₀+M*(e.base.d*w) := by
      simp only [t,Prog.at,Nat.mul_add,Nat.mul_assoc]
      ac_rfl
    rw [ex,Nat.add_mul_mod_self_left,C]
  have E : e.base.at t=F*b := by
    have q := Nat.mod_add_div (e.base.at t) M
    rw [Rem] at q
    change F*b₀+M*v=e.base.at t at q
    rw [←q,Mform]
    unfold b
    rw [Nat.mul_add,Nat.mul_assoc] <;> ac_rfl
  have B : (3^h*b)%d=r.root.a := by
    unfold b
    rw [Nat.mul_add,show 3^h*(d*v)=d*(3^h*v) by ac_rfl,Nat.add_mul_mod_self_left,br]
  have s := ShadowBurdaGenericCheck.affineOfMod r.root (3^h*b) B
  exact ⟨b,_,by rw [E]; unfold F; ac_rfl,s⟩

theorem families (e : Entry) (em : e∈entries) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈rows)
    (h : Nat) (hh : 7≤h) :
    ∃ t₀ : Nat, t₀<2^(2*h+1+bits r.root.d) ∧
      (∀ w : Nat, let i := e.root.at (t₀+2^(2*h+1+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → ShadowBurdaAdjacentEvenV2.Guard i) ∧
      (∃ w : Nat, w<3 ∧ ShadowBurdaAdjacentEvenV2.Guard (e.root.at (t₀+2^(2*h+1+bits r.root.d)*w))) := by
  obtain ⟨t₀,lt,all⟩ := uniform e em r rm h
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2
  have A : ∀ w : Nat, let i := e.root.at (t₀+2^(2*h+1+bits r.root.d)*w)
      i%3≠2 → i%54≠9 → ShadowBurdaAdjacentEvenV2.Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨b,s,E,F⟩ := all w
    exact ⟨h3,h54,e,em,_,h,b,rfl,E,hh,r,rm,s,F⟩
  refine ⟨t₀,lt,A,?_⟩
  let d := 2048*2^(2*h+1+bits r.root.d)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod (2*h+1+bits r.root.d) with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.root.at t₀) d mod
  have E' : e.root.at (t₀+2^(2*h+1+bits r.root.d)*w)%3=1 := by
    have ex : e.root.at (t₀+2^(2*h+1+bits r.root.d)*w)=e.root.at t₀+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,A w (by omega) (by omega)⟩
end ShadowBurdaAdjacentEvenCRTV3
