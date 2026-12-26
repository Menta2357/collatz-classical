import ShadowBurdaAdjacentAdaptiveV3
import DyadicSelector
namespace ShadowBurdaAdjacentCRTV3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaAdjacentAdaptiveV3
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem pow3mod (h : Nat) : (3:Nat)^h%4=1 ∨ (3:Nat)^h%4=3 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with H|H <;> rw [H] <;> decide

theorem choose (h : Nat) :
    ∃ c : Nat, 0<c ∧ c<4 ∧ c%2=1 ∧ (3^h*c)%4=3 := by
  rcases pow3mod h with H|H
  · exact ⟨3,by decide,by decide,by decide,by rw [Nat.mul_mod,H]⟩
  · exact ⟨1,by decide,by decide,by decide,by simp [H]⟩

theorem slope : entries.all (fun e => decide (e.base.d%2=1))=true := by decide +kernel

theorem uniform (e : Entry) (em : e∈entries) (h : Nat) (_hh : 13≤h) :
    ∃ t₀ : Nat, t₀<2^(h+3) ∧ ∀ w : Nat,
      ∃ p c : Nat, e.base.at (t₀+2^(h+3)*w)+2=2*p+1 ∧ p+1=2^h*c ∧
        c%2=1 ∧ (3^h*c)%4=3 := by
  obtain ⟨c₀,pc,lc,oc,ph⟩ := choose h
  have od := of_decide_eq_true (List.all_eq_true.mp slope e em)
  let m := (2:Nat)^(h+3)
  let a := (2:Nat)^(h+1)
  have f : m=4*a := by
    unfold m a
    rw [show h+3=h+1+2 by omega,Nat.pow_add]; ac_rfl
  have al : a*c₀<m := by rw [f,Nat.mul_comm 4 a]; exact Nat.mul_lt_mul_of_pos_left lc (Nat.pow_pos (by decide))
  obtain ⟨t₀,lt,cong⟩ := DyadicSelector.existsAffine (e.base.a+3) e.base.d (a*c₀) (h+3) od
  refine ⟨t₀,lt,?_⟩
  intro w
  let t := t₀+m*w
  let v := (e.base.at t+3)/m
  have initial : (e.base.a+3+e.base.d*t₀)%m=a*c₀ := by
    exact cong.trans (Nat.mod_eq_of_lt al)
  have rem : (e.base.at t+3)%m=a*c₀ := by
    have H : e.base.at t+3=(e.base.a+3+e.base.d*t₀)+m*(e.base.d*w) := by
      simp only [t,Prog.at,Nat.mul_add,Nat.mul_assoc]
      ac_rfl
    rw [H,Nat.add_mul_mod_self_left,initial]
  have E : e.base.at t+3=a*(c₀+4*v) := by
    have D := Nat.mod_add_div (e.base.at t+3) m
    rw [rem] at D
    change a*c₀+m*v=e.base.at t+3 at D
    rw [←D,f,Nat.mul_add]
    ac_rfl
  let c := c₀+4*v
  have cp : 0<c := by unfold c; omega
  have C : c%2=1 := by unfold c; omega
  have M : (3^h*c)%4=3 := by
    unfold c
    rw [Nat.mul_add,show 3^h*(4*v)=4*(3^h*v) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  have pos : 0<2^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  let p:=2^h*c-1
  have P : p+1=2^h*c := by unfold p; omega
  have H : e.base.at t+3=2*(2^h*c) := by
    rw [E,show a=2^h*2 by unfold a; rw [Nat.pow_succ]]
    change 2^h*2*c=2*(2^h*c)
    ac_rfl
  exact ⟨p,c,by change e.base.at t+2=2*p+1; omega,P,C,M⟩

theorem pow2mod (h : Nat) : (2:Nat)^h%3=1 ∨ (2:Nat)^h%3=2 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with H|H <;> rw [H] <;> decide

theorem trit (A D : Nat) (hd : D%3=1 ∨ D%3=2) : ∃ w : Nat, w<3 ∧ (A+D*w)%3=1 := by
  have cases' : A%3=0 ∨ A%3=1 ∨ A%3=2 := by omega
  rcases cases' with A0|A1|A2
  · rcases hd with D1|D2
    · exact ⟨1,by decide,by rw [Nat.add_mod,Nat.mul_mod,A0,D1]⟩
    · exact ⟨2,by decide,by rw [Nat.add_mod,Nat.mul_mod,A0,D2]⟩
  · exact ⟨0,by decide,by simp [A1]⟩
  · rcases hd with D1|D2
    · exact ⟨2,by decide,by rw [Nat.add_mod,Nat.mul_mod,A2,D1]⟩
    · exact ⟨1,by decide,by rw [Nat.add_mod,Nat.mul_mod,A2,D2]⟩

theorem families (e : Entry) (em : e∈entries) (h : Nat) (hh : 13≤h) :
    ∃ t₀ : Nat, t₀<2^(h+3) ∧
      (∀ w : Nat, let i := e.root.at (t₀+2^(h+3)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (e.root.at (t₀+2^(h+3)*w))) := by
  obtain ⟨t₀,lt,all⟩ := uniform e em h hh
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2
  have A : ∀ w : Nat, let i := e.root.at (t₀+2^(h+3)*w)
      i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨p,c,E,P,C,M⟩ := all w
    exact ⟨h3,h54,e,em,_,p,h,c,rfl,E,P,hh,C,M⟩
  refine ⟨t₀,lt,A,?_⟩
  let d := 2048*2^(h+3)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases pow2mod (h+3) with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := trit (e.root.at t₀) d mod
  have E' : e.root.at (t₀+2^(h+3)*w)%3=1 := by
    have ex : e.root.at (t₀+2^(h+3)*w)=e.root.at t₀+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,A w (by omega) (by omega)⟩

end ShadowBurdaAdjacentCRTV3
