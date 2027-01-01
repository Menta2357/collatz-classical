import ShadowBurdaRational13HistoricalNet
namespace ShadowBurdaRational13HistoricalCRTV2
open Phase85Unweighted ShadowBurdaRational13
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem rootOdd3 : entries.all (fun e => decide (e.root.d%3=1 ∨ e.root.d%3=2))=true := by decide +kernel
theorem uniform (e : Row) (em : e∈entries) (q r : Nat) (hq : 6≤q)
    (hr : r=19) :
    ∃ t₀ : Nat, t₀<2^(4*q+11) ∧ ∀ v : Nat,
      ∃ u w : Nat, 13*e.base.at (t₀+2^(4*q+11)*v)=4+16^q*u ∧
        13*w=4+3^q*u ∧ w%2048=r := by
  let F := (16:Nat)^q
  let M := (2:Nat)^(4*q+11)
  let C := 13*r-4
  have Cr : C+4=13*r := by simp [C,hr]
  have MF : M=F*2048 := by
    unfold M F
    rw [Nat.pow_add,Nat.pow_mul]
  have Fbig : 4<F := by
    have H := Nat.pow_le_pow_right (by decide : 0<16) (show 1≤q by omega)
    simp at H
    omega
  obtain ⟨u0,ul,uc⟩ := DyadicSelector.existsAffine 0 (3^q) C 11 (ShadowBurdaAdjacentEvenCRTV3.odd3 q)
  have ul' : u0<2048 := ul
  have U : (3^q*u0)%2048=C%2048 := by simpa using uc
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have odd := (of_decide_eq_true H.1.2).2.1
  have od : (13*e.base.d)%2=1 := by rw [Nat.mul_mod,odd]
  have lt0 : 4+F*u0<M := by
    have le := Nat.mul_le_mul_left F (show u0+1≤2048 by omega)
    rw [Nat.mul_add,Nat.mul_one,←MF] at le
    omega
  obtain ⟨t0,tl,tc⟩ := DyadicSelector.existsAffine (13*e.base.a) (13*e.base.d) (4+F*u0) (4*q+11) od
  refine ⟨t0,tl,?_⟩
  intro v
  let t:=t0+M*v
  let z:=13*e.base.at t
  let n:=z/M
  let u:=u0+2048*n
  have T : (13*e.base.at t0)%M=4+F*u0 := by
    unfold Prog.at
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact tc.trans (Nat.mod_eq_of_lt lt0)
  have Rem : z%M=4+F*u0 := by
    have ex : z=13*e.base.at t0+M*(13*e.base.d*v) := by
      simp only [z,t,Prog.at,Nat.mul_add,Nat.mul_assoc]
      ac_rfl
    rw [ex,Nat.add_mul_mod_self_left,T]
  have E : z=4+F*u := by
    have h := Nat.mod_add_div z M
    rw [Rem] at h
    change 4+F*u0+M*n=z at h
    rw [←h,MF]
    unfold u
    rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have B : (3^q*u)%2048=C%2048 := by
    unfold u
    rw [Nat.mul_add,show 3^q*(2048*n)=2048*(3^q*n) by ac_rfl,Nat.add_mul_mod_self_left,U]
  have P : (16:Nat)^q%13=3^q%13 := by
    rw [Nat.pow_mod 16,Nat.pow_mod 3]
  have div13 : (4+3^q*u)%13=0 := by
    have eq := congrArg (fun x : Nat => x%13) E
    change (13*e.base.at t)%13=(4+16^q*u)%13 at eq
    rw [Nat.mul_mod] at eq
    simp at eq
    rw [Nat.add_mod,Nat.mul_mod,←P,←Nat.mul_mod,←Nat.add_mod]
    exact eq.symm
  let w:=(4+3^q*u)/13
  have W : 13*w=4+3^q*u := by
    have h := Nat.mod_add_div (4+3^q*u) 13
    rw [div13,Nat.zero_add] at h
    exact h
  have ww : (13*w)%2048=(13*r)%2048 := by
    rw [W,Nat.add_mod,B,←Nat.add_mod, Nat.add_comm,Cr]
  have rr : w%2048=r := by
    have rlt : r<2048 := by omega
    omega
  exact ⟨u,w,E,W,rr⟩


theorem uniqueRows : entries.all (fun e => entries.all (fun f => decide
    (e.phase≠f.phase ∨ (e.root.a=f.root.a ∧ e.root.d=f.root.d ∧
     e.base.a=f.base.a ∧ e.base.d=f.base.d ∧ 0<e.root.d))))=true := by decide +kernel

theorem notOld (e : Row) (em : e∈entries) (t q u w : Nat)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u)
    (W : w%2048=19) : ¬ShadowBurdaRational13NetV2.Guard (e.root.at t) := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,_,EE,RR,TT⟩
  have ep := congrArg (fun n : Nat => n%2048) eq
  change e.root.at t%2048=f.root.at s%2048 at ep
  rw [ShadowBurdaRational13NetV2.phase e em t,ShadowBurdaRational13NetV2.phase f fm s] at ep
  have F := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows e em) f fm)
  obtain ⟨A,D,B,C,pos⟩ := F.resolve_left (by omega)
  simp only [Prog.at] at eq
  rw [←A,←D] at eq
  have ts : t=s := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have ex : e.base.at t=f.base.at s := by simp [Prog.at,B,C,ts]
  rw [←ex] at EE
  have U : u%2=1 := by
    have H := congrArg (fun n : Nat => n%2) R
    change (13*w)%2=(4+3^q*u)%2 at H
    rw [Nat.add_mod,Nat.mul_mod (3^q),ShadowBurdaAdjacentEvenCRTV3.odd3 q] at H
    have wodd : w%2=1 := by omega
    omega
  by_cases hp : p>q
  · have pow : (16:Nat)^p=16^q*(16*16^(p-q-1)) := by
      rw [Nat.mul_comm 16,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
    rw [pow,Nat.mul_assoc] at EE
    have mul : 16^q*u=16^q*(16*16^(p-q-1)*v) := by omega
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) mul
    rw [Nat.mul_assoc] at eq
    omega
  by_cases hlt : p<q
  · have pow : (16:Nat)^q=16^p*(16*16^(q-p-1)) := by
      rw [Nat.mul_comm 16,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
    rw [pow,Nat.mul_assoc] at E
    have mul : 16^p*v=16^p*(16*16^(q-p-1)*u) := by omega
    have V := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) mul
    rw [V,show 3^p*(16*16^(q-p-1)*u)=16*(3^p*16^(q-p-1)*u) by ac_rfl] at RR
    omega
  have pq : p=q := by omega
  subst p
  have vu : v=u := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (by omega : 16^q*v=16^q*u)
  rw [vu] at RR
  omega

theorem families (e : Row) (em : e∈entries) (q : Nat) (hq : 34≤q) :
    ∃ t₀ : Nat, t₀<2^(4*q+11) ∧
      (∀ v : Nat, let i := e.root.at (t₀+2^(4*q+11)*v)
        i%3≠2 → i%54≠9 → ShadowBurdaRational13HistoricalNet.Guard i ∧
          ¬ShadowBurdaRational13NetV2.Guard i) ∧
      (∃ v : Nat, v<3 ∧ ShadowBurdaRational13HistoricalNet.Guard (e.root.at (t₀+2^(4*q+11)*v)) ∧
          ¬ShadowBurdaRational13NetV2.Guard (e.root.at (t₀+2^(4*q+11)*v))) := by
  obtain ⟨t0,lt,all⟩ := uniform e em q 19 (by omega) rfl
  have A : ∀ v : Nat, let i:=e.root.at (t0+2^(4*q+11)*v)
      i%3≠2 → i%54≠9 → ShadowBurdaRational13HistoricalNet.Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i := by
    intro v
    dsimp only
    intro h3 h54
    obtain ⟨u,w,E,W,rr⟩ := all v
    exact ⟨⟨h3,h54,e,em,_,q,u,w,rfl,hq,E,W⟩,notOld e em _ q u w E W rr⟩
  refine ⟨t0,lt,A,?_⟩
  let d:=e.root.d*2^(4*q+11)
  have od := of_decide_eq_true (List.all_eq_true.mp rootOdd3 e em)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases od with H|H <;> rcases ShadowBurdaAdjacentCRTV3.pow2mod (4*q+11) with J|J <;>
      rw [H,J] <;> decide
  obtain ⟨v,hv,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.root.at t0) d mod
  have E' : e.root.at (t0+2^(4*q+11)*v)%3=1 := by
    have ex : e.root.at (t0+2^(4*q+11)*v)=e.root.at t0+d*v := by
      simp [Prog.at,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨v,hv,A v (by omega) (by omega)⟩
end ShadowBurdaRational13HistoricalCRTV2
