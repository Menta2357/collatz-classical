import Lift37Q64
namespace NexoGap3Offset4HeightHP
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
theorem direct (v : Nat) : Converges (9*(238+256*v)+8) → Converges (9*(238+256*v)+5) := by
  have H := shift_meet ⟨2150,2304⟩ 8 ⟨2147,2304⟩ 8 (by decide +kernel) v
  dsimp [Prog.at] at H
  rw [show 9*(238+256*v)+8=2150+2304*v by omega,show 9*(238+256*v)+5=2147+2304*v by omega]
  exact H
theorem principal (v : Nat) : Converges (9*(14062+20736*v)+8) → Converges (9*(14062+20736*v)+5) := by
  have e : 14062+20736*v=238+256*(54+81*v) := by omega
  rw [e]
  exact direct _
theorem guarded (h m b c : Nat) (hh : 3≤h) (_hm : 0<m)
    (e : 2^(h+1)*m=3*b+1) (crt : (2^(h+1)*m)%2187=931)
    (terminal : (3^(h+1)*m)%4=3) (ec : 9*c+2=32*b) :
    c%256=46 ∧ c%81=49 ∧ (Converges (9*c+8) → Converges (9*c+5)) := by
  have hp : h+1=4+(h-3) := by omega
  have E : 2^(h+1)*m=16*(2^(h-3)*m) := by rw [hp,Nat.pow_add]; simp; ac_rfl
  have bmod : b%8=5 := by omega
  have cm : c%256=46 := by omega
  have cm81 : c%81=49 := by omega
  have bOdd : b%2=1 := by omega
  let q := (9*b+1)/2
  have eqQ : 9*b+1=2*q := by dsimp [q]; omega
  have e2 : q+1=2^h*(3*m) := by
    have e' : 2^(h+1)*m=2*(2^h*m) := by rw [Nat.pow_succ]; ac_rfl
    rw [show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
    omega
  have tr : (3^h*(3*m))%4=3 := by
    rw [←Nat.mul_assoc,←Nat.pow_succ]
    exact terminal
  have hg : ReverseAdaptiveQ64.Guard q := ⟨h,3*m,e2,Or.inl tr⟩
  have G : Offset4Macro.Guard (16*b+3) := Or.inr ⟨b,rfl,Or.inl ⟨q,eqQ,hg⟩⟩
  refine ⟨cm,cm81,?_⟩
  intro hc
  have cp : c%2=0 := by omega
  have P := (converges_shift (9*c+8) 1).mpr hc
  have L : orbit (9*c+8) 1=16*b+3 := by
    change (if (9*c+8)%2=1 then (3*(9*c+8)+1)/2 else (9*c+8)/2)=16*b+3
    rw [if_neg (by omega)]
    omega
  have R : orbit (9*c+5) 1=3*(16*b+3)-4 := by
    change (if (9*c+5)%2=1 then (3*(9*c+5)+1)/2 else (9*c+5)/2)=3*(16*b+3)-4
    rw [if_pos (by omega)]
    omega
  rw [L] at P
  apply (converges_shift (9*c+5) 1).mp
  rw [R]
  exact Offset4Macro.rule _ G P
theorem powResid (n : Nat) : ((2^1458)^n)%2187=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,show (2^1458)%2187=1 by decide +kernel]
theorem mulInverse (h : Nat) :
    (2^(h+1)*2^(1458-(h+1)%1458))%2187=1 := by
  have hr : (h+1)%1458<1458 := Nat.mod_lt _ (by decide)
  have he : h+1+(1458-(h+1)%1458)=1458*((h+1)/1458+1) := by
    have H := Nat.mod_add_div (h+1) 1458
    omega
  rw [←Nat.pow_add,he,Nat.pow_mul,powResid]
theorem odd3 (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem choose4 (p b : Fin 4) (hp : p.val%2=1) : ∃ d : Fin 4, (p.val*(b.val+2187*d.val))%4=3 := by
  let d : Fin 4 := ⟨(b.val+p.val)%4,Nat.mod_lt _ (by decide)⟩
  refine ⟨d,?_⟩
  change (p.val*(b.val+2187*((b.val+p.val)%4)))%4=3
  have H : p.val=1 ∨ p.val=3 := by omega
  rcases H with H|H <;> rw [H] <;> omega
theorem existsCRT (h : Nat) : ∃ m0 : Nat, 0<m0 ∧
    ∀ v : Nat, (2^(h+1)*(m0+8748*v))%2187=931 ∧
      (3^(h+1)*(m0+8748*v))%4=3 := by
  let b := 931*2^(1458-(h+1)%1458)
  have pb : 0<b := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have m : (2^(h+1)*b)%2187=931 := by
    dsimp [b]
    rw [show 2^(h+1)*(931*2^(1458-(h+1)%1458))=931*(2^(h+1)*2^(1458-(h+1)%1458)) by ac_rfl,
        Nat.mul_mod,mulInverse]
  have op := odd3 (h+1)
  have pp : (3^(h+1)%4)%2=1 := by omega
  obtain ⟨d,hd⟩ := choose4 ⟨3^(h+1)%4,Nat.mod_lt _ (by decide)⟩ ⟨b%4,Nat.mod_lt _ (by decide)⟩ pp
  let m0 := b+2187*d.val
  refine ⟨m0,by dsimp [m0]; omega,?_⟩
  intro v
  constructor
  · have E : 2^(h+1)*(m0+8748*v)=2^(h+1)*b+2187*(2^(h+1)*(d.val+4*v)) := by
      dsimp [m0]
      rw [show 8748=4*2187 by decide]
      simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [E,Nat.add_mod (2^(h+1)*b),m]
    have z : (2187*(2^(h+1)*(d.val+4*v)))%2187=0 := by simp
    rw [z]
  · have E : (m0+8748*v)%4=(b%4+2187*d.val)%4 := by dsimp [m0]; omega
    rw [Nat.mul_mod (3^(h+1)) (m0+8748*v),E]
    have hd' : (3^(h+1)%4*(b%4+2187*d.val))%4=3 := hd
    rw [Nat.mul_mod (3^(h+1)%4) (b%4+2187*d.val),Nat.mod_mod] at hd'
    exact hd'
theorem complete (h : Nat) (hh : 3≤h) : ∃ m0 : Nat, 0<m0 ∧
    ∀ v : Nat, ∃ b c : Nat, 2^(h+1)*(m0+8748*v)=3*b+1 ∧ 9*c+2=32*b ∧
     c%256=46 ∧ c%81=49 ∧ (Converges (9*c+8) → Converges (9*c+5)) := by
  obtain ⟨m0,hp,H⟩ := existsCRT h
  refine ⟨m0,hp,?_⟩
  intro v
  obtain ⟨crt,tr⟩ := H v
  let k := (2^(h+1)*(m0+8748*v))/2187
  let b := 310+729*k
  let c := 1102+2592*k
  have H0 := Nat.mod_add_div (2^(h+1)*(m0+8748*v)) 2187
  rw [crt] at H0
  have e : 2^(h+1)*(m0+8748*v)=3*b+1 := by dsimp [b,k]; omega
  have ec : 9*c+2=32*b := by dsimp [c,b]; omega
  exact ⟨b,c,e,ec,guarded h _ b c hh (by omega) e crt tr ec⟩
#print axioms complete
#print axioms principal
#print axioms guarded
#print axioms existsCRT
end NexoGap3Offset4HeightHP
