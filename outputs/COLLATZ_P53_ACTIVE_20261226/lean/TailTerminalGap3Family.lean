import TailTerminalGap3Paid
namespace TailTerminalGap3Family
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailTerminalNormalize (src dst)
open TailTerminalPaidActual8 (root S)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem odd3 (h : Nat) : (3:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp
theorem family (h k : Nat) : ∃ v, v<2^(2*h+(2*k+13)) ∧ ∀ t outer,
    Slack 1024 outer (root.at (v+2^(2*h+(2*k+13))*t)) → Get outer →
    Transfer (root.at (v+2^(2*h+(2*k+13))*t)) := by
  let H := 4^h
  let T := 2^(2*k+3)
  let P := 2^(2*k+13)
  let M := 2^(2*h+(2*k+13))
  have TF : T=8*4^k := by
    unfold T
    rw [Nat.pow_add,Nat.pow_mul]
    change 4^k*8=8*4^k
    ac_rfl
  have PF : P=T*1024 := by
    unfold P T
    rw [show 2*k+13=(2*k+3)+10 by omega,Nat.pow_add]
  have MF : M=H*P := by
    unfold M H P
    rw [Nat.pow_add,Nat.pow_mul]
  have Tpos : 1<T := by
    rw [TF]
    have n : 0<(4:Nat)^k := Nat.pow_pos (by decide)
    omega
  obtain ⟨s,hs,eqs⟩ := DyadicSelector.existsAffine 0 (3^(k+1)) 1022 10 (odd3 (k+1))
  have E : (3^(k+1)*s)%1024=1022 := by simpa using eqs
  have B : 1+T*s<P := by
    have q := Nat.mul_le_mul_left T (show s+1≤1024 by omega)
    rw [Nat.mul_add,Nat.mul_one,←PF] at q
    omega
  obtain ⟨a,ha,eqa⟩ := DyadicSelector.existsAffine 0 (3^(h+1)) (1+T*s) (2*k+13) (odd3 (h+1))
  have Ea : (3^(h+1)*a)%P=1+T*s := by
    simpa [P,Nat.mod_eq_of_lt B] using eqa
  have apos : 0<a := by
    apply Classical.byContradiction
    intro N
    have az : a=0 := by omega
    rw [az,Nat.mul_zero,Nat.zero_mod] at Ea
    omega
  have Hpos : 0<H := Nat.pow_pos (by decide)
  have wlt : H*a<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left ha Hpos
  obtain ⟨v,hv,eqv⟩ := DyadicSelector.existsAffine 50194 59049 (H*a) (2*h+(2*k+13)) (by decide)
  refine ⟨v,hv,?_⟩
  intro t outer slack get
  let z := v+M*t
  let g := 50194+59049*z
  have mod : g%M=H*a := by
    unfold g z M
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 59049*(2^(2*h+(2*k+13))*t)=(59049*t)*2^(2*h+(2*k+13)) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eqv.trans (Nat.mod_eq_of_lt wlt)
  let c := g/M
  let e := a+P*c
  have eg : g=H*e := by
    have q := Nat.mod_add_div g M
    rw [mod] at q
    unfold e
    rw [Nat.mul_add,←Nat.mul_assoc,←MF]
    exact q.symm
  have ep : (3^(h+1)*e)%P=1+T*s := by
    unfold e
    rw [Nat.mul_add,show 3^(h+1)*(P*c)=P*(3^(h+1)*c) by ac_rfl,Nat.add_mul_mod_self_left]
    exact Ea
  let l := (3^(h+1)*e)/P
  let D := s+1024*l
  have ED : 3^(h+1)*e=1+T*D := by
    have q := Nat.mod_add_div (3^(h+1)*e) P
    rw [ep] at q
    calc
      3^(h+1)*e = 1+T*s+P*l := q.symm
      _ = 1+T*D := by
        unfold D
        rw [PF,show T*(s+1024*l)=T*s+T*(1024*l) by exact Nat.mul_add _ _ _]
        ac_rfl
  have hx : (1+3^(k+1)*D)%1024=1023 := by
    unfold D
    rw [Nat.mul_add,show 3^(k+1)*(1024*l)=1024*(3^(k+1)*l) by ac_rfl,←Nat.add_assoc,Nat.add_mul_mod_self_left]
    rw [Nat.add_mod,E]
  let d := 2*e
  let w := 4^k*D
  have hd : 0<d := by unfold d e; omega
  have es : S.at z=src h d := by
    dsimp [S,Prog.at,src]
    have xeq : 401554+472392*z=2+8*g := by unfold g; omega
    rw [xeq,eg]
    unfold H d
    rw [show 4*(4^h*(2*e))=8*(4^h*e) by
      change 4*(4^h*(2*e))=(4*2)*(4^h*e)
      ac_rfl]
  have ea : dst h d=TailTerminalGap3Paid.A.at w := by
    dsimp [dst,d,TailTerminalGap3Paid.A,Prog.at,w]
    rw [show 3^(h+1)*(2*e)=2*(3^(h+1)*e) by ac_rfl,ED,TF]
    rw [Nat.mul_add,Nat.mul_one,show 2*(8*4^k*D)=16*(4^k*D) by
      change 2*(8*4^k*D)=(2*8)*(4^k*D)
      ac_rfl]
    omega
  exact TailTerminalGap3Paid.actual z h d w k D outer hd es ea rfl hx slack get
#print axioms family
end TailTerminalGap3Family
