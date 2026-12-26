import TailTerminalReverse8
namespace TailTerminalPaidActual8
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailTerminalNormalize (src dst)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem odd3 (h : Nat) : (3:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp
def root : Prog := ⟨501374,589824⟩
def S : Prog := ⟨401554,472392⟩
def Z : Prog := ⟨3613976,4251528⟩
theorem branch (v h d k outer : Nat) (hd : 0<d) (es : S.at v=src h d)
    (ea : dst h d=TailTerminalReverse8.A.at k)
    (slack : Slack 1024 outer (root.at v)) (get : Get outer) :
    Transfer (root.at v) := by
  have x := shift_meet (xp root) 13 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 13 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez,es] at y
  rw [es] at x
  have lo := Nat.mul_le_mul_right (2*root.at v+1)
    (show 1≤AutoRank.wt weights522 (root.at v) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have small : 2*src h d+1≤2*root.at v+1 := by
    rw [←es]; dsimp [S,root,Prog.at]; omega
  have le : 2*src h d+1≤newRank (root.at v) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans small lo
  have bound : 4096*1024*(2*src h d+1)<729*newRank outer :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) slack
  exact fun hc => y (TailTerminalReverse8.normalizedForward h d k outer hd ea bound get (x hc))

theorem family (h : Nat) : ∃ v, v<2^(2*h+11) ∧ ∀ u outer,
    Slack 1024 outer (root.at (v+2^(2*h+11)*u)) → Get outer →
    Transfer (root.at (v+2^(2*h+11)*u)) := by
  let H := 4^h
  let M := 2^(2*h+11)
  have f : M=H*2048 := by
    unfold M H
    rw [Nat.pow_add,Nat.pow_mul]
  obtain ⟨alpha,ha,E⟩ := DyadicSelector.existsAffine 0 (3^(h+1)) 2045 11 (odd3 (h+1))
  have E' : (3^(h+1)*alpha)%2048=2045 := by simpa using E
  have apos : 0<alpha := by
    apply Classical.byContradiction
    intro z
    have e : alpha=0 := by omega
    rw [e,Nat.mul_zero] at E'
    contradiction
  have Hpos : 0<H := Nat.pow_pos (by decide)
  have wlt : H*alpha<M := by rw [f]; exact Nat.mul_lt_mul_of_pos_left ha Hpos
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine 50194 59049 (H*alpha) (2*h+11) (by decide)
  refine ⟨v,hv,?_⟩
  intro u outer slack get
  let z := v+M*u
  let x := 50194+59049*z
  have mod : x%M=H*alpha := by
    unfold x z M
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 59049*(2^(2*h+11)*u)=(59049*u)*2^(2*h+11) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt wlt)
  let c := x/M
  let e := alpha+2048*c
  let d := 2*e
  have ex : x=H*e := by
    have q := Nat.mod_add_div x M
    rw [mod] at q
    unfold e
    rw [Nat.mul_add,←Nat.mul_assoc,←f]
    exact q.symm
  have hd : 0<d := by unfold d e; omega
  have es : S.at z=src h d := by
    dsimp [S,Prog.at,src]
    have xeq : 401554+472392*z=2+8*x := by unfold x; omega
    rw [xeq,ex]
    unfold H d
    rw [show 4*(4^h*(2*e))=8*(4^h*e) by
      change 4*(4^h*(2*e))=(4*2)*(4^h*e)
      ac_rfl]
  have ep : (3^(h+1)*e)%2048=2045 := by
    unfold e
    rw [Nat.mul_add,show 3^(h+1)*(2048*c)=2048*(3^(h+1)*c) by ac_rfl,Nat.add_mul_mod_self_left]
    exact E'
  let k := (3^(h+1)*e)/2048
  have ek : 3^(h+1)*e=2045+2048*k := by
    have q := Nat.mod_add_div (3^(h+1)*e) 2048
    rw [ep] at q
    exact q.symm
  have ea : dst h d=TailTerminalReverse8.A.at k := by
    dsimp [dst,d,TailTerminalReverse8.A,Prog.at]
    rw [show 3^(h+1)*(2*e)=2*(3^(h+1)*e) by ac_rfl,ek]
    omega
  exact branch z h d k outer hd es ea slack get
#print axioms branch
#print axioms family
end TailTerminalPaidActual8
