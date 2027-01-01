import NormalizedOdd
namespace Phase1107Physical
open GapSelector (F run run_add)
open NormalizedBridge (run_even pickExact)
def a (q : Nat) := 1107+49152*q
def X (q : Nat) := 3*a q+2
def Y (q : Nat) := 27*a q+20
def W (q : Nat) := 445+19683*q
private theorem fe (z : Nat) : F (2*z)=z := by
  unfold F
  have h : 2*z%2=0 := by omega
  rw [if_pos h]
  omega
private theorem fo (z : Nat) : F (2*z+1)=3*z+2 := by
  unfold F
  have h : (2*z+1)%2≠0 := by omega
  rw [if_neg h]
  omega
theorem prefixX (q : Nat) : run 14 (X q)=27*W q-32 := by
  rw [show X q=3323+147456*q by unfold X a; omega]
  simp only [run]
  rw [show 3323+147456*q=2*(1661+73728*q)+1 by omega, fo]
  rw [show 3*(1661+73728*q)+2=2*(2492+110592*q)+1 by omega, fo]
  rw [show 3*(2492+110592*q)+2=2*(3739+165888*q) by omega, fe]
  rw [show 3739+165888*q=2*(1869+82944*q)+1 by omega, fo]
  rw [show 3*(1869+82944*q)+2=2*(2804+124416*q)+1 by omega, fo]
  rw [show 3*(2804+124416*q)+2=2*(4207+186624*q) by omega, fe]
  rw [show 4207+186624*q=2*(2103+93312*q)+1 by omega, fo]
  rw [show 3*(2103+93312*q)+2=2*(3155+139968*q)+1 by omega, fo]
  rw [show 3*(3155+139968*q)+2=2*(4733+209952*q)+1 by omega, fo]
  rw [show 3*(4733+209952*q)+2=2*(7100+314928*q)+1 by omega, fo]
  rw [show 3*(7100+314928*q)+2=2*(10651+472392*q) by omega, fe]
  rw [show 10651+472392*q=2*(5325+236196*q)+1 by omega, fo]
  rw [show 3*(5325+236196*q)+2=2*(7988+354294*q)+1 by omega, fo]
  rw [show 3*(7988+354294*q)+2=2*(11983+531441*q) by omega, fe]
  unfold W
  omega
theorem prefixY (q : Nat) : run 14 (Y q)=W q := by
  rw [show Y q=29909+1327104*q by unfold Y a; omega]
  simp only [run]
  rw [show 29909+1327104*q=2*(14954+663552*q)+1 by omega, fo]
  rw [show 3*(14954+663552*q)+2=2*(22432+995328*q) by omega, fe]
  rw [show 22432+995328*q=2*(11216+497664*q) by omega, fe]
  rw [show 11216+497664*q=2*(5608+248832*q) by omega, fe]
  rw [show 5608+248832*q=2*(2804+124416*q) by omega, fe]
  rw [show 2804+124416*q=2*(1402+62208*q) by omega, fe]
  rw [show 1402+62208*q=2*(701+31104*q) by omega, fe]
  rw [show 701+31104*q=2*(350+15552*q)+1 by omega, fo]
  rw [show 3*(350+15552*q)+2=2*(526+23328*q) by omega, fe]
  rw [show 526+23328*q=2*(263+11664*q) by omega, fe]
  rw [show 263+11664*q=2*(131+5832*q)+1 by omega, fo]
  rw [show 3*(131+5832*q)+2=2*(197+8748*q)+1 by omega, fo]
  rw [show 3*(197+8748*q)+2=2*(296+13122*q)+1 by omega, fo]
  rw [show 3*(296+13122*q)+2=2*(445+19683*q) by omega, fe]
  unfold W
  omega

theorem oddRunMinusOne (r k s : Nat) (hs : 0<s) :
    run r (3^k*(2^r*s)-1)=3^(k+r)*s-1 := by
  induction r generalizing k with
  | zero => simp [run]
  | succ r ih =>
    let v := 3^k*(2^r*s)
    have vp : 0<v := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hs)
    have e : 3^k*(2^(r+1)*s)=2*v := by unfold v; rw [Nat.pow_succ]; ac_rfl
    have e2 : 2*v-1=2*(v-1)+1 := by omega
    have e3 : 3*(v-1)+2=3*v-1 := by omega
    have eq : 3*v=3^(k+1)*(2^r*s) := by unfold v; rw [Nat.pow_succ]; ac_rfl
    rw [e,e2,run,fo,e3,eq,ih]
    simp only [Nat.add_assoc]
    rw [Nat.add_comm 1 r]

theorem cut (r q s : Nat) (hs : 0<s) (hw : W q=2^(5+r)*s) :
    run (14+(5+r)) (X q)=3^(3+r)*s-1 ∧ run (14+(5+r)) (Y q)=s := by
  constructor
  · rw [run_add,prefixX,hw]
    have e : 27*(2^(5+r)*s)-32=2^5*(3^3*(2^r*s)-1) := by
      rw [Nat.pow_add]
      have h : 27*(2^5*2^r*s)=32*(27*(2^r*s)) := by change 27*(32*2^r*s)=_; ac_rfl
      rw [h]
      change 32*(27*(2^r*s))-32=32*(27*(2^r*s)-1)
      omega
    rw [e,run_add,run_even,oddRunMinusOne r 3 s hs]
  · rw [run_add,prefixY,hw,run_even]


#print axioms cut
end Phase1107Physical
