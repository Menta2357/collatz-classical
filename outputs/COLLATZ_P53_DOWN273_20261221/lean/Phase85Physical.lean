import PlusOffset
namespace Phase85Physical
open GapSelector (F run run_add)
open NormalizedBridge (run_even pickExact)
def a (q : Nat) := 28311637+28311552*q
def X (q : Nat) := 3*a q+2
def Y (q : Nat) := 27*a q+20
def W (q : Nat) := 129140558+129140163*q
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
theorem prefixX (q : Nat) : run 20 (X q)=43046858+43046721*q := by
  rw [show X q=84934913+84934656*q by unfold X a; omega]
  simp only [run]
  rw [show 84934913+84934656*q=2*(42467456+42467328*q)+1 by omega, fo]
  rw [show 3*(42467456+42467328*q)+2=2*(63701185+63700992*q) by omega, fe]
  rw [show 63701185+63700992*q=2*(31850592+31850496*q)+1 by omega, fo]
  rw [show 3*(31850592+31850496*q)+2=2*(47775889+47775744*q) by omega, fe]
  rw [show 47775889+47775744*q=2*(23887944+23887872*q)+1 by omega, fo]
  rw [show 3*(23887944+23887872*q)+2=2*(35831917+35831808*q) by omega, fe]
  rw [show 35831917+35831808*q=2*(17915958+17915904*q)+1 by omega, fo]
  rw [show 3*(17915958+17915904*q)+2=2*(26873938+26873856*q) by omega, fe]
  rw [show 26873938+26873856*q=2*(13436969+13436928*q) by omega, fe]
  rw [show 13436969+13436928*q=2*(6718484+6718464*q)+1 by omega, fo]
  rw [show 3*(6718484+6718464*q)+2=2*(10077727+10077696*q) by omega, fe]
  rw [show 10077727+10077696*q=2*(5038863+5038848*q)+1 by omega, fo]
  rw [show 3*(5038863+5038848*q)+2=2*(7558295+7558272*q)+1 by omega, fo]
  rw [show 3*(7558295+7558272*q)+2=2*(11337443+11337408*q)+1 by omega, fo]
  rw [show 3*(11337443+11337408*q)+2=2*(17006165+17006112*q)+1 by omega, fo]
  rw [show 3*(17006165+17006112*q)+2=2*(25509248+25509168*q)+1 by omega, fo]
  rw [show 3*(25509248+25509168*q)+2=2*(38263873+38263752*q) by omega, fe]
  rw [show 38263873+38263752*q=2*(19131936+19131876*q)+1 by omega, fo]
  rw [show 3*(19131936+19131876*q)+2=2*(28697905+28697814*q) by omega, fe]
  rw [show 28697905+28697814*q=2*(14348952+14348907*q)+1 by omega, fo]
  all_goals omega
theorem prefixY (q : Nat) : run 20 (Y q)=W q := by
  rw [show Y q=764414219+764411904*q by unfold Y a; omega]
  simp only [run]
  rw [show 764414219+764411904*q=2*(382207109+382205952*q)+1 by omega, fo]
  rw [show 3*(382207109+382205952*q)+2=2*(573310664+573308928*q)+1 by omega, fo]
  rw [show 3*(573310664+573308928*q)+2=2*(859965997+859963392*q) by omega, fe]
  rw [show 859965997+859963392*q=2*(429982998+429981696*q)+1 by omega, fo]
  rw [show 3*(429982998+429981696*q)+2=2*(644974498+644972544*q) by omega, fe]
  rw [show 644974498+644972544*q=2*(322487249+322486272*q) by omega, fe]
  rw [show 322487249+322486272*q=2*(161243624+161243136*q)+1 by omega, fo]
  rw [show 3*(161243624+161243136*q)+2=2*(241865437+241864704*q) by omega, fe]
  rw [show 241865437+241864704*q=2*(120932718+120932352*q)+1 by omega, fo]
  rw [show 3*(120932718+120932352*q)+2=2*(181399078+181398528*q) by omega, fe]
  rw [show 181399078+181398528*q=2*(90699539+90699264*q) by omega, fe]
  rw [show 90699539+90699264*q=2*(45349769+45349632*q)+1 by omega, fo]
  rw [show 3*(45349769+45349632*q)+2=2*(68024654+68024448*q)+1 by omega, fo]
  rw [show 3*(68024654+68024448*q)+2=2*(102036982+102036672*q) by omega, fe]
  rw [show 102036982+102036672*q=2*(51018491+51018336*q) by omega, fe]
  rw [show 51018491+51018336*q=2*(25509245+25509168*q)+1 by omega, fo]
  rw [show 3*(25509245+25509168*q)+2=2*(38263868+38263752*q)+1 by omega, fo]
  rw [show 3*(38263868+38263752*q)+2=2*(57395803+57395628*q) by omega, fe]
  rw [show 57395803+57395628*q=2*(28697901+28697814*q)+1 by omega, fo]
  rw [show 3*(28697901+28697814*q)+2=2*(43046852+43046721*q)+1 by omega, fo]
  unfold W
  all_goals omega

theorem firstFive (q v : Nat) (hw : W q=32*v) :
    run (20+5) (X q)=v+1 ∧ run (20+5) (Y q)=v := by
  constructor
  · rw [run_add,prefixX]
    let B := 43046858+43046721*q
    have rel : 3*B=32*v+16 := by unfold B W at *; omega
    let u := B/32
    have hb : B=32*u+16 := by unfold u; omega
    have hv : v=3*u+1 := by omega
    change run 5 B=v+1
    rw [hb,hv]
    have eq : 32*u+16=2^4*(2*u+1) := by change _=16*(2*u+1); omega
    rw [eq,show (5:Nat)=4+1 by decide,run_add,run_even]
    exact fo u
  · rw [run_add,prefixY,hw]
    exact run_even 5 v

private theorem two (s : Nat) : run 2 (4*s+1)=3*s+1 := by
  simp only [run]
  rw [show 4*s+1=2*(2*s)+1 by omega,fo,show 3*(2*s)+2=2*(3*s+1) by omega,fe]

theorem evenTail (k s : Nat) : run (2*k) (2^(2*k)*s+1)=3^k*s+1 := by
  induction k generalizing s with
  | zero => simp [run]
  | succ k ih =>
    have e : 2*(k+1)=2+2*k := by omega
    have b : 2^(2+2*k)*s=4*(2^(2*k)*s) := by rw [Nat.pow_add,Nat.mul_assoc]
    rw [e,b,run_add 2,two]
    rw [show 3*(2^(2*k)*s)=2^(2*k)*(3*s) by ac_rfl,ih,Nat.pow_succ,Nat.mul_assoc]

theorem oddTail (k s : Nat) : run (2*k+1) (2^(2*k+1)*s+1)=3^(k+1)*s+2 := by
  rw [Nat.pow_add,run_add (2*k) 1]
  rw [show 2^(2*k)*2^1*s=2^(2*k)*(2*s) by simp only [Nat.pow_one,Nat.mul_assoc],evenTail]
  change F (3^k*(2*s)+1)=_
  rw [show 3^k*(2*s)=2*(3^k*s) by ac_rfl,fo,Nat.pow_succ]
  ac_rfl

theorem cutEven (k q s : Nat) (hw : W q=2^(9+2*k)*s) :
    run (20+(9+2*k)) (X q)=3^(k+2)*s+1 ∧ run (20+(9+2*k)) (Y q)=s := by
  let l := k+2
  have em : 9+2*k=5+2*l := by unfold l; omega
  have hW : W q=32*(2^(2*l)*s) := by rw [hw,em,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨hx,hy⟩ := firstFive q (2^(2*l)*s) hW
  rw [em,← Nat.add_assoc,run_add (20+5) (2*l) (X q),run_add (20+5) (2*l) (Y q),hx,hy]
  exact ⟨evenTail l s,run_even (2*l) s⟩

theorem cutOdd (k q s : Nat) (hw : W q=2^(8+2*k)*s) :
    run (20+(8+2*k)) (X q)=3^(k+2)*s+2 ∧ run (20+(8+2*k)) (Y q)=s := by
  let l := k+1
  have em : 8+2*k=5+(2*l+1) := by unfold l; omega
  have hW : W q=32*(2^(2*l+1)*s) := by rw [hw,em,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨hx,hy⟩ := firstFive q (2^(2*l+1)*s) hW
  rw [em,← Nat.add_assoc,run_add (20+5) (2*l+1) (X q),run_add (20+5) (2*l+1) (Y q),hx,hy]
  exact ⟨oddTail l s,run_even (2*l+1) s⟩

#print axioms cutEven
#print axioms cutOdd
end Phase85Physical
