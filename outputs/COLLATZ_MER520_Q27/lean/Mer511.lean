import Mer508
import Mer510

namespace Mer511
open Mer273 (q)
open Mer272R (A B)
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (Transfer)
open Height267 (Exact)
open P53Balance (NewDown weights522)

set_option maxHeartbeats 1500000

def Inner6 (g w : Nat) : Prop := ∃ b, w=1+2^(2*g+1)*b ∧ 3^g*b%16=6
def Guard6 (d g t : Nat) : Prop := ∃ z b, q t=1+2^(2*d)*z ∧
  3^d*z=1+2^(2*g+1)*b ∧ 3^g*b%16=6

private theorem odd3 (d : Nat) : 3^d%2=1 := by
  rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]
  decide

theorem innerDepth {g w : Nat} (a : Inner6 g w) : Exact (2*g+2) (w-1) := by
  obtain ⟨b,e,h⟩ := a
  have h4 : 3^g*b%4=2 := by omega
  have eq : Nat.ModEq 4 (3^g*b) (3^g*2) := by
    have r : 3^g%2=1 := odd3 g
    change 3^g*b%4=3^g*2%4
    omega
  have f := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 4 3).pow_right g) eq
  have b4 : b%4=2 := f
  rw [Height267.exactMod,e,Nat.add_sub_cancel_left,
    show 2*g+2+1=2*g+1+2 by omega,Nat.pow_add 2 (2*g+1) 2,
    Nat.mul_mod_mul_left,show b%2^2=2 from b4,←Nat.pow_succ]


theorem innerPhase {g w : Nat} (hg : 1≤g) (a : Inner6 g w) : w%16=1 := by
  have v := innerDepth a
  rw [Height267.exactMod] at v
  obtain ⟨b,e,_⟩ := a
  have p : 0<w := by omega
  have dv : 16 ∣ 2^(2*g+2) := Nat.pow_dvd_pow 2 (by omega : 4≤2*g+2)
  have dv' : 16 ∣ 2^(2*g+2+1) := Nat.pow_dvd_pow 2 (by omega : 4≤2*g+2+1)
  have r := congrArg (fun x : Nat => x%16) v
  change (w-1)%2^(2*g+2+1)%16=2^(2*g+2)%16 at r
  rw [Nat.mod_mod_of_dvd _ dv',Nat.mod_eq_zero_of_dvd dv] at r
  omega

variable {d g t : Nat}

theorem depth (hg : 1≤g) (a : Guard6 d g t) : Exact (2*d) (q t-1) := by
  obtain ⟨z,b,e,h,m⟩ := a
  have u := innerPhase hg (show Inner6 g (3^d*z) from ⟨b,h,m⟩)
  have zo : z%2=1 := by
    have r : 3^d*z%2=1 := by omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at r
    exact r
  rw [Height267.exactMod,e,Nat.add_sub_cancel_left,Nat.pow_succ,Nat.mul_mod_mul_left,zo,Nat.mul_one]

theorem outsideOE (hg : 1≤g) (a : Guard6 d g t) : ¬ Mer399OE.Added (A t) := by
  rintro ⟨l,s,_,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have dl : d=l := by
    have := Height267.exactUnique (depth hg a) (Mer399OE.exactZ old)
    omega
  subst l
  obtain ⟨z,b,u,h,m⟩ := a
  obtain ⟨z',v,r⟩ := old
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (u.symm.trans v))
  subst z'
  have := innerPhase hg (show Inner6 g (3^d*z) from ⟨b,h,m⟩)
  omega

theorem outsideRenew (hg : 1≤g) (a : Guard6 d g t) : ¬ Mer399Renew.Added (A t) := by
  rintro ⟨l,f,s,_,hf,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have dl : d=l := by
    have := Height267.exactUnique (depth hg a) (Mer399Renew.depth hf old)
    omega
  subst l
  obtain ⟨z,b,u,h,m⟩ := a
  obtain ⟨z',v,r⟩ := old
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (u.symm.trans v))
  subst z'
  have gf : g=f := by
    have := Height267.exactUnique (innerDepth (show Inner6 g (3^d*z) from ⟨b,h,m⟩))
      (Mer399Renew.innerDepth r)
    omega
  subst f
  obtain ⟨b',h',m'⟩ := r
  have bb := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (h.symm.trans h'))
  subst b'
  omega

theorem fresh (hd : 5≤d) (hg : 1≤g) (a : Guard6 d g t) :
    LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t) := by
  have ph : q t%1024=1 := by
    obtain ⟨z,_,e,_⟩ := a
    have dv : 1024 ∣ 2^(2*d) := Nat.pow_dvd_pow 2 (by omega : 10≤2*d)
    rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv z)]
  obtain ⟨live,old⟩ := Mer508.previous ph
  exact ⟨live,fun h => h.elim (fun p => p.elim old (outsideOE hg a)) (outsideRenew hg a)⟩

theorem inclusion (a : Mer510.Guard22 d g t) : Guard6 d g t := by
  obtain ⟨z,e,b,h,m⟩ := a
  exact ⟨z,b,e,h,by omega⟩

theorem package (hd : 5≤d) (hg : 1≤g) (a : Mer510.Guard22 d g t) :
    (LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t)) ∧
    (LiveNow (B t) ∧ ¬Mer399Renew.Updated (B t) ∧ NewDown (A t) (B t) ∧
      AutoRank.wt weights522 (A t)=1 ∧ AutoRank.wt weights522 (B t)=1) ∧
    (Transfer (B t) → Transfer (A t)) :=
  ⟨fresh hd hg (inclusion a),Mer508.source t,Mer510.route hd a⟩

end Mer511
