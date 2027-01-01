import Mer399Renew

namespace Mer508
open Mer273 (q q0)
open Mer272R (A B)
open CentralBridge (LiveNow)
open TerrasClock (orbit)
open Height267 (Exact)
open P53Balance (NewDown weights522)

set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

-- Local reconstruction of the Mer399Renew historical screen, without Guard.
theorem phase {t : Nat} (g : q t%1024=1) : t%1024=194 := by
  have e : Nat.ModEq 1024 (q0+3^292*t) (q0+3^292*194) :=
    g.trans (by decide +kernel : (1:Nat)=(q0+3^292*194)%1024)
  have f := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 1024 (3^292))
    (Nat.ModEq.add_left_cancel' q0 e)
  exact f

private theorem parity (u : Nat) (p : u%1024=1) :
    u%2=1 ∧ ∀ m, orbit (Mer273.Rest.F u) 1 ≠ 2^m := by
  refine ⟨by omega,?_⟩
  have H := TerrasClock.shortcut_odd (by omega : (9*u+2)%2=1)
  intro m
  change TerrasClock.shortcut (9*u+2) ≠ 2^m
  cases m with
  | zero => omega
  | succ m => rw [Nat.pow_succ]; omega

theorem height {t : Nat} (g : q t%1024=1) : Exact 399 (9*A t+7) := by
  rw [A,Height267.exactMod,Mer273.highBook,Nat.pow_succ 2 399,Nat.mul_mod_mul_left,
    (parity _ g).1,Nat.mul_one]

private theorem avoidWin (t : Nat) (ph : t%1024=194) (r s : Nat)
    (lt : r<64) (ne : r≠31) (e : t=Mer273.Rest.win r s) : False := by
  have f := (Mer273.Rest.success lt ne s).1
  rw [←e] at f
  have r2 : r=2 := by clear e; omega
  rw [r2] at e
  have g : Mer273.Rest.win 2 s =
      Mer273.Rest.start 5697 14 + 2^14*s := rfl
  rw [e,g] at ph
  have k : Mer273.Rest.start 5697 14%1024≠194 := by decide +kernel
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 1024 ∣ 2^14) s),Nat.add_zero,Nat.mod_mod] at ph
  exact k ph

private theorem avoid291 (t : Nat) (ph : t%1024=194) (m : Mer288.Selected t) : False := by
  have ok : Mer288.codes.all (fun r => decide (r%1024≠194))=true := by decide +kernel
  have n : (t%4096)%1024≠194 := of_decide_eq_true (List.all_eq_true.mp ok (t%4096) m)
  clear m ok
  omega

private theorem avoid310 (p : Mer307.Row) (n : Nat) :
    (Mer307.t0 p+2^(Mer307.D p+11)*n)%64≠2 := by
  have dv : 64 ∣ 2^(Mer307.D p+11) := Nat.pow_dvd_pow 2 (by omega : 6≤Mer307.D p+11)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv n),Nat.add_zero,Nat.mod_mod]
  cases p <;> decide +kernel

theorem previous {t : Nat} (g : q t%1024=1) : LiveNow (A t) ∧ ¬K2Mer310.Updated (A t) := by
  have ph := phase g
  have p : t%64=2 := by clear g; omega
  have f := (Mer273.Rest.fresh (t:=t) (e:=0) (by rw [p]; decide)
    (height g) (parity _ g).2).1
  refine ⟨f.1,?_⟩
  rintro (((((old|ad285)|ad291)|ad300)|ad304)|ad310)
  · exact f.2 old
  · rcases ad285 with ⟨u,h,e⟩ | ⟨r,s,lt,ne,e⟩
    · have eq : t=u := Mer272R.distinct e
      have h' := Mer272R.phase h
      clear f e h g
      omega
    · exact avoidWin t ph r s lt ne (Mer272R.distinct e)
  · obtain ⟨u,sel,e⟩ := ad291
    have eq : t=u := Mer272R.distinct e
    subst u
    exact avoid291 t ph sel
  · obtain ⟨u,h,_,e⟩ := ad300
    have eq : t=u := Mer272R.distinct e
    clear f e g
    omega
  · obtain ⟨n,e⟩ := ad304
    rw [K2Mer304.form] at e
    have eq : t=392651391+2^29*n := Mer272R.distinct e
    clear f e g
    omega
  · obtain ⟨r,n,e⟩ := ad310
    rw [K2Mer310.form] at e
    have eq : t=Mer307.t0 r+2^(Mer307.D r+11)*n := Mer272R.distinct e
    rw [eq] at p
    exact avoid310 r n p


def Candidate (t j : Nat) : Prop := q t=65798145+2^26*j

variable {t j : Nat}

theorem depth (c : Candidate t j) : Exact 18 (q t-1) := by
  rw [Height267.exactMod,c]
  omega

theorem outsideOE (c : Candidate t j) : ¬ Mer399OE.Added (A t) := by
  rintro ⟨d,s,_,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have de := Height267.exactUnique (Mer399OE.exactZ old) (depth c)
  have d9 : d=9 := by omega
  subst d
  obtain ⟨z,eq,mod⟩ := old
  unfold Candidate at c
  omega

theorem outsideRenew (c : Candidate t j) : ¬ Mer399Renew.Added (A t) := by
  rintro ⟨d,g,s,_,hg,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have de := Height267.exactUnique (Mer399Renew.depth hg old) (depth c)
  have d9 : d=9 := by omega
  subst d
  obtain ⟨z,eq,inner⟩ := old
  unfold Candidate at c
  have four : Exact 4 (3^9*z-1) := by
    rw [Height267.exactMod]
    omega
  have ge := Height267.exactUnique (Mer399Renew.innerDepth inner) four
  have g1 : g=1 := by omega
  subst g
  obtain ⟨b,eb,mb⟩ := inner
  omega

theorem fresh (c : Candidate t j) : LiveNow (A t) ∧ ¬ Mer399Renew.Updated (A t) := by
  have ph : q t%1024=1 := by unfold Candidate at c; omega
  obtain ⟨live,old⟩ := previous ph
  exact ⟨live,fun h => h.elim (fun p => p.elim old (outsideOE c)) (outsideRenew c)⟩

theorem source (t : Nat) : LiveNow (B t) ∧ ¬Mer399Renew.Updated (B t) ∧
    NewDown (A t) (B t) ∧ AutoRank.wt weights522 (A t)=1 ∧ AutoRank.wt weights522 (B t)=1 :=
  ⟨(Mer399Renew.retained t).1,(Mer399Renew.retained t).2,Mer399Renew.price t⟩

end Mer508
