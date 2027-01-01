import CollatzResidualBase0Direct27
import Base65H0

namespace Base0Inversion95Monks

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Removed liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 240000

def r (t : Nat) := 65+128*t
def a (t : Nat) := 136318804+268435456*t
def b (t : Nat) := 145570911+286654464*t
def L (t : Nat) := 310901938+612220032*t
def K (t : Nat) := 155450969+306110016*t
def meet (t : Nat) := 65580878+129140163*t

theorem origin (t : Nat) :
    a t=3924+2097152*r t ∧ b t=4191+2239488*r t ∧
    b t%1024=95 ∧ L t=8953+4782969*r t ∧ L t=2*K t := by
  unfold a b r L K
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem neighborAdmission (t : Nat) : Base65H0.Guard (K t) := by
  let A := 19431371+38263752*t
  let B := 21860292+43046721*t
  have ha : K t=8*A+1 := by unfold K A; omega
  have hb : 9*A+2=8*B+5 := by unfold A B; omega
  rw [ha]
  apply Base65H0.Guard.exit1
  rw [hb]
  exact Base65H0.NeighborGuard.close B

theorem neighborJoin (t : Nat) : Base65H0.Join (K t) (9*K t-1) :=
  Base65H0.guarded_books (neighborAdmission t)

-- Each word and ledger is checked at its intercept by the kernel, then lifted
-- at the original 2-adic scale. The displayed endpoints keep the branch order.
theorem xAtInversion (t : Nat) : Path (X (a t)) 11 (Y (b t)) 9 38854 "EOOOOOOOOEO" := by
  have book : Path 408956414 11 3930414617 9 38854 "EOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show X (a t) = 408956414+805306368*t by unfold X a; omega,
    show Y (b t) = 3930414617+7739670528*t by unfold Y b; omega]
  exact liftAffine (z:=393216) book (by decide) (by decide) t

theorem yAtInversion (t : Nat) : Path (Y (a t)) 11 (X (b t)) 5 3376 "EEEEOOOOOEE" := by
  have book : Path 3680607728 11 436712735 5 3376 "EEEEOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 3680607728+7247757312*t by unfold Y a; omega,
    show X (b t) = 436712735+859963392*t by unfold X b; omega]
  exact liftAffine (z:=3538944) book (by decide) (by decide) t

theorem xAtCut (t : Nat) : Path (X (a t)) 21 (3*L t-1) 14 10631410 "EOOOOOOOOEOOEOOEEOOEE" := by
  have book : Path 408956414 21 932705813 14 10631410 "EOOOOOOOOEOOEOOEEOOEE" := by unfold Path; decide +kernel
  rw [show X (a t) = 408956414+805306368*t by unfold X a; omega,
    show 3*L t-1 = 932705813+1836660096*t by unfold L; omega]
  exact liftAffine (z:=384) book (by decide) (by decide) t

theorem yAtCut (t : Nat) : Path (Y (a t)) 21 (L t) 11 3888560 "EEEEOOOOOEEOOOOOEOEEE" := by
  have book : Path 3680607728 21 310901938 11 3888560 "EEEEOOOOOEEOOOOOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 3680607728+7247757312*t by unfold Y a; omega,
    show L t = 310901938+612220032*t by unfold L; omega]
  exact liftAffine (z:=3456) book (by decide) (by decide) t

theorem xAtNeighbor (t : Nat) : Path (X (a t)) 22 (9*K t-1) 15 33991382 "EOOOOOOOOEOOEOOEEOOEEO" := by
  have book : Path 408956414 22 1399058720 15 33991382 "EOOOOOOOOEOOEOOEEOOEEO" := by unfold Path; decide +kernel
  rw [show X (a t) = 408956414+805306368*t by unfold X a; omega,
    show 9*K t-1 = 1399058720+2754990144*t by unfold K; omega]
  exact liftAffine (z:=192) book (by decide) (by decide) t

theorem yAtNeighbor (t : Nat) : Path (Y (a t)) 22 (K t) 11 3888560 "EEEEOOOOOEEOOOOOEOEEEE" := by
  have book : Path 3680607728 22 155450969 11 3888560 "EEEEOOOOOEEOOOOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 3680607728+7247757312*t by unfold Y a; omega,
    show K t = 155450969+306110016*t by unfold K; omega]
  exact liftAffine (z:=1728) book (by decide) (by decide) t

theorem xAtMeet (t : Nat) : Path (X (a t)) 28 (meet t) 16 236191874 "EOOOOOOOOEOOEOOEEOOEEOEEEEEO" := by
  have book : Path 408956414 28 65580878 16 236191874 "EOOOOOOOOEOOEOOEEOOEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show X (a t) = 408956414+805306368*t by unfold X a; omega,
    show meet t = 65580878+129140163*t by unfold meet; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

theorem yAtMeet (t : Nat) : Path (Y (a t)) 28 (meet t) 14 226625936 "EEEEOOOOOEEOOOOOEOEEEEOEOOEE" := by
  have book : Path 3680607728 28 65580878 14 226625936 "EEEEOOOOOEEOOOOOEOEEEEOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 3680607728+7247757312*t by unfold Y a; omega,
    show meet t = 65580878+129140163*t by unfold meet; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem transfer (t : Nat) : Transfer (136318804+268435456*t) := by
  change Transfer (a t)
  intro hx
  have hz := (converges_shift _ 28).mpr hx
  rw [(xAtMeet t).1] at hz
  exact (converges_shift _ 28).mp (by rwa [(yAtMeet t).1])

theorem reverseAtInversion (t : Nat) : Converges (Y (b t)) → Converges (X (b t)) := by
  intro hy
  have hx : Converges (X (a t)) :=
    (converges_shift _ 11).mp (by rwa [(xAtInversion t).1])
  have hya : Converges (Y (a t)) := transfer t hx
  have result := (converges_shift _ 11).mpr hya
  rwa [(yAtInversion t).1] at result

private theorem normalPrefix (t : Nat) :
    Base0Direct27.Prefix (a t) (53+81*(122+65536*r t)) false := by
  rw [show a t=20+32*(122+65536*r t) by unfold a r; omega]
  exact Base0Direct27.Prefix.r05_20 _

private theorem prefix20 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (hit : i%32=20) :
    s=53+81*(i/32) := by
  cases pre <;> omega

private theorem dyadicUnique {h k c e : Nat} (hc : c%2=1) (he : e%2=1)
    (eq : 2^h*c=2^k*e) : h=k ∧ c=e := by
  induction h generalizing k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at eq
    cases k with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at eq
      exact ⟨rfl, eq⟩
    | succ k =>
      rw [show 2^(k+1)*e=2*(2^k*e) by rw [Nat.pow_succ]; ac_rfl] at eq
      omega
  | succ h ih =>
    rw [show 2^(h+1)*c=2*(2^h*c) by rw [Nat.pow_succ]; ac_rfl] at eq
    cases k with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at eq
      omega
    | succ k =>
      rw [show 2^(k+1)*e=2*(2^k*e) by rw [Nat.pow_succ]; ac_rfl] at eq
      obtain ⟨hk, ce⟩ := ih (k:=k) (by omega)
      exact ⟨congrArg Nat.succ hk, ce⟩

theorem notDirect (t : Nat) : ¬ Base0Direct27.Direct (a t) := by
  rintro ⟨s, rev, h, c, pre, entry, odd, phase⟩
  have row := prefix20 pre (by unfold a; omega)
  let c₀ := 621+331776*r t
  have c₀odd : c₀%2=1 := by unfold c₀; omega
  have entry4 : s+1=2^4*c₀ := by
    unfold c₀ at *
    unfold a r at *
    omega
  obtain ⟨rfl, rfl⟩ := dyadicUnique odd c₀odd (entry.symm.trans entry4)
  have impossible : (3^4*c₀)%4=1 := by unfold c₀; omega
  omega

theorem eligibleIff (t : Nat) : Eligible0 (a t) ↔ t%3≠1 := by
  refine (Base0Direct27.prefixEligible_iff (normalPrefix t)).trans ?_
  have sum : a t+1=136318805+268435456*t := by unfold a; omega
  have residue : (136318805+268435456*t)%3=(2+t%3)%3 := by
    rw [Nat.add_mod 136318805 (268435456*t) 3, Nat.mul_mod 268435456 t 3]
    simp only [show (136318805 : Nat)%3=2 by decide,
      show (268435456 : Nat)%3=1 by decide, Nat.one_mul, Nat.mod_mod]
  rw [sum, Nat.dvd_iff_mod_eq_zero, residue]
  omega

theorem disjointFromEven (t : Nat) : r t%2=1 := by unfold r; omega

theorem fresh (t : Nat) (admission : t%3≠1) :
    LowRank (a t) ∧ Eligible0 (a t) ∧ ¬Removed (a t) ∧
      a t%32≠15 ∧ ¬Base0Direct27.Direct (a t) := by
  obtain ⟨low, _, _, outside⟩ := Base0Direct27.prefixExterior (normalPrefix t)
  exact ⟨low, (eligibleIff t).mpr admission, outside, by unfold a; omega, notDirect t⟩

theorem freshWitness :
    LowRank 136318804 ∧ Eligible0 136318804 ∧ ¬Removed 136318804 ∧
      (136318804 : Nat)%32≠15 ∧ ¬Base0Direct27.Direct 136318804 :=
  fresh 0 (by decide)

end Base0Inversion95Monks
