import K2DoubleShadow46
import Base0Base65Minimum
namespace K2LongSource
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock K2DoubleShadow46 Base0Variable620

def u (h : Nat) := 51+64*h
def L (h : Nat) := (16*x (u h)-49)/3
def K (h : Nat) := 454121410067+564859072962*h
def idx (v : Nat) := (v-20)/27

theorem guard (v : Nat) : x v%64=63 ↔ ∃ h, v=u h := by
  have test : ∀ j : Fin 64, (22+51*j.val)%64=63 ↔ j.val=51 := by decide +kernel
  let j : Fin 64 := ⟨v%64,Nat.mod_lt _ (by decide)⟩
  have hh := test j
  change (22+51*(v%64))%64=63 ↔ v%64=51 at hh
  have e : x v%64=(22+51*(v%64))%64 := by
    unfold x
    rw [Nat.add_mod,Nat.mul_mod]
    change (22+(51*(v%64))%64)%64=_
    exact (Nat.add_mod 22 (51*(v%64)) 64).symm
  rw [e,hh]
  unfold u
  constructor
  · intro g; exact ⟨v/64,by omega⟩
  · rintro ⟨h,rfl⟩; omega

theorem price (h : Nat) : t (u h)=3293+4096*h ∧
    0<L h ∧ L h<m (u h) ∧ m (u h)<y (u h) ∧ L h%27=20 ∧
    (idx (L h)+2)%2=1 ∧ y (u h)-L h=48102984365607+59832913738752*h := by
  unfold t L m y idx x u; omega

theorem left (h : Nat) : Path (L h) 9 (K h) 4 1243 "OEEEEEOOO" := by
  have p : Path 2870495826581 9 454121410067 4 1243 "OEEEEEOOO" := by unfold Path; decide +kernel
  rw [show L h=2870495826581+2^9*(6973568802*h) by unfold L x u; omega,
      show K h=454121410067+3^4*(6973568802*h) by unfold K; omega]
  exact liftPath p _

theorem suffix (h : Nat) : Path (27*x (u h)-5) 5 (K h) 0 0 "EEEEE" ∧ (27*x (u h)-5)/32=K h := by
  have e : 27*x (u h)-5=0+2^5*K h := by unfold x u K; omega
  rw [e]
  constructor
  · simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] using liftPath (show Path 0 5 0 0 0 "EEEEE" by unfold Path; decide) (K h)
  · omega

theorem historical (h : Nat) : orbit (L h) 9=K h ∧ orbit (y (u h)) 29=K h := by
  refine ⟨(left h).1,?_⟩
  rw [show 29=24+5 by decide,orbit_add,(prefixY _).1,(suffix h).1.1]

theorem convergence (h : Nat) (hl : C (L h)) : C (y (u h)) := by
  obtain ⟨a,b⟩ := historical h
  have c := (CoberturaInverted.converges_shift _ 9).mpr hl
  rw [a,← b] at c
  exact (CoberturaInverted.converges_shift _ 29).mp c

theorem smaller (h : Nat) (ih : Base0Base65Minimum.SmallerLabels (idx (y (u h)))) : C (y (u h)) := by
  apply convergence
  have el : CoberturaInverted.Y (idx (L h))=L h := by unfold CoberturaInverted.Y idx L x u; omega
  have ey : CoberturaInverted.Y (idx (y (u h)))=y (u h) := by unfold CoberturaInverted.Y idx y u; omega
  have rank : Base0PhaseTwoMinimum.RankAtMostTwo (idx (L h)) := by
    unfold Base0PhaseTwoMinimum.RankAtMostTwo idx L x u; omega
  have p := ih (idx (L h)) rank (by rw [el,ey]; unfold L y x u; omega)
  rwa [el] at p

end K2LongSource
