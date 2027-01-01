import GapSmallTemplates
namespace GapSixMacro
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem block (q : Nat) :
    orbit (22+32*q) 5=20+27*q ∧ orbit (28+32*q) 5=26+27*q :=
  ⟨meet_sound ⟨22,32⟩ 5 ⟨20,27⟩ 0 (by decide +kernel) q,
   meet_sound ⟨28,32⟩ 5 ⟨26,27⟩ 0 (by decide +kernel) q⟩

theorem direct (q : Nat) : orbit (20+128*q) 7=orbit (26+128*q) 7 :=
  meet_sound ⟨20,128⟩ 7 ⟨26,128⟩ 7 (by decide +kernel) q

theorem jump (h d s : Nat) (he : 5*s=76+32^h*d) :
    ∃ r : Nat, 5*r=76+27^h*d ∧
      orbit (s-6) (5*h)=r-6 ∧ orbit s (5*h)=r := by
  induction h generalizing d s with
  | zero =>
    exact ⟨s,by simpa using he,rfl,rfl⟩
  | succ h ih =>
    have e : 5*s=76+32*(32^h*d) := by
      rw [he]; congr 1
      rw [Nat.pow_succ]
      ac_rfl
    let q := s/32
    have es : s=28+32*q := by unfold q; omega
    let f := 26+27*q
    have ef : 5*f=76+32^h*(27*d) := by
      have eq : 32^h*(27*d)=27*(32^h*d) := by ac_rfl
      rw [eq]
      unfold f
      omega
    obtain ⟨r,z,l,m⟩ := ih (27*d) f ef
    have zr : 5*r=76+27^(h+1)*d := by
      exact z.trans (by rw [Nat.pow_succ,Nat.mul_assoc])
    have b := block q
    refine ⟨r,zr,?_,?_⟩
    · rw [show 5*(h+1)=5+5*h by omega,orbit_add, es,
        show 28+32*q-6=22+32*q by omega,b.1]
      simpa [f,show 26+27*q-6=20+27*q by omega] using l
    · rw [show 5*(h+1)=5+5*h by omega,orbit_add,es,b.2]
      exact m

theorem exit (h d s : Nat) (he : 5*s=76+32^h*d)
    (out : (27^h*d)%128=54) :
      orbit (s-6) (5*h+7)=orbit s (5*h+7) := by
  obtain ⟨r,er,e1,e2⟩ := jump h d s he
  let v := r/128
  have E : r=26+128*v := by unfold v; omega
  rw [orbit_add,orbit_add,e1,e2,E,show 26+128*v-6=20+128*v by omega]
  exact direct v

#print axioms block
#print axioms jump
#print axioms exit
end GapSixMacro
