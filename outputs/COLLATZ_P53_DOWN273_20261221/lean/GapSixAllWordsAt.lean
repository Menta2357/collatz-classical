import GapSixAllWords11
namespace GapSixAllWordsAt
open GapSixAllWords (Trail physical)
open TerrasClock (orbit orbit_add)
def modulus (e : Nat) (w : List Bool) : Nat := 2^(e+5*w.length)
theorem lifts (e : Nat) (w : List Bool) (v : Nat) (hv : v<2^e) :
    ∃ r : Nat, r<modulus e w ∧ ∀ t : Nat,
      ∃ s : Nat, s%2^e=v ∧ Trail w (r+modulus e w*t) s := by
  induction w with
  | nil =>
    refine ⟨v,hv,fun t => ⟨v+2^e*t, ?_, Trail.stop _⟩⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  | cons bit w ih =>
    obtain ⟨r, hr, tail⟩ := ih
    let M := modulus e w
    have eqM : modulus e (bit::w)=32*M := by
      unfold modulus M
      rw [List.length_cons,show e+5*(w.length+1)=5+(e+5*w.length) by omega,Nat.pow_add]
      rfl
    obtain ⟨q,hq,hmod⟩ := DyadicSelector.existsAffine 26 27 r (e+5*w.length) (by decide)
    change q<M at hq
    change (26+27*q)%M=r%M at hmod
    rw [Nat.mod_eq_of_lt hr] at hmod
    let c := (26+27*q)/M
    have eq : 26+27*q=r+M*c := by
      have hh := Nat.mod_add_div (26+27*q) M
      rw [hmod] at hh
      exact hh.symm
    cases bit with
    | false =>
      refine ⟨28+32*q,by rw [eqM]; omega,?_⟩
      intro t
      obtain ⟨x,hx,book⟩ := tail (c+27*t)
      have V : r+M*(c+27*t)=26+27*(q+M*t) := by
        rw [Nat.mul_add,←Nat.add_assoc,←eq,Nat.mul_add,←Nat.add_assoc]
        congr 1
        ac_rfl
      rw [show modulus e w=M by rfl,V] at book
      have b := Trail.step28 w (q+M*t) x book
      refine ⟨x,hx,?_⟩
      rw [eqM,show 28+32*q+32*M*t=28+32*(q+M*t) by rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc]]
      exact b
    | true =>
      refine ⟨29+32*q,by rw [eqM]; omega,?_⟩
      intro t
      obtain ⟨x,hx,book⟩ := tail (c+27*t)
      have V : r+M*(c+27*t)=26+27*(q+M*t) := by
        rw [Nat.mul_add,←Nat.add_assoc,←eq,Nat.mul_add,←Nat.add_assoc]
        congr 1
        ac_rfl
      rw [show modulus e w=M by rfl,V] at book
      have b := Trail.step29 w (q+M*t) x book
      refine ⟨x,hx,?_⟩
      rw [eqM,show 29+32*q+32*M*t=29+32*(q+M*t) by rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc]]
      exact b


theorem meeting (e : Nat) (w : List Bool) (v s b : Nat) (hv : v<2^e)
    (exit : ∀ x : Nat, x%2^e=v → ∃ k, orbit (x-6) k=orbit x k) (odd : b%2=1) :
    ∃ r : Nat, r<modulus e w ∧ ∀ t : Nat,
      let q := s+b*(r+modulus e w*t)
      ∃ k : Nat, orbit (q-6) k=orbit q k := by
  let M := modulus e w
  obtain ⟨rs, hrs, book⟩ := lifts e w v hv
  obtain ⟨r, hr, hmod⟩ := DyadicSelector.existsAffine s b rs (e+5*w.length) odd
  change r<M at hr
  change (s+b*r)%M=rs%M at hmod
  rw [Nat.mod_eq_of_lt hrs] at hmod
  let c := (s+b*r)/M
  have eq : s+b*r=rs+M*c := by
    have hh := Nat.mod_add_div (s+b*r) M
    rw [hmod] at hh
    exact hh.symm
  refine ⟨r,hr,?_⟩
  intro t
  let Q := s+b*(r+M*t)
  change ∃ k, orbit (Q-6) k=orbit Q k
  obtain ⟨x,hx,T⟩ := book (c+b*t)
  have V : rs+M*(c+b*t)=Q := by
    unfold Q
    rw [Nat.mul_add,←Nat.add_assoc,←eq,Nat.mul_add,←Nat.add_assoc]
    congr 1
    ac_rfl
  change Trail w (rs+M*(c+b*t)) x at T
  rw [V] at T
  obtain ⟨l,r'⟩ := GapSixTwoBranches.physical (physical T)
  obtain ⟨k,E⟩ := exit x hx
  refine ⟨5*w.length+k,?_⟩
  rwa [orbit_add,orbit_add,l,r']

#print axioms lifts
#print axioms meeting
end GapSixAllWordsAt
