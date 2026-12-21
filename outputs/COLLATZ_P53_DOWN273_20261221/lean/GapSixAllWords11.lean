import GapSixExitAdjacency
namespace GapSixAllWords11
open GapSixAllWords (Trail physical)
open Phase85Unweighted
open TerrasClock (orbit orbit_add)
def modulus (w : List Bool) : Nat := 2^(11+5*w.length)
theorem lifts (w : List Bool) (v : Nat) (hv : v<2048) :
    ∃ r : Nat, r<modulus w ∧ ∀ t : Nat,
      ∃ s : Nat, s%2048=v ∧ Trail w (r+modulus w*t) s := by
  induction w with
  | nil =>
    refine ⟨v,hv,fun t => ⟨v+2048*t, ?_, Trail.stop _⟩⟩
    omega
  | cons bit w ih =>
    obtain ⟨r, hr, tail⟩ := ih
    let M := modulus w
    have eqM : modulus (bit::w)=32*M := by
      unfold modulus M
      rw [List.length_cons,show 11+5*(w.length+1)=5+(11+5*w.length) by omega,Nat.pow_add]
      rfl
    obtain ⟨q,hq,hmod⟩ := DyadicSelector.existsAffine 26 27 r (11+5*w.length) (by decide)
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
      rw [show modulus w=M by rfl,V] at book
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
      rw [show modulus w=M by rfl,V] at book
      have b := Trail.step29 w (q+M*t) x book
      refine ⟨x,hx,?_⟩
      rw [eqM,show 29+32*q+32*M*t=29+32*(q+M*t) by rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc]]
      exact b


theorem exit26 (t : Nat) : orbit (20+128*t) 7=orbit (26+128*t) 7 :=
  meet_sound ⟨20,128⟩ 7 ⟨26,128⟩ 7 (by decide +kernel) t

theorem exit48 (t : Nat) : orbit (42+256*t) 8=orbit (48+256*t) 8 :=
  meet_sound ⟨42,256⟩ 8 ⟨48,256⟩ 8 (by decide +kernel) t

theorem exit75 (t : Nat) : orbit (69+256*t) 8=orbit (75+256*t) 8 :=
  meet_sound ⟨69,256⟩ 8 ⟨75,256⟩ 8 (by decide +kernel) t

theorem exit186 (t : Nat) : orbit (180+256*t) 8=orbit (186+256*t) 8 :=
  meet_sound ⟨180,256⟩ 8 ⟨186,256⟩ 8 (by decide +kernel) t

def Good (v : Nat) : Prop := v%128=26 ∨ v%256=48 ∨ v%256=75 ∨ v%256=186 ∨ v%512=202 ∨ v%512=122 ∨ v%1024=762 ∨ v%1024=586 ∨ v%2048=842 ∨ v%2048=266 ∨ v%2048=506
theorem exitReach (s v : Nat) (hv : s%2048=v) (good : Good v) :
    ∃ k, orbit (s-6) k=orbit s k := by
  rcases good with g0|g1|g2|g3|g4|g5|g6|g7|g8|g9|g10
  · have hs : s%128=26 := by
      rw [←g0,←hv,Nat.mod_mod_of_dvd _ (by decide : 128∣2048)]
    let q := s/128
    have S : s=26+128*q := by unfold q; omega
    exact ⟨7,by rw [S,show 26+128*q-6=20+128*q by omega]; exact exit26 q⟩
  · have hs : s%256=48 := by
      rw [←g1,←hv,Nat.mod_mod_of_dvd _ (by decide : 256∣2048)]
    let q := s/256
    have S : s=48+256*q := by unfold q; omega
    exact ⟨8,by rw [S,show 48+256*q-6=42+256*q by omega]; exact exit48 q⟩
  · have hs : s%256=75 := by
      rw [←g2,←hv,Nat.mod_mod_of_dvd _ (by decide : 256∣2048)]
    let q := s/256
    have S : s=75+256*q := by unfold q; omega
    exact ⟨8,by rw [S,show 75+256*q-6=69+256*q by omega]; exact exit75 q⟩
  · have hs : s%256=186 := by
      rw [←g3,←hv,Nat.mod_mod_of_dvd _ (by decide : 256∣2048)]
    let q := s/256
    have S : s=186+256*q := by unfold q; omega
    exact ⟨8,by rw [S,show 186+256*q-6=180+256*q by omega]; exact exit186 q⟩
  · have hs : s%512=202 := by
      rw [←g4,←hv,Nat.mod_mod_of_dvd _ (by decide : 512∣2048)]
    let q := s/512
    have S : s=202+512*q := by unfold q; omega
    exact ⟨9,by rw [S,show 202+512*q-6=196+512*q by omega]; exact GapSixExitAdjacency.exit202 q⟩
  · have hs : s%512=122 := by
      rw [←g5,←hv,Nat.mod_mod_of_dvd _ (by decide : 512∣2048)]
    let q := s/512
    have S : s=122+512*q := by unfold q; omega
    exact ⟨9,by rw [S,show 122+512*q-6=116+512*q by omega]; exact GapSixExitAdjacency.exit122 q⟩
  · have hs : s%1024=762 := by
      rw [←g6,←hv,Nat.mod_mod_of_dvd _ (by decide : 1024∣2048)]
    let q := s/1024
    have S : s=762+1024*q := by unfold q; omega
    exact ⟨10,by rw [S,show 762+1024*q-6=756+1024*q by omega]; exact GapSixExitAdjacency.exit762 q⟩
  · have hs : s%1024=586 := by
      rw [←g7,←hv,Nat.mod_mod_of_dvd _ (by decide : 1024∣2048)]
    let q := s/1024
    have S : s=586+1024*q := by unfold q; omega
    exact ⟨10,by rw [S,show 586+1024*q-6=580+1024*q by omega]; exact GapSixExitAdjacency.exit586 q⟩
  · have hs : s%2048=842 := by
      rw [←g8,←hv,Nat.mod_mod_of_dvd _ (by decide : 2048∣2048)]
    let q := s/2048
    have S : s=842+2048*q := by unfold q; omega
    exact ⟨11,by rw [S,show 842+2048*q-6=836+2048*q by omega]; exact GapSixExitAdjacency.exit842 q⟩
  · have hs : s%2048=266 := by
      rw [←g9,←hv,Nat.mod_mod_of_dvd _ (by decide : 2048∣2048)]
    let q := s/2048
    have S : s=266+2048*q := by unfold q; omega
    exact ⟨11,by rw [S,show 266+2048*q-6=260+2048*q by omega]; exact GapSixExitAdjacency.exit266 q⟩
  · have hs : s%2048=506 := by
      rw [←g10,←hv,Nat.mod_mod_of_dvd _ (by decide : 2048∣2048)]
    let q := s/2048
    have S : s=506+2048*q := by unfold q; omega
    exact ⟨11,by rw [S,show 506+2048*q-6=500+2048*q by omega]; exact GapSixExitAdjacency.exit506 q⟩

theorem meeting (w : List Bool) (v s b : Nat) (hv : v<2048) (good : Good v) (odd : b%2=1) :
    ∃ r : Nat, r<modulus w ∧ ∀ t : Nat,
      let q := s+b*(r+modulus w*t)
      ∃ k : Nat, orbit (q-6) k=orbit q k := by
  let M := modulus w
  obtain ⟨rs, hrs, book⟩ := lifts w v hv
  obtain ⟨r, hr, hmod⟩ := DyadicSelector.existsAffine s b rs (11+5*w.length) odd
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
  obtain ⟨k,E⟩ := exitReach x v hx good
  refine ⟨5*w.length+k,?_⟩
  rwa [orbit_add,orbit_add,l,r']

#print axioms lifts
#print axioms exitReach
#print axioms meeting
end GapSixAllWords11
