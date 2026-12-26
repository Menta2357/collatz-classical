import ShadowLow
namespace ShadowLow
open PartitionK17 Phase85Unweighted CentralBridge TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open Rest28Shadow34 (a ad m)
open CollatzCharacterBridge.CoberturaInverted
theorem four {w H B t : Nat} (h : Data w H B t) :
    (3^H*B+9)%256=128 := by
  have e := h.2
  dsimp only [y,Prog.at] at e
  omega

theorem apart {w : Nat} (g : Guard w) {J C : Nat}
    (f : m w=1+4^J*C) (d : 256 ∣ 3^J*C+9) : False := by
  obtain ⟨H,B,t,⟨e,eq⟩,_⟩ := g
  obtain ⟨v,hv⟩ := d
  dsimp only [y,Prog.at] at eq
  have st := (Rest28Odd.anchors (s:=15119+18432*t) (t:=32*v-1)
    e (by omega) (by omega) f (by omega) (by omega)).2.2
  omega

private theorem atIndex {i v : Nat} (g : Extra i) (e : i=a+ad*v) : Guard v := by
  obtain ⟨w,h,rfl⟩ := g
  have ev : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
  exact ev ▸ h

private theorem noSister {i v J C z : Nat} (g : Extra i) (e : i=a+ad*v)
    (f : m v=1+4^J*C) (d : 1+3^J*C=ShadowSister.y.at z) : False := by
  apply apart (atIndex g e) f
  dsimp only [ShadowSister.y,Prog.at] at d
  omega

theorem disjoint {i : Nat} (g : Extra i) :
    ¬ShadowQEven.Extra i ∧ ¬ShadowQOdd.Extra i ∧ ¬ShadowSister.Extra i ∧
    ¬ShadowHeights.Extra i ∧ ¬ShadowPort.Extra i := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨v,⟨J,C,z,f,d,_⟩,e⟩
    exact noSister g e f d
  · rintro ⟨v,⟨J,C,z,f,d,_⟩,e⟩
    exact noSister g e f d
  · rintro ⟨v,⟨J,C,z,f,d,_⟩,e⟩
    exact noSister g e f d
  · rintro ⟨v,⟨J,K,C,_,_,f,d⟩,e⟩
    exact apart (atIndex g e) f (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 8≤K+8 by omega)) d)
  · rintro ⟨u,e⟩
    apply apart (J:=0) (C:=m (ShadowPort.W u)-1) (atIndex g e)
    · simp only [Nat.pow_zero,Nat.one_mul]
      unfold m
      omega
    · have h := ShadowPort.corridor u
      simp only [Nat.pow_zero,Nat.one_mul]
      have hp : 0<m (ShadowPort.W u) := by unfold m; omega
      omega

end ShadowLow
