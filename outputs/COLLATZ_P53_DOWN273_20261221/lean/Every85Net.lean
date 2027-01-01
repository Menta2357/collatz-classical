import Every85Transfer
import Every1107Net
namespace Every85Net
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row)
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536

def a (t : Nat) := 85+28311552*t
private theorem nodirect (t : Nat) : ¬ Base0Direct27.Direct (a t) := by
  rintro ⟨s,rev,h,c,p,_,_,_⟩
  have pm : (a t)%1024=85 := by unfold a; omega
  have bad : ∀ {i s rev}, Base0Direct27.Prefix i s rev → i%1024 ≠ 85 := by
    intro i s rev p
    cases p <;> omega
  exact bad p pm

private theorem nofav (t : Nat) : ¬ CollatzResidualBase0Rank0A11Favorable.Removed (a t) := by
  rintro ⟨_,_,s,h,u,bank,_,_,_⟩
  have phase : a t % 2048 = 85 := by unfold a; omega
  have bad : ∀ {i s}, A11Favorable.Bank i s → i%2048 ≠ 85 := by
    intro i s p
    cases p <;> unfold A11Favorable.a <;> omega
  exact bad bank phase

private theorem noneighbor (t : Nat) : ¬ Fusion701Pruned.NeighborGuard (a t) := by
  have p : a t%128=85 := by unfold a; omega
  rintro (⟨j,k,c,eq,_,_⟩ | ⟨j,k,c,eq,h,_⟩)
  · omega
  · rw [Nat.mul_assoc] at h
    omega

private theorem originLive (t : Nat) : Live (a t) := by
  have flex : P53Flex.FlexSafe (a t) :=
    P53Flex.affineFlex 85 28311552 t (by unfold P53Flex.AffineFlex; decide +kernel)
  have hu := P53Flex.uOfFlex flex (noneighbor t) (nodirect t) (nofav t)
  have n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → (a t)%m≠r := by
    intro m r mem
    have hh := List.all_eq_true.mp (show Phase1107DoubleWide.MaskOK 85 28311552 = true by decide +kernel) (m,r) mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
  refine ⟨(P53Local521.liveSpec (a t)).mpr ⟨hu.1,?_⟩,?_⟩
  · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
    · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
    · exact n 2048 7 (by decide) seven
    · exact n 256 199 (by decide) e199
    · exact n 2048 13 (by decide) h13
    · exact n 2048 21 (by decide) h21
    · exact n 2048 25 (by decide) h25
    · rcases prev with h|h|h
      · exact n 2048 1 (by decide) h
      · exact n 2048 27 (by decide) h
      · exact n 2048 31 (by decide) h
    · rcases mid with h|h
      · exact n 2048 33 (by decide) h
      · exact n 2048 37 (by decide) h
    · rcases last with h|h
      · exact n 2048 39 (by decide) h
      · exact n 2048 677 (by decide) h
    · exact n 2048 29 (by decide) ph29
    · rcases both with h|h
      · exact n 2048 217 (by decide) h
      · exact n 2048 1557 (by decide) h
    · exact n 2048 43 (by decide) ph43
    · exact n 2048 49 (by decide) ph49
  · rintro (h|h|h)
    · exact n 2048 55 (by decide) h
    · exact n 2048 57 (by decide) h
    · exact n 2048 69 (by decide) h


def Cut (n : Nat) : Prop :=
  ∃ q, n=Phase85Physical.a q ∧ Phase85Physical.W q % 2^34=0 ∧
    ∃ k, TerrasClock.orbit (X n) k=TerrasClock.orbit (Y n) k

theorem active {n : Nat} (h : Cut n) : Phase1107GuardedCandidate.Active n := by
  obtain ⟨q,rfl,_,_⟩ := h
  have eq : Phase85Physical.a q=a (q+1) := by unfold Phase85Physical.a a; omega
  rw [eq]
  refine ⟨originLive _,?_,?_,?_,?_⟩
  · intro hx
    have p := Dual51.addedPhase hx
    unfold a at p
    omega
  · unfold a; omega
  · unfold a; omega
  · unfold Phase829.Removed MultiPhase523.Block a
    omega

theorem transfer {n : Nat} (h : Cut n) : Transfer n := by
  obtain ⟨_,_,_,k,h⟩ := h
  intro hx
  have h1 := (converges_shift (X n) k).mpr hx
  rw [h] at h1
  exact (converges_shift (Y n) k).mp h1


private theorem residue {n : Nat} (h : Cut n) : (4782969*n+7635155)%2^54=0 := by
  obtain ⟨q,rfl,hw,_⟩ := h
  have ex : 4782969*Phase85Physical.a q+7635155=1048576*Phase85Physical.W q := by
    unfold Phase85Physical.a Phase85Physical.W
    omega
  rw [ex]
  have hw' : Phase85Physical.W q=2^34*(Phase85Physical.W q/2^34) := by
    have e := Nat.mod_add_div (Phase85Physical.W q) (2^34)
    rw [hw,Nat.zero_add] at e
    exact e.symm
  rw [hw',← Nat.mul_assoc]
  change ((2:Nat)^54*(Phase85Physical.W q/2^34))%2^54=0
  exact Nat.mul_mod_right _ _

def prev : List Row := Joint73_1107_85.rows

def good (r : Row) : Bool :=
  decide ((4782969*r.a+7635155)%Nat.gcd (4782969*r.d) (2^54) ≠ 0)
private theorem checkPrev : prev.all good=true := by
  let L1 := prev.take 43
  let L2 := (prev.drop 43).take 43
  let L3 := (prev.drop 43 |>.drop 43).take 43
  let L4 := prev.drop 43 |>.drop 43 |>.drop 43
  have a1 : L1.all good=true := by decide +kernel
  have a2 : L2.all good=true := by decide +kernel
  have a3 : L3.all good=true := by decide +kernel
  have a4 : L4.all good=true := by decide +kernel
  have eq : L1++(L2++(L3++L4))=prev := by
    unfold L1 L2 L3 L4
    rw [List.take_append_drop,List.take_append_drop,List.take_append_drop]
  rw [← eq,List.all_append,List.all_append,List.all_append,a1,a2,a3,a4]
  rfl

private theorem obstruction (p c n b d t m : Nat)
    (div : m ∣ p*d) (ne : (p*b+c)%m≠0) (hn : (p*n+c)%m=0) :
    n≠b+d*t := by
  intro e
  have ee : p*n+c=(p*b+c)+(p*d)*t := by rw [e]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  rw [ee,Nat.add_mod (p*b+c),Nat.mul_mod (p*d),Nat.mod_eq_zero_of_dvd div] at hn
  simp only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hn
  exact ne hn

private theorem goodFor (r : Row) (hr : r∈prev) : good r=true :=
  List.all_eq_true.mp checkPrev r hr

theorem disjointFinite {n : Nat} (h : Cut n) (r : Row) (hr : r∈prev) (t : Nat) :
    n≠r.a+r.d*t := by
  let d := Nat.gcd (4782969*r.d) (2^54)
  have dvdS : d ∣ 4782969*r.d := Nat.gcd_dvd_left _ _
  have dvdM : d ∣ (2:Nat)^54 := Nat.gcd_dvd_right _ _
  have hn := residue h
  have hn' : (4782969*n+7635155)%d=0 := by rw [← Nat.mod_mod_of_dvd _ dvdM,hn,Nat.zero_mod]
  have ck := goodFor r hr
  unfold good at ck
  have ne : (4782969*r.a+7635155)%d≠0 := of_decide_eq_true ck
  exact obstruction 4782969 7635155 n r.a r.d t d dvdS ne hn'

theorem disjoint85 {n : Nat} (h : Cut n) : ¬Joint73_1107_85.Cut85 n := by
  rintro ⟨r, hr, t, e⟩
  exact disjointFinite h r hr t e

theorem disjointShadow {n : Nat} (h : Cut n) : ¬Phase85ShadowNet.Cut n := by
  have hn := residue h
  rintro ⟨t,eq⟩
  have e : (4782969*n+7635155)%2^35=0 := by
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 35≤54)),hn,Nat.zero_mod]
  have e1 : 4782969*n+7635155=(4782969*88244361363541+7635155)+(4782969*118747255799808)*t := by
    rw [eq]
    unfold Phase85ShadowNet.b
    simp only [Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  rw [e1,Nat.add_mod,Nat.mul_mod (4782969*118747255799808),show (4782969*118747255799808)%2^35=0 by decide] at e
  simp only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at e
  exact (by decide : (4782969*88244361363541+7635155)%2^35≠0) e

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Every1107Net.Cut j → ¬Cut j → Transfer j

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Every1107Net.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 w f fa sh ov br re ea en
    by_cases c : Cut j
    · exact transfer c
    · exact h j hj ha h51 h1569 hr h73 w f fa sh ov br re ea en c


theorem cutEvery (m : Nat) (hm : 34≤m) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      Cut (Phase85Physical.a q) ∧ ∃ s, s%2=1 ∧ Phase85Physical.W q=2^m*s := by
  obtain ⟨Q,H,hh⟩ := Every85Valuation.every m (by omega)
  refine ⟨Q,H,?_⟩
  intro z
  let q := Q+2^H*z
  obtain ⟨⟨s,so,hw⟩,hit⟩ := hh z
  change Phase85Physical.W q=2^m*s at hw
  change GapSelector.run (20+H) (X (Phase85Physical.a q))=
    GapSelector.run (20+H) (Y (Phase85Physical.a q)) at hit
  rw [Every1107Transfer.same_orbit,Every1107Transfer.same_orbit] at hit
  have hd : (2:Nat)^34 ∣ 2^m := Nat.pow_dvd_pow 2 hm
  have wm : Phase85Physical.W q%2^34=0 := by
    rw [hw,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hd]
    simp
  exact ⟨⟨q,rfl,wm,20+H,hit⟩,⟨s,so,hw⟩⟩

#print axioms active
#print axioms disjoint85
#print axioms disjointShadow
#print axioms cutEvery
#print axioms remaining_iff
end Every85Net
