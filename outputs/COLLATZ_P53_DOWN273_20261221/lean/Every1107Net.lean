import Every1107Transfer
import Phase1107Early412Net
namespace Every1107Net
open CollatzCharacterBridge.CoberturaInverted
open Phase1107Physical (a W)
open P53Balance (Live)
open Phase85Adaptive158 (Row)
set_option maxHeartbeats 150000000

def Cut (n : Nat) : Prop :=
  ∃ q, n=a q ∧ q%3=1 ∧ W q % 2^48=0 ∧
    ∃ k, TerrasClock.orbit (X n) k=TerrasClock.orbit (Y n) k

theorem active {n : Nat} (h : Cut n) : Phase1107GuardedCandidate.Active n := by
  obtain ⟨q,rfl,hq,_,_⟩ := h
  have equ : a q=50259+147456*(q/3) := by unfold a; omega
  have hf : P53Flex.FlexSafe (a q) := by
    rw [equ]
    exact P53Flex.affineFlex _ _ _ (by unfold P53Flex.AffineFlex; decide +kernel)
  exact Phase1107AdaptiveNet.active q hf

theorem transfer {n : Nat} (h : Cut n) : Transfer n := by
  obtain ⟨_,_,_,_,k,h⟩ := h
  intro hx
  have h1 := (converges_shift (X n) k).mpr hx
  rw [h] at h1
  exact (converges_shift (Y n) k).mp h1

private theorem residue {n : Nat} (h : Cut n) : (6561*n+27853)%2^62=0 := by
  obtain ⟨q,rfl,_,hw,_⟩ := h
  have ex : 6561*a q+27853=16384*W q := by unfold a W; omega
  rw [ex]
  have hw' : W q=2^48*(W q/2^48) := by
    have e := Nat.mod_add_div (W q) (2^48)
    rw [hw,Nat.zero_add] at e
    exact e.symm
  rw [hw',← Nat.mul_assoc]
  change ((2:Nat)^62*(W q/2^48))%2^62=0
  exact Nat.mul_mod_right _ _

def prev : List Row := Phase1107AdaptiveDirect.rows ++ Phase1107OvertakeNet.rows ++
  Phase1107Bridge85Net.rows ++ Phase1107Reuse85Net.rows ++ Phase1107Early412Net.rows

private theorem checkPrev : prev.all (fun r =>
    decide ((6561*r.a+27853)%Nat.gcd (6561*r.d) (2^62) ≠ 0))=true := by
  decide +kernel

theorem disjointFinite {n : Nat} (h : Cut n) (r : Row) (hr : r∈prev) (t : Nat) :
    n≠r.a+r.d*t := by
  intro he
  let d := Nat.gcd (6561*r.d) (2^62)
  have dvdS : d ∣ 6561*r.d := Nat.gcd_dvd_left _ _
  have dvdM : d ∣ (2:Nat)^62 := Nat.gcd_dvd_right _ _
  have hn := residue h
  have hn' : (6561*n+27853)%d=0 := by rw [← Nat.mod_mod_of_dvd _ dvdM,hn,Nat.zero_mod]
  have e : 6561*n+27853=(6561*r.a+27853)+(6561*r.d)*t := by
    rw [he]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  rw [e,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dvdS] at hn'
  simp only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hn'
  exact (of_decide_eq_true (List.all_eq_true.mp checkPrev r hr)) hn'

theorem disjointOldWide {n : Nat} (h : Cut n) : ¬ Phase1107GuardedCandidate.Cut n := by
  have hn := residue h
  rintro ⟨t,eq,_⟩
  -- A direct check at modulus 2^34 suffices; no membership in the wide block.
  have e : (6561*n+27853)%17179869184=0 := by
    rw [← Nat.mod_mod_of_dvd _ (show (17179869184:Nat) ∣ 2^62 by decide),hn,Nat.zero_mod]
  rw [eq] at e
  unfold Phase1107GuardedCandidate.a at e
  omega

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Cut j → Transfer j

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Phase1107Early412Net.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 w f fa sh ov br re ea
    by_cases c : Cut j
    · exact transfer c
    · exact h j hj ha h51 h1569 hr h73 w f fa sh ov br re ea c

private theorem powTwoSquare (H : Nat) : (2^H*2^H)%3=1 := by
  induction H with
  | zero => decide
  | succ H ih =>
    have e : 2^(H+1)*2^(H+1)=4*(2^H*2^H) := by
      rw [Nat.pow_succ]
      calc
        _ = (2*2)*(2^H*2^H) := by ac_rfl
        _ = _ := rfl
    rw [e,Nat.mul_mod,ih]

theorem cutEvery (m : Nat) (hm : 48≤m) :
    ∃ Q H, ∀ z, let q := Q+3*2^H*z
      Cut (a q) ∧ ∃ s, s%2=1 ∧ W q=2^m*s := by
  obtain ⟨Q,H,hh⟩ := Every1107Valuation.forValuation m (by omega)
  let u := 4-Q%3
  let z0 := u*2^H
  refine ⟨Q+2^H*z0,H,?_⟩
  intro z
  let q := Q+2^H*(z0+3*z)
  have e : Q+2^H*z0+3*2^H*z=q := by
    unfold q
    rw [Nat.mul_add,← Nat.add_assoc]
    ac_rfl
  rw [e]
  have hq : q%3=1 := by
    unfold q z0
    have t : Q+2^H*(u*2^H+3*z)=Q+u*(2^H*2^H)+3*(2^H*z) := by
      simp only [Nat.mul_add,Nat.add_assoc]
      ac_rfl
    rw [t]
    have f : (Q+u*(2^H*2^H))%3=1 := by
      rw [Nat.add_mod Q,Nat.mul_mod u (2^H*2^H),powTwoSquare]
      unfold u
      omega
    omega
  obtain ⟨⟨s,so,hw⟩,hit⟩ := hh (z0+3*z)
  change W q=2^m*s at hw
  change GapSelector.run (14+H) (X (a q))=GapSelector.run (14+H) (Y (a q)) at hit
  rw [Every1107Transfer.same_orbit,Every1107Transfer.same_orbit] at hit
  have hd : (2:Nat)^48 ∣ 2^m := Nat.pow_dvd_pow 2 hm
  have wm : W q%2^48=0 := by
    rw [hw,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hd]
    simp
  exact ⟨⟨q,rfl,hq,wm,14+H,hit⟩,⟨s,so,hw⟩⟩

#print axioms active
#print axioms disjointFinite
#print axioms disjointOldWide
#print axioms cutEvery
#print axioms remaining_iff
end Every1107Net
