import Entrada545875CrossCRT
import CrossUnion
namespace CrossCRTWidths
open CollatzCharacterBridge.CoberturaInverted
open Salida545875 (Pending Restricted)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def rowOK (a d b e : Nat) : Bool :=
  Entrada545875CrossCRT.good a d b e &&
  decide (b%Nat.gcd e 2048 ≠ 73%Nat.gcd e 2048) &&
  decide (b%Nat.gcd e 2048 ≠ 85%Nat.gcd e 2048) &&
  decide (b%Nat.gcd e 2048 ≠ 1107%Nat.gcd e 2048)

private theorem avoids (b e t : Nat) {r : Nat}
    (hn : b%Nat.gcd e 2048 ≠ r%Nat.gcd e 2048) : (b+e*t)%2048≠r :=
  P53Three.affineAvoid (t:=t) hn

def rows3 : List (Nat × Nat) := [(0,8), (1,9), (2,6), (3,7), (4,6), (6,8), (8,7), (9,10), (10,6), (12,10), (13,6), (14,7), (15,10), (16,5), (17,5), (18,8), (19,6), (22,7), (24,8), (25,6), (26,5), (28,8), (29,7), (30,5), (31,7)]
def ind3 (p h t : Nat) := 879342031674561619+15776790092376440832*(p+2^h*t)
theorem check3 : rows3.all (fun (p,h) =>
    rowOK (879342031674561619+15776790092376440832*p) (15776790092376440832*2^h) (68853825907477+1235346792567894*p) (1235346792567894*2^h))=true := by
  decide +kernel
theorem pay3 (p h t : Nat) (mem : (p,h) ∈ rows3)
    (ih : Restricted (ind3 p h t)) : Transfer (ind3 p h t) := by
  have good := List.all_eq_true.mp check3 (p,h) mem
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨hg,h73⟩,h85⟩,h11⟩ := good
  have he (u : Nat) : (68853825907477+1235346792567894*p)+(1235346792567894*2^h)*u =
        68853825907477+1235346792567894*(p+2^h*u) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  exact Entrada545875CrossCRT.close3 p (2^h) t hg
    (by intro u; rw [←he]; exact avoids _ _ _ h73)
    (by intro u; rw [←he]; exact avoids _ _ _ h85)
    (by intro u; rw [←he]; exact avoids _ _ _ h11) ih
#print axioms pay3

def rows60 : List (Nat × Nat) := [(0,5), (1,8), (2,6), (4,5), (6,5), (7,6), (8,7), (9,7), (10,7), (11,6), (12,7), (13,7), (14,8), (15,9), (16,7), (17,7), (18,7), (20,7), (22,7), (23,6), (24,6), (26,6), (27,6), (28,10), (29,8), (30,6), (31,5)]
def ind60 (p h t : Nat) := 74504362462764618835+141991110831387967488*(p+2^h*t)
theorem check60 : rows60.all (fun (p,h) =>
    rowOK (74504362462764618835+141991110831387967488*p) (141991110831387967488*2^h) (5833805524557649+11118121133111046*p) (11118121133111046*2^h))=true := by
  decide +kernel
theorem pay60 (p h t : Nat) (mem : (p,h) ∈ rows60)
    (ih : Restricted (ind60 p h t)) : Transfer (ind60 p h t) := by
  have good := List.all_eq_true.mp check60 (p,h) mem
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨hg,h73⟩,h85⟩,h11⟩ := good
  have he (u : Nat) : (5833805524557649+11118121133111046*p)+(11118121133111046*2^h)*u =
        5833805524557649+11118121133111046*(p+2^h*u) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  exact Entrada545875CrossCRT.close60 p (2^h) t hg
    (by intro u; rw [←he]; exact avoids _ _ _ h73)
    (by intro u; rw [←he]; exact avoids _ _ _ h85)
    (by intro u; rw [←he]; exact avoids _ _ _ h11) ih
#print axioms pay60
open TerrasClock (orbit)
open Salida545875 (a b)
open Entrance1107 (Added Joined Short Terminal Power)
private theorem notShort : ¬Short 139767651824 := by
  rintro ⟨n,h,j⟩
  have hn : n < 39 := by
    by_cases ng : n < 39
    · exact ng
    · have h' : (2:Nat)^39 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 549755813888 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 39, ¬Joined 139767651824 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 139767651824 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 139767651824)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 139767651824 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 51
  · have h : (2:Nat)^k ≤ 2^51 := Nat.pow_le_pow_right (by decide) hk
    change 2751046690853500 = 2^k at e
    omega
  · have h : (2:Nat)^52 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 2751046690853500 = 2^k at e
    omega

theorem strictWitness : Pending (ind3 0 8 0) ∧ ¬Added (ind3 0 8 0) ∧
    (¬∃ t, ind3 0 8 0=a t ∧ Power t) ∧ ¬CrossUnion.Extra (ind3 0 8 0) := by
  change Pending 879342031674561619 ∧ _
  refine ⟨Salida545875.activeA 139767651824,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · unfold ind3 at hs
      omega
    · unfold a ind3 at hs
      omega
    · have eq : t=139767651824 := by unfold a ind3 at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=139767651824 := by unfold a ind3 at ht; omega
    subst t
    exact notPower p
  · intro prior
    rcases prior with ⟨t,ht,good⟩ | ⟨t,ht⟩ | ⟨t,ht⟩
    · have eq : t=16437 := by unfold ind3 at ht; omega
      subst t
      revert good
      decide +kernel
    · unfold ind3 CrossWidths.ind at ht
      omega
    · unfold ind3 CrossWidths.ind at ht
      omega
#print axioms strictWitness
end CrossCRTWidths
