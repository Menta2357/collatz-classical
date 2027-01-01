import Base65FiveResidual

namespace K2DoubleShadow46R5Phase147

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Variable620

def a (s : Nat) := 3091 + 8192*s
def q (s : Nat) := 1010552865769 + 2677850419968*s
def u (s : Nat) := 113430891705464 + 300578991243264*s
def terminal (s : Nat) := 8633121552488 + 22876792454961*s

theorem phase147 (s : Nat) :
    K2DoubleShadow46.x (a s)+1=2^5*q s ∧ q s%2=1 ∧
    K2DoubleShadow46.g 5 (q s)%256=147 ∧
    K2DoubleShadow46.finish 5 (q s)=terminal s := by
  have phase : (27*q s)%256=147 := by unfold q; omega
  have not185 : (27*q s-1+1)%256≠185 := by unfold q; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K2DoubleShadow46.x a q
    simp only [Nat.reducePow]
    omega
  · unfold q
    omega
  · simpa only [K2DoubleShadow46.g, Nat.reduceSub, Nat.reducePow] using phase
  · unfold K2DoubleShadow46.finish K2DoubleShadow46.g K2DoubleShadow46.z
    simp only [Nat.reduceSub, Nat.reducePow, if_neg not185]
    unfold q terminal
    omega

set_option maxHeartbeats 600000 in
theorem exactParameter (j w : Nat) :
    K2DoubleShadow46.x j+1=2^5*w ∧ w%2=1 ∧ K2DoubleShadow46.g 5 w%256=147 ↔
      ∃ s, j=a s ∧ w=q s := by
  constructor
  · rintro ⟨entry, _, guard⟩
    have hg : (27*w)%256=147 := by
      simpa only [K2DoubleShadow46.g, Nat.reduceSub, Nat.reducePow] using guard
    have hq : (19*(27*w))%256=233 := by rw [Nat.mul_mod, hg]
    rw [show 19*(27*w)=256*(2*w)+w by omega, Nat.mul_add_mod] at hq
    have xmod : (K2DoubleShadow46.x j+1)%8192=7456 := by
      rw [entry, show w=256*(w/256)+233 by omega]
      rw [show 2^5*(256*(w/256)+233)=8192*(w/256)+7456 by omega, Nat.mul_add_mod]
    have hx : (5591+4787*j)%8192=7456 := by
      rw [show K2DoubleShadow46.x j+1=8192*(578607+1276898*j)+(5591+4787*j) by
        unfold K2DoubleShadow46.x; omega, Nat.mul_add_mod] at xmod
      exact xmod
    have hm : (3195*(5591+4787*j))%8192=7776 := by rw [Nat.mul_mod, hx]
    rw [show 3195*(5591+4787*j)=8192*(2180+1867*j)+(4685+j) by omega,
        Nat.mul_add_mod] at hm
    have hj : j%8192=3091 := by
      clear entry guard hg hq xmod hx
      omega
    have hja : j=a (j/8192) := by
      clear entry guard hg hq xmod hx hm
      unfold a
      omega
    refine ⟨j/8192, hja, ?_⟩
    rw [hja] at entry
    have eq := (phase147 (j/8192)).1
    clear guard hg hq xmod hx hm hj hja
    omega
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨(phase147 s).1, (phase147 s).2.1, (phase147 s).2.2.1⟩

theorem original (s : Nat) :
    K2DoubleShadow46.t (a s)=197853+524288*s ∧
    u s=Base65K2.originalIndex (K2DoubleShadow46.t (a s)) ∧
    Y (u s)=K2DoubleShadow46.y (a s) := by
  have ht : K2DoubleShadow46.t (a s)=197853+524288*s := by
    unfold K2DoubleShadow46.t a
    omega
  have hi := Base65K2.inputValue (K2DoubleShadow46.t (a s))
  rw [ht] at hi
  unfold Y at hi
  refine ⟨ht, ?_, ?_⟩
  · rw [ht]
    unfold u
    omega
  · unfold Y u K2DoubleShadow46.y a
    omega

theorem origin (s : Nat) : LowRank (u s) ∧ Eligible65 (u s) := by
  rw [show u s=308+324*(350095344769+927712935936*s) by unfold u; omega]
  exact rankOne65Eligible _

theorem inD12 (s : Nat) : u s=K2D12LowResidual.u (6+16*s) := by
  rw [K2D12LowResidual.u_value]
  unfold u
  omega

theorem disjointFromOtherFour (s : Nat) :
    (¬ ∃ j, u s=K2Transfer16.u j) ∧
    (¬ ∃ t, t%4096=3293 ∧ u s=Base65K2.originalIndex t) ∧
    (¬ ∃ j, u s=K2DoubleShadow46R5.u j) ∧
    (¬ ∃ m, u s=D2Row151LowResidual.index m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨j, h⟩
    unfold u K2Transfer16.u at h
    omega
  · intro h
    obtain ⟨j, h⟩ := (K2LongParameter.family_iff_parameter (u s)).mpr h
    unfold u K2LongLowResidual.U at h
    omega
  · rintro ⟨j, h⟩
    unfold u K2DoubleShadow46R5.u at h
    omega
  · rintro ⟨m, h⟩
    unfold u D2Row151LowResidual.index at h
    omega

/-- The D12 exclusion alone empties this phase in the five-exclusion residual. -/
theorem noResidualWitness (j w : Nat)
    (entry : K2DoubleShadow46.x j+1=2^5*w) (odd : w%2=1)
    (guard : K2DoubleShadow46.g 5 w%256=147) :
    ∃ h, Base65K2.originalIndex (K2DoubleShadow46.t j)=K2D12LowResidual.u h := by
  obtain ⟨s, rfl, _⟩ := (exactParameter j w).mp ⟨entry, odd, guard⟩
  exact ⟨6+16*s, (original s).2.1.symm.trans (inD12 s)⟩

theorem pathM (s : Nat) :
    Path (K2DoubleShadow46.m (a s)) 21 (terminal s) 8 1723840
      "EEEEEEOEOOOOOEOEEEEEO" := by
  have base : Path 2759483025459776 21 8633121552488 8 1723840
      "EEEEEEOEOOOOOEOEEEEEO" := by unfold Path; decide +kernel
  rw [show K2DoubleShadow46.m (a s)=2759483025459776+2^21*(3486784401*s) by
        unfold K2DoubleShadow46.m a; omega,
      show terminal s=8633121552488+3^8*(3486784401*s) by unfold terminal; omega]
  exact liftPath base _

theorem pathY (s : Nat) :
    Path (Y (u s)) 37 (terminal s) 18 114404427364
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEOEOOOEE" := by
  have base : Path 3062634076047548 37 8633121552488 18 114404427364
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEOEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (u s)=3062634076047548+2^37*(59049*s) by unfold Y u; omega,
      show terminal s=8633121552488+3^18*(59049*s) by unfold terminal; omega]
  exact liftPath base _

end K2DoubleShadow46R5Phase147
