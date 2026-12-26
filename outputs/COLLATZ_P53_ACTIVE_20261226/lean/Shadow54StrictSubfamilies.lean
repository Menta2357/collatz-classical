import Shadow54HistoricalComplete
namespace Shadow54StrictSubfamilies
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank NewDown weights522)
open Shadow54HistoricalBase (meeting)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem weightOne (a d t : Nat) (ok : AutoRank.high weights522 a d=1) :
    AutoRank.wt weights522 (a+d*t)=1 := by
  have h := AutoRank.upper weights522 a d t
  rw [ok] at h
  exact Nat.le_antisymm h (AutoRank.baseBound _ _)

theorem noDownOne (t : Nat) :
    ¬ NewDown (9+4478976*t) (277+127401984*t) := by
  have ha := weightOne 9 4478976 t (by decide +kernel)
  have hb := weightOne 277 127401984 t (by decide +kernel)
  unfold NewDown newRank AutoRank.rank
  rw [ha,hb,Nat.one_mul,Nat.one_mul]
  omega

private theorem downOfWeight (a i W C : Nat) (pos : 4096*C<729*W)
    (wa : W≤AutoRank.wt weights522 a) (wi : AutoRank.wt weights522 i=1)
    (size : 2*i+1≤C*(2*a+1)) : NewDown a i := by
  have lb := Nat.mul_le_mul_left 729 (Nat.mul_le_mul_right (2*a+1) wa)
  have upper := Nat.mul_le_mul_left 4096 size
  have less := Nat.mul_lt_mul_of_pos_right pos (by omega : 0<2*a+1)
  unfold NewDown newRank AutoRank.rank
  rw [wi,Nat.one_mul]
  simp only [Nat.mul_assoc] at less
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt upper less) lb

section Phase63
open CollatzResidualBase0Rank0Phase63

theorem down63_b (j : Nat) (w : 16384≤AutoRank.wt weights522 (a j)) : NewDown (a j) (b j) := by
  apply downOfWeight _ _ 16384 2400 (by decide) w
  · exact weightOne 1813 4608 j (by decide +kernel)
  · unfold a b; omega

theorem down63_cFirst (j : Nat) (w : 16384≤AutoRank.wt weights522 (a j)) : NewDown (a j) (cFirst j) := by
  apply downOfWeight _ _ 16384 2400 (by decide) w
  · exact weightOne 87051 221184 j (by decide +kernel)
  · unfold a cFirst; omega

theorem down63_cSecond (j : Nat) (w : 16384≤AutoRank.wt weights522 (a j)) : NewDown (a j) (cSecond j) := by
  apply downOfWeight _ _ 16384 2400 (by decide) w
  · exact weightOne 146899 373248 j (by decide +kernel)
  · unfold a cSecond; omega

theorem down63_u (j : Nat) (w : 16384≤AutoRank.wt weights522 (a j)) : NewDown (a j) (u j) := by
  apply downOfWeight _ _ 16384 2400 (by decide) w
  · exact weightOne 38685 98304 j (by decide +kernel)
  · unfold a u; omega

theorem weighted63 (j : Nat) (w : 16384≤AutoRank.wt weights522 (a j))
    (pay : ∀ i, NewDown (a j) i → Transfer i) : Transfer (a j) := by
  have pc : Transfer (c j) := by
    intro h
    have h1 := pay _ (down63_cFirst j w) ((meeting (cX12 j) (cFirstX j)).mp h)
    have h2 := pay _ (down63_cSecond j w) ((meeting (cFirstY j) (cSecondX j)).mp h1)
    exact (meeting (cSecondY j) (cY12 j)).mp h2
  intro hx
  have hb := pay _ (down63_b j w) ((meeting (aX j) (bX j)).mp hx)
  have hc := pc ((meeting (bY j) (cX j)).mp hb)
  have hu := pay _ (down63_u j w) ((meeting (cYZero j) (uX j)).mp hc)
  exact (meeting (uY j) (aY j)).mp hu

theorem reentry63 (t : Nat) : 16384≤AutoRank.wt weights522 (a (4+128*9*t)) := by
  have h := AutoRank.lower weights522 711 186624 t
  have b : 16384≤AutoRank.low weights522 711 186624 := by decide +kernel
  rw [show a (4+128*9*t)=711+186624*t by unfold a; omega]
  exact Nat.le_trans b h

end Phase63

section Phase117
open CollatzResidualBase0Rank0Phase117

theorem down7 (j : Nat) : NewDown (a7 j) (u7_1 j) := by
  exact AutoRank.sound weights522 ⟨1251,2592,23737,49152⟩ (by decide +kernel) j

theorem weighted7 (j : Nat) (pay : ∀ i, NewDown (a7 j) i → Transfer i) : Transfer (a7 j) := by
  intro hx
  have h := pay _ (down7 j) ((meeting (r7_0L j) (r7_0R j)).mp hx)
  exact (meeting (r7_1L j) (r7_1R j)).mp h

theorem down1 (j : Nat) (w : 256≤AutoRank.wt weights522 (rowA1 j)) : NewDown (rowA1 j) (u1_1 j) := by
  apply downOfWeight _ _ 256 32 (by decide) w
  · exact weightOne 7957 18432 j (by decide +kernel)
  · unfold rowA1 u1_1; omega

theorem weighted1 (j : Nat) (w : 256≤AutoRank.wt weights522 (rowA1 j))
    (pay : ∀ i, NewDown (rowA1 j) i → Transfer i) : Transfer (rowA1 j) := by
  intro hx
  have h := pay _ (down1 j w) ((meeting (r1_0L j) (r1_0R j)).mp hx)
  exact (meeting (r1_1L j) (r1_1R j)).mp h
end Phase117
end Shadow54StrictSubfamilies
