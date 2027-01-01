import Base0A11855Nine

namespace Base0A11855Phase117

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0Rank0Phase117

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

/-- Each physical Phase117 source avoids the later 443, 205 and 343 cuts.
    The transfer direction remains X(i) to Y(i). -/
private theorem paySource (rem : Base0A11855.Remaining0) (i : Nat)
    (odd : i%2=1) (ternaryPhase : i%3≠2) (outside54 : i%54≠9)
    (no8191 : i%8192≠8191) (no15 : i%32≠15) (no17 : i%32≠17)
    (no13 : i%32≠13) (no103 : i%128≠103) (no93 : i%128≠93)
    (no443 : i%2048≠443) (no205 : i%256≠205)
    (no343 : i%512≠343) : Transfer i := by
  exact Base0A11855Leaves.payOuterAny rem i odd ternaryPhase outside54
    no8191 no15 no17 (by omega) no103 no443 no205 no343

theorem transfer0 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (0+2*j)) := by
  rw [show a (0+2*j)=a0 j by unfold a a0; omega]
  intro hx
  have p1 : Transfer (u0_1 j) := by
    apply paySource rem <;> unfold u0_1 <;> omega
  have h1 := p1 ((meeting (r0_0L j) (r0_0R j)).mp hx)
  have p2 : Transfer (u0_2 j) := by
    apply paySource rem <;> unfold u0_2 <;> omega
  have h2 := p2 ((meeting (r0_1L j) (r0_1R j)).mp h1)
  have p3 : Transfer (u0_3 j) := by
    apply paySource rem <;> unfold u0_3 <;> omega
  have h3 := p3 ((meeting (r0_2L j) (r0_2R j)).mp h2)
  have p4 : Transfer (u0_4 j) := by
    apply paySource rem <;> unfold u0_4 <;> omega
  have h4 := p4 ((meeting (r0_3L j) (r0_3R j)).mp h3)
  have p5 : Transfer (u0_5 j) := by
    apply paySource rem <;> unfold u0_5 <;> omega
  have h5 := p5 ((meeting (r0_4L j) (r0_4R j)).mp h4)
  exact (meeting (r0_5L j) (r0_5R j)).mp h5


theorem transfer1 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (1+4*j)) := by
  rw [show a (1+4*j)=rowA1 j by unfold a rowA1; omega]
  intro hx
  have p1 : Transfer (u1_1 j) := by
    apply paySource rem <;> unfold u1_1 <;> omega
  have h1 := p1 ((meeting (r1_0L j) (r1_0R j)).mp hx)
  exact (meeting (r1_1L j) (r1_1R j)).mp h1


theorem transfer3 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (3+32*j)) := by
  rw [show a (3+32*j)=a3 j by unfold a a3; omega]
  intro hx
  have p1 : Transfer (u3_1 j) := by
    apply paySource rem <;> unfold u3_1 <;> omega
  have h1 := p1 ((meeting (r3_0L j) (r3_0R j)).mp hx)
  have p2 : Transfer (u3_2 j) := by
    apply paySource rem <;> unfold u3_2 <;> omega
  have h2 := p2 ((meeting (r3_1L j) (r3_1R j)).mp h1)
  have p3 : Transfer (u3_3 j) := by
    apply paySource rem <;> unfold u3_3 <;> omega
  have h3 := p3 ((meeting (r3_2L j) (r3_2R j)).mp h2)
  exact (meeting (r3_3L j) (r3_3R j)).mp h3


theorem transfer19 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (19+32*j)) := by
  rw [show a (19+32*j)=a19 j by unfold a a19; omega]
  intro hx
  have p1 : Transfer (u19_1 j) := by
    apply paySource rem <;> unfold u19_1 <;> omega
  have h1 := p1 ((meeting (r19_0L j) (r19_0R j)).mp hx)
  have p2 : Transfer (u19_2 j) := by
    apply paySource rem <;> unfold u19_2 <;> omega
  have h2 := p2 ((meeting (r19_1L j) (r19_1R j)).mp h1)
  exact (meeting (r19_2L j) (r19_2R j)).mp h2


theorem transfer7 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (7+16*j)) := by
  rw [show a (7+16*j)=a7 j by unfold a a7; omega]
  intro hx
  have p1 : Transfer (u7_1 j) := by
    apply paySource rem <;> unfold u7_1 <;> omega
  have h1 := p1 ((meeting (r7_0L j) (r7_0R j)).mp hx)
  exact (meeting (r7_1L j) (r7_1R j)).mp h1


theorem transfer11 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (11+16*j)) := by
  rw [show a (11+16*j)=a11 j by unfold a a11; omega]
  intro hx
  have p1 : Transfer (u11_1 j) := by
    apply paySource rem <;> unfold u11_1 <;> omega
  have h1 := p1 ((meeting (r11_0L j) (r11_0R j)).mp hx)
  have p2 : Transfer (u11_2 j) := by
    apply paySource rem <;> unfold u11_2 <;> omega
  have h2 := p2 ((meeting (r11_1L j) (r11_1R j)).mp h1)
  have p3 : Transfer (u11_3 j) := by
    apply paySource rem <;> unfold u11_3 <;> omega
  have h3 := p3 ((meeting (r11_2L j) (r11_2R j)).mp h2)
  have p4 : Transfer (u11_4 j) := by
    apply paySource rem <;> unfold u11_4 <;> omega
  have h4 := p4 ((meeting (r11_3L j) (r11_3R j)).mp h3)
  have p5 : Transfer (u11_5 j) := by
    apply paySource rem <;> unfold u11_5 <;> omega
  have h5 := p5 ((meeting (r11_4L j) (r11_4R j)).mp h4)
  have p6 : Transfer (u11_6 j) := by
    apply paySource rem <;> unfold u11_6 <;> omega
  have h6 := p6 ((meeting (r11_5L j) (r11_5R j)).mp h5)
  have p7 : Transfer (u11_7 j) := by
    apply paySource rem <;> unfold u11_7 <;> omega
  have h7 := p7 ((meeting (r11_6L j) (r11_6R j)).mp h6)
  exact (meeting (r11_7L j) (r11_7R j)).mp h7


theorem transfer15 (rem : Base0A11855.Remaining0) (j : Nat) : Transfer (a (15+16*j)) := by
  rw [show a (15+16*j)=a15 j by unfold a a15; omega]
  intro hx
  have p1 : Transfer (u15_1 j) := by
    apply paySource rem <;> unfold u15_1 <;> omega
  have h1 := p1 ((meeting (r15_0L j) (r15_0R j)).mp hx)
  have p2 : Transfer (u15_2 j) := by
    apply paySource rem <;> unfold u15_2 <;> omega
  have h2 := p2 ((meeting (r15_1L j) (r15_1R j)).mp h1)
  have p3 : Transfer (u15_3 j) := by
    apply paySource rem <;> unfold u15_3 <;> omega
  have h3 := p3 ((meeting (r15_2L j) (r15_2R j)).mp h2)
  have p4 : Transfer (u15_4 j) := by
    apply paySource rem <;> unfold u15_4 <;> omega
  have h4 := p4 ((meeting (r15_3L j) (r15_3R j)).mp h3)
  have p5 : Transfer (u15_5 j) := by
    apply paySource rem <;> unfold u15_5 <;> omega
  have h5 := p5 ((meeting (r15_4L j) (r15_4R j)).mp h4)
  have p6 : Transfer (u15_6 j) := by
    apply paySource rem <;> unfold u15_6 <;> omega
  have h6 := p6 ((meeting (r15_5L j) (r15_5R j)).mp h5)
  have p7 : Transfer (u15_7 j) := by
    apply paySource rem <;> unfold u15_7 <;> omega
  have h7 := p7 ((meeting (r15_6L j) (r15_6R j)).mp h6)
  have p8 : Transfer (u15_8 j) := by
    apply paySource rem <;> unfold u15_8 <;> omega
  have h8 := p8 ((meeting (r15_7L j) (r15_7R j)).mp h7)
  have p9 : Transfer (u15_9 j) := by
    apply paySource rem <;> unfold u15_9 <;> omega
  have h9 := p9 ((meeting (r15_8L j) (r15_8R j)).mp h8)
  have p10 : Transfer (u15_10 j) := by
    apply paySource rem <;> unfold u15_10 <;> omega
  have h10 := p10 ((meeting (r15_9L j) (r15_9R j)).mp h9)
  exact (meeting (r15_10L j) (r15_10R j)).mp h10


theorem transferFamily (rem : Base0A11855.Remaining0) (n : Nat) : Transfer (a n) := by
  have phases : n%2=0 ∨ n%4=1 ∨ n%32=3 ∨ n%32=19 ∨
      n%16=7 ∨ n%16=11 ∨ n%16=15 := by omega
  rcases phases with h | h | h | h | h | h | h
  · rw [show n=0+2*(n/2) by omega]
    exact transfer0 rem (n/2)
  · rw [show n=1+4*(n/4) by omega]
    exact transfer1 rem (n/4)
  · rw [show n=3+32*(n/32) by omega]
    exact transfer3 rem (n/32)
  · rw [show n=19+32*(n/32) by omega]
    exact transfer19 rem (n/32)
  · rw [show n=7+16*(n/16) by omega]
    exact transfer7 rem (n/16)
  · rw [show n=11+16*(n/16) by omega]
    exact transfer11 rem (n/16)
  · rw [show n=15+16*(n/16) by omega]
    exact transfer15 rem (n/16)


/-- Full 9 mod 54 transport with the later cuts excluded at each source. -/
theorem transfer9 (rem : Base0A11855.Remaining0) (n : Nat) :
    Transfer (9+54*n) := by
  have phases : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases phases with h | h | h
  · rw [show 9+54*n=Base0Lift1Direct.a1 (n/3) by
      unfold Base0Lift1Direct.a1; omega]
    exact Base0A11855Nine.transferLift1 rem (n/3)
  · rw [show 9+54*n=CollatzResidualBase0Rank0Phase63.a (n/3) by
      unfold CollatzResidualBase0Rank0Phase63.a; omega]
    exact Base0A11855Nine.transfer63 rem (n/3)
  · rw [show 9+54*n=CollatzResidualBase0Rank0Phase117.a (n/3) by
      unfold CollatzResidualBase0Rank0Phase117.a; omega]
    exact transferFamily rem (n/3)

end Base0A11855Phase117
