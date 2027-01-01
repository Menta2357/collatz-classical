import LabelsOdd

namespace LabelsOddTwo
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem row35 (q : Nat) :
    Path (Y (1+8*q)) 2 (X (35+162*q)) 2 5 "OO" := by
  have book : Path 47 2 107 2 5 "OO" := by
    unfold Path
    decide +kernel
  rw [show Y (1+8*q)=47+216*q by unfold Y; omega,
      show X (35+162*q)=107+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row159 (q : Nat) :
    Path (Y (15+16*q)) 3 (X (159+162*q)) 2 7 "OEO" := by
  have book : Path 425 3 479 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show Y (15+16*q)=425+432*q by unfold Y; omega,
      show X (159+162*q)=479+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row69 (q : Nat) :
    Path (Y (13+32*q)) 4 (X (69+162*q)) 2 5 "OOEE" := by
  have book : Path 371 4 209 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13+32*q)=371+864*q by unfold Y; omega,
      show X (69+162*q)=209+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row59 (q : Nat) :
    Path (Y (11+32*q)) 4 (X (59+162*q)) 2 11 "OEEO" := by
  have book : Path 317 4 179 2 11 "OEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (11+32*q)=317+864*q by unfold Y; omega,
      show X (59+162*q)=179+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row19 (q : Nat) :
    Path (Y (7+64*q)) 5 (X (19+162*q)) 2 7 "OEOEE" := by
  have book : Path 209 5 59 2 7 "OEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7+64*q)=209+1728*q by unfold Y; omega,
      show X (19+162*q)=59+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row9 (q : Nat) :
    Path (Y (3+64*q)) 5 (X (9+162*q)) 2 19 "OEEEO" := by
  have book : Path 101 5 29 2 19 "OEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3+64*q)=101+1728*q by unfold Y; omega,
      show X (9+162*q)=29+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row37 (q : Nat) :
    Path (Y (29+128*q)) 6 (X (37+162*q)) 2 5 "OOEEEE" := by
  have book : Path 803 6 113 2 5 "OOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (29+128*q)=803+3456*q by unfold Y; omega,
      show X (37+162*q)=113+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row75 (q : Nat) :
    Path (Y (59+128*q)) 6 (X (75+162*q)) 2 11 "OEEOEE" := by
  have book : Path 1613 6 227 2 11 "OEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (59+128*q)=1613+3456*q by unfold Y; omega,
      show X (75+162*q)=227+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem row65 (q : Nat) :
    Path (Y (51+128*q)) 6 (X (65+162*q)) 2 35 "OEEEEO" := by
  have book : Path 1397 6 197 2 35 "OEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (51+128*q)=1397+3456*q by unfold Y; omega,
      show X (65+162*q)=197+486*q by unfold X; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

def ExtraPhase (a : Nat) : Prop :=
  a%162=35 ∨
  a%162=159 ∨
  a%162=69 ∨
  a%162=59 ∨
  a%162=19 ∨
  a%162=9 ∨
  a%162=37 ∨
  a%162=75 ∨
  a%162=65
def Route (a : Nat) : Prop := a%27=23 ∨ a%27=12 ∨ ExtraPhase a
def ExpandedOdd : Prop :=
  ∀ a : Nat, a%2=1 → a%32≠13 →
    (Route a → ¬Base0Direct27.Direct a → Transfer a) ∧
    (¬Route a → Converges (Y a))

theorem routeSource {a : Nat} (route : Route a) :
    ∃ b : Nat, b<a ∧ b%2=1 ∧ (Converges (Y b) → Converges (X a)) := by
  change a%27=23 ∨ a%27=12 ∨ ExtraPhase a at route
  rcases route with phase23 | phase12 | extra
  · let q := a/27
    have form : a=23+27*q := by dsimp [q]; omega
    refine ⟨1+2*q,by omega,by omega,?_⟩
    intro hb
    rw [form]
    exact (pathConv (LabelsOdd.phase23_book q)).mp hb
  · let q := a/27
    have form : a=12+27*q := by dsimp [q]; omega
    refine ⟨3+8*q,by omega,by omega,?_⟩
    intro hb
    rw [form]
    exact (pathConv (LabelsOdd.phase12_book q)).mp hb
  · change a%162=35 ∨ a%162=159 ∨ a%162=69 ∨ a%162=59 ∨ a%162=19 ∨ a%162=9 ∨ a%162=37 ∨ a%162=75 ∨ a%162=65 at extra
    rcases extra with phase35 | phase159 | phase69 | phase59 | phase19 | phase9 | phase37 | phase75 | phase65
    · let q := a/162
      have form : a=35+162*q := by dsimp [q]; omega
      refine ⟨1+8*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row35 q)).mp hb
    · let q := a/162
      have form : a=159+162*q := by dsimp [q]; omega
      refine ⟨15+16*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row159 q)).mp hb
    · let q := a/162
      have form : a=69+162*q := by dsimp [q]; omega
      refine ⟨13+32*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row69 q)).mp hb
    · let q := a/162
      have form : a=59+162*q := by dsimp [q]; omega
      refine ⟨11+32*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row59 q)).mp hb
    · let q := a/162
      have form : a=19+162*q := by dsimp [q]; omega
      refine ⟨7+64*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row19 q)).mp hb
    · let q := a/162
      have form : a=9+162*q := by dsimp [q]; omega
      refine ⟨3+64*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row9 q)).mp hb
    · let q := a/162
      have form : a=37+162*q := by dsimp [q]; omega
      refine ⟨29+128*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row37 q)).mp hb
    · let q := a/162
      have form : a=75+162*q := by dsimp [q]; omega
      refine ⟨59+128*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row75 q)).mp hb
    · let q := a/162
      have form : a=65+162*q := by dsimp [q]; omega
      refine ⟨51+128*q,by omega,by omega,?_⟩
      intro hb
      rw [form]
      exact (pathConv (row65 q)).mp hb

theorem routePrice {a : Nat} (route : Route a) :
    ∃ b : Nat, b<a ∧ b%2=1 ∧ Y b<Y a ∧
      (Converges (Y b) → Converges (X a)) := by
  obtain ⟨b,lower,odd,link⟩ := routeSource route
  exact ⟨b,lower,odd,by unfold Y; omega,link⟩

theorem allOddY_of_expanded (expanded : ExpandedOdd) :
    ∀ a : Nat, a%2=1 → Converges (Y a) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro odd
    by_cases thirteen : a%32=13
    · let q := a/32
      have form : a=13+32*q := by dsimp [q]; omega
      have lower : 7+18*q<a := by omega
      have targetOdd : (7+18*q)%2=1 := by omega
      have hc := ih (7+18*q) lower targetOdd
      rw [form]
      exact (pathConv (LabelsOdd.phase13_book q)).mpr hc
    by_cases routed : Route a
    · obtain ⟨b,lower,bOdd,_,link⟩ := routePrice routed
      have hb := ih b lower bOdd
      have hx := link hb
      by_cases direct : Base0Direct27.Direct a
      · exact (Base0Direct27.transfer a direct) hx
      · exact ((expanded a odd thirteen).1 routed direct) hx
    · exact (expanded a odd thirteen).2 routed

theorem collatz_iff_expanded : LabelsOdd.Collatz ↔ ExpandedOdd := by
  constructor
  · intro all a odd no13
    have hy : Converges (Y a) := all (Y a) (by unfold Y; omega)
    refine ⟨?_, ?_⟩
    · intro _ _ _
      exact hy
    · intro _
      exact hy
  · intro expanded
    exact LabelsOdd.allPositive_of_oddY (allOddY_of_expanded expanded)

theorem zeroStep (b : Nat) : X (9*b+6)=Y b := by unfold X Y; omega
theorem zeroSource {a : Nat} (odd : a%2=1) (phase : a%9=6) :
    ∃ b : Nat, b<a ∧ b%2=1 ∧ X a=Y b := by
  let b := a/9
  have form : a=9*b+6 := by dsimp [b]; omega
  refine ⟨b,by omega,by omega,?_⟩
  rw [form]
  exact zeroStep b

end LabelsOddTwo
