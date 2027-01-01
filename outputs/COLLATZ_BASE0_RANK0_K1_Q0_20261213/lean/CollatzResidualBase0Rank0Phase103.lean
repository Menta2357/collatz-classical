import CollatzResidualBase0Rank0Cylinder45

namespace CollatzResidualBase0Rank0Phase103

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (j : Nat) := 103+128*j
def b (j : Nat) := 51+64*j


theorem aX (j : Nat) :
    Path (X (a j)) 7 (593+729*j) 5 331 "OOOEEOO" := by
  have book : Path 311 7 593 5 331 "OOOEEOO" := by unfold Path; decide +kernel
  rw [show X (a j) = 311+384*j by unfold X a; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) j


theorem bX (j : Nat) :
    Path (X (b j)) 6 (593+729*j) 5 287 "OOEOOO" := by
  have book : Path 155 6 593 5 287 "OOEOOO" := by unfold Path; decide +kernel
  rw [show X (b j) = 155+192*j by unfold X b; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) j


theorem aY (j : Nat) :
    Path (Y (a j)) 7 (197+243*j) 2 7 "OEOEEEE" := by
  have book : Path 2801 7 197 2 7 "OEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (a j) = 2801+3456*j by unfold Y a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j


theorem bY (j : Nat) :
    Path (Y (b j)) 6 (197+243*j) 2 35 "OEEEEO" := by
  have book : Path 1397 6 197 2 35 "OEEEEO" := by unfold Path; decide +kernel
  rw [show Y (b j) = 1397+1728*j by unfold Y b; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → Transfer i

theorem excluded_mod64 {i : Nat} (hit : Excluded i) : i%64=45 := by
  rcases hit with ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ <;>
    rw [eq] <;> unfold Base0Return45.originalA <;> omega

theorem phase_disjoint {i : Nat} (phase : i%128=103) : ¬Excluded i :=
  fun hit => by have old := excluded_mod64 hit; omega

theorem source_index (j : Nat) :
    b j < a j ∧ b j%64=51 ∧ b j+1=(a j+1)/2 := by
  unfold a b
  omega

theorem source_eligible {j : Nat} (eligible : Eligible0 (a j)) : Eligible0 (b j) := by
  have twice : a j+1=2*(b j+1) := by unfold a b; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,h⟩
    exact eligible.1 ⟨2*m, by omega⟩
  · rintro ⟨m,h⟩
    exact eligible.2.1 ⟨2*m, by omega⟩
  · unfold b
    rintro (⟨u,_,_,eq,_,_⟩ | ⟨u,_,_,eq,_,_⟩) <;> omega

theorem source_transfer (rem : Remaining0) (j : Nat) (eligible : Eligible0 (a j)) :
    Transfer (b j) := by
  by_cases direct : Base0Direct27.Direct (b j)
  · exact Base0Direct27.transfer _ direct
  · refine rem (b j) (by unfold b; omega) (source_eligible eligible)
      (by unfold b; omega) direct ?_ (by unfold b; omega)
    intro hit
    have old := excluded_mod64 hit
    unfold b at old
    omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (path : Path x k y o B w) : Converges x ↔ Converges y := by
  simpa only [path.1] using (converges_shift x k).symm

theorem transferFamily (rem : Remaining0) (j : Nat) (eligible : Eligible0 (a j)) :
    Transfer (a j) := by
  intro hx
  have hbX := (pathConv (bX j)).mpr ((pathConv (aX j)).mp hx)
  have hbY := source_transfer rem j eligible hbX
  exact (pathConv (aY j)).mpr ((pathConv (bY j)).mp hbY)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Cylinder45.Remaining0 := by
  intro i odd eligible no15 noDirect outside
  by_cases phase : i%128=103
  · have eq : i=a (i/128) := by unfold a; omega
    rw [eq] at eligible ⊢
    exact transferFamily rem _ eligible
  · exact rem i odd eligible no15 noDirect outside phase

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 := by
  apply CollatzResidualBase0Rank0Cylinder45.convergence_iff_exterior.trans
  exact ⟨fun old i odd eligible no15 noDirect outside _ =>
    old i odd eligible no15 noDirect outside, restore⟩

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → Transfer i) :=
  convergence_iff_remaining

private theorem prefix103_seed {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (seed : i=103) : s=197 := by
  cases pre <;> omega

theorem notDirect103 : ¬Base0Direct27.Direct 103 := by
  rintro ⟨s,rev,h,c,pre,entry,odd,phase⟩
  have hs := prefix103_seed pre rfl
  subst s
  cases h with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at entry
    omega
  | succ h =>
    cases h with
    | zero =>
      change 198=2*c at entry
      change (3*c)%4=3 at phase
      omega
    | succ k =>
      have multiple : 198=4*(2^k*c) := by
        calc
          198 = 2^(k+1+1)*c := entry
          _ = 4*(2^k*c) := by
            rw [Nat.pow_succ, Nat.pow_succ, show (4 : Nat)=2*2 by decide]
            ac_rfl
      omega

theorem fresh103 :
    103%2=1 ∧ Eligible0 103 ∧ 103%32≠15 ∧ ¬Base0Direct27.Direct 103 ∧
      ¬Excluded 103 ∧ 103%128=103 := by
  refine ⟨by decide, ?_, by decide, notDirect103, phase_disjoint (by decide), by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,h⟩
    omega
  · rintro ⟨m,h⟩
    omega
  · rintro (⟨u,_,_,eq,_,_⟩ | ⟨u,_,_,eq,_,_⟩) <;> omega

end CollatzResidualBase0Rank0Phase103
