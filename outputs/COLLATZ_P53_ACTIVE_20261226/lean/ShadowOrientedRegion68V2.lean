import ShadowOrientedNegativeException3
namespace ShadowOrientedRegion68V2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

private theorem meetConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem short3 (t : Nat)
    (known : Converges (2+64*t)) : Converges (3+64*t) := by
  have H:=meetConv (p:=⟨2,64⟩) (q:=⟨3,64⟩) (k:=4) (l:=4) (by decide +kernel) t
  exact H.mp known

theorem short7 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(7+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (6+64*t)) : Converges (7+64*t) := by
  let j : Prog := ⟨0,6⟩
  have Xj:=meetConv (p:=⟨6,64⟩) (q:=xp j) (k:=5) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨7,64⟩) (q:=yp j) (k:=5) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

theorem short11 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(11+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (10+64*t)) : Converges (11+64*t) := by
  let j : Prog := ⟨0,4⟩
  have Xj:=meetConv (p:=⟨10,64⟩) (q:=xp j) (k:=4) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨11,64⟩) (q:=yp j) (k:=4) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

theorem short15 (t : Nat)
    (known : Converges (14+64*t)) : Converges (15+64*t) := by
  have H:=meetConv (p:=⟨14,64⟩) (q:=⟨15,64⟩) (k:=6) (l:=6) (by decide +kernel) t
  exact H.mp known

theorem short19 (t : Nat)
    (known : Converges (18+64*t)) : Converges (19+64*t) := by
  have H:=meetConv (p:=⟨18,64⟩) (q:=⟨19,64⟩) (k:=4) (l:=4) (by decide +kernel) t
  exact H.mp known

theorem short23 (t : Nat)
    (known : Converges (22+64*t)) : Converges (23+64*t) := by
  have H:=meetConv (p:=⟨22,64⟩) (q:=⟨23,64⟩) (k:=5) (l:=5) (by decide +kernel) t
  exact H.mp known

theorem short27 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(27+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (26+64*t)) : Converges (27+64*t) := by
  let j : Prog := ⟨1,4⟩
  have Xj:=meetConv (p:=⟨26,64⟩) (q:=xp j) (k:=4) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨27,64⟩) (q:=yp j) (k:=4) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

theorem short35 (t : Nat)
    (known : Converges (34+64*t)) : Converges (35+64*t) := by
  have H:=meetConv (p:=⟨34,64⟩) (q:=⟨35,64⟩) (k:=4) (l:=4) (by decide +kernel) t
  exact H.mp known

theorem short39 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(39+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (38+64*t)) : Converges (39+64*t) := by
  let j : Prog := ⟨3,6⟩
  have Xj:=meetConv (p:=⟨38,64⟩) (q:=xp j) (k:=5) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨39,64⟩) (q:=yp j) (k:=5) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

theorem short43 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(43+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (42+64*t)) : Converges (43+64*t) := by
  let j : Prog := ⟨2,4⟩
  have Xj:=meetConv (p:=⟨42,64⟩) (q:=xp j) (k:=4) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨43,64⟩) (q:=yp j) (k:=4) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

theorem short47 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(47+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (46+64*t)) : Converges (47+64*t) := by
  let j : Prog := ⟨6,9⟩
  have Xj:=meetConv (p:=⟨46,64⟩) (q:=xp j) (k:=6) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨47,64⟩) (q:=yp j) (k:=6) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

theorem short51 (t : Nat)
    (known : Converges (50+64*t)) : Converges (51+64*t) := by
  have H:=meetConv (p:=⟨50,64⟩) (q:=⟨51,64⟩) (k:=4) (l:=4) (by decide +kernel) t
  exact H.mp known

theorem short55 (t : Nat)
    (known : Converges (54+64*t)) : Converges (55+64*t) := by
  have H:=meetConv (p:=⟨54,64⟩) (q:=⟨55,64⟩) (k:=5) (l:=5) (by decide +kernel) t
  exact H.mp known

theorem short59 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 68*(59+64*t+1)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (known : Converges (58+64*t)) : Converges (59+64*t) := by
  let j : Prog := ⟨3,4⟩
  have Xj:=meetConv (p:=⟨58,64⟩) (q:=xp j) (k:=4) (l:=0) (by decide +kernel) t
  have Yj:=meetConv (p:=⟨59,64⟩) (q:=yp j) (k:=4) (l:=0) (by decide +kernel) t
  rw [xp_at] at Xj
  rw [yp_at] at Yj
  have U:=upper (j.at t) false
  change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
  have L : 4*Y (j.at t)<ShadowOrientedPrice43NarrowDual.score o rev := by
    simp only [Y,j,Prog.at]
    omega
  have B := Nat.lt_of_le_of_lt U L
  exact Yj.mpr (payF LM B (Xj.mp known))

/-- A hypothetical minimum forces a much wider initial convergent region.
The old bounded-reduction coefficient was 18468. High odd runs now cost
at most 68(n+1), via exact negative-shadow chains. -/
theorem region {o n : Nat} {rev : Bool} (LM : WMin o rev)
    (pos : 0<n) (bound : 68*(n+1)≤ShadowOrientedPrice43NarrowDual.score o rev) :
    Converges n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have earlier : ∀ m<n, 0<m → Converges m := fun m lt mp => ih m lt mp (by omega)
    by_cases one : n=1
    · subst n
      exact ⟨0,rfl⟩
    by_cases even : n%2=0
    · apply (converges_shift n 1).mp
      change Converges (shortcut n)
      have E := shortcut_even even
      exact earlier _ (by omega) (by omega)
    by_cases phaseOne : n%4=1
    · have E1:=shortcut_odd (show n%2=1 by omega)
      have E2:=shortcut_even (show shortcut n%2=0 by omega)
      apply (converges_shift n 2).mp
      change Converges (shortcut (shortcut n))
      exact earlier _ (by omega) (by omega)
    by_cases high : n%32=31
    · let w:=(n+1)/32
      have wp : 0<w := by unfold w; omega
      have E : n+1=32*w := by unfold w; omega
      have E3 : n+1=2^3*(4*w) := by simp only [Nat.reducePow]; omega
      have H := CollatzCharacterBridge.NexoRegionOddRun.oddRun_endpoint E3
      have V : orbit n 3=27*(4*w)-1 := by simp only [Nat.reducePow] at H; omega
      have source := earlier (27*w-1) (by omega) (by omega)
      have K : 20*(27*(2^2*w))≤ShadowOrientedPrice43NarrowDual.score o rev := by
        simp only [Nat.reducePow]; omega
      have C := ShadowOrientedNegativePowerSharp.chainTwo LM wp 2 K
      rw [show (2:Nat)^2=4 by decide] at C
      apply (converges_shift n 3).mp
      rw [V]
      exact C.mp source
    let r:=n%64
    let t:=n/64
    have N : n=r+64*t := by unfold r t; omega
    have rp : r%4=3 := by unfold r; omega
    have rh : r<64 := by unfold r; omega
    have low : r%32≠31 := by unfold r; omega
    have C := earlier (n-1) (by omega) (by omega)
    have casesR : r=3 ∨ r=7 ∨ r=11 ∨ r=15 ∨ r=19 ∨ r=23 ∨ r=27 ∨ r=35 ∨ r=39 ∨ r=43 ∨ r=47 ∨ r=51 ∨ r=55 ∨ r=59 := by omega
    rcases casesR with R|R|R|R|R|R|R|R|R|R|R|R|R|R
    · have E : n=3+64*t := by omega
      have E0 : n-1=2+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short3 t C
    · have E : n=7+64*t := by omega
      have E0 : n-1=6+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short7 LM t (by omega) C
    · have E : n=11+64*t := by omega
      have E0 : n-1=10+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short11 LM t (by omega) C
    · have E : n=15+64*t := by omega
      have E0 : n-1=14+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short15 t C
    · have E : n=19+64*t := by omega
      have E0 : n-1=18+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short19 t C
    · have E : n=23+64*t := by omega
      have E0 : n-1=22+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short23 t C
    · have E : n=27+64*t := by omega
      have E0 : n-1=26+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short27 LM t (by omega) C
    · have E : n=35+64*t := by omega
      have E0 : n-1=34+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short35 t C
    · have E : n=39+64*t := by omega
      have E0 : n-1=38+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short39 LM t (by omega) C
    · have E : n=43+64*t := by omega
      have E0 : n-1=42+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short43 LM t (by omega) C
    · have E : n=47+64*t := by omega
      have E0 : n-1=46+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short47 LM t (by omega) C
    · have E : n=51+64*t := by omega
      have E0 : n-1=50+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short51 t C
    · have E : n=55+64*t := by omega
      have E0 : n-1=54+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short55 t C
    · have E : n=59+64*t := by omega
      have E0 : n-1=58+64*t := by omega
      rw [E0] at C
      rw [E]
      exact short59 LM t (by omega) C
end ShadowOrientedRegion68V2
