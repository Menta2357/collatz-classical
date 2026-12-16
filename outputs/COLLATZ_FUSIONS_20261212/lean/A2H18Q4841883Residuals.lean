import A2H18Q4841883

namespace CollatzCharacterBridge.A2H18Q4841883Residuals

open StagedCylinder (Segment compose)
open A2FirstCrossingFusion (Paid HitsBelow)
open FixedSourceRun (Ones)
open A2Header (Physical)

set_option maxHeartbeats 1000000

private theorem edge {x y a : Nat} (xp : 0<x) (xo : x%2=1)
    (yp : 0<y) (yo : y%2=1) (ha : 1≤a) (h : 3*x+1=2^a*y) :
    Segment x y 1 a 1 :=
  ⟨Physical.edge xp xo yp yo ha h,h.symm⟩

private theorem bound_at {X Y n e C h : Nat} (hist : Segment X Y n e C)
    (hmin : h≤e) : 2^h*Y≤3^n*X+C := by
  have hm := Nat.mul_le_mul_right Y
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hmin)
  rwa [hist.book] at hm

/-- For the three weak prefixes, either find a physical crossing by 107
    or return the two actual valuations with an exact accumulated book. -/
theorem two_step_cut {N L Y B C s : Nat} (origin : Segment N L 100 158 B)
    (init : Segment L Y 5 s C) (large : 3271963≤L)
    (so : s=6 ∨ s=7) (smallCost : C≤319) (yo : Y%2=1) :
    (∃ X len a D, Segment L X len a D ∧ HitsBelow L L len ∧
      Segment N X (100+len) (158+a) (3^len*B+2^158*D)) ∨
    (∃ d e, 1≤d ∧ 1≤e ∧
      3*Y+1=2^d*step Y ∧ 3*step Y+1=2^e*step (step Y) ∧
      s+d≤9 ∧ s+d+e≤11 ∧
      Segment N (step (step Y)) 107 (158+(s+d+e))
        (3^7*B+2^158*(3*(3*C+2^s)+2^(s+d)))) := by
  obtain ⟨d,dp,df⟩ := P5R3S5.actual_step_factor Y yo
  obtain ⟨e,ep,ef⟩ := P5R3S5.actual_step_factor (step Y) (step_odd Y)
  have first : Segment L (step Y) 6 (s+d) (3*C+2^s) := by
    have yp : 0<Y := by omega
    simpa only [Nat.pow_one,Nat.mul_one] using
      compose init (P5R3S5.step_segment Y d yp yo dp df)
  have hit {X len a D : Nat} (path : Segment L X len a D) (lower : X<L) :
      ∃ X len a D, Segment L X len a D ∧ HitsBelow L L len ∧
        Segment N X (100+len) (158+a) (3^len*B+2^158*D) :=
    ⟨X,len,a,D,path,⟨len,Nat.le_refl _,by
      rw [A2Header.physical_endpoint path.physical]
      exact lower⟩,compose origin path⟩
  have sPow : 2^s≤128 := by rcases so with h | h <;> rw [h] <;> decide
  by_cases top : 10≤s+d
  · have hb := bound_at first top
    change 1024*step Y≤729*L+(3*C+2^s) at hb
    exact Or.inl (hit first (by omega))
  · have second : Segment L (step (step Y)) 7 (s+d+e)
        (3*(3*C+2^s)+2^(s+d)) := by
      simpa only [Nat.pow_one,Nat.mul_one] using
        compose first (P5R3S5.step_segment _ e (step_pos Y) (step_odd Y) ep ef)
    by_cases cap : 12≤s+d+e
    · have hb := bound_at second cap
      change 4096*step (step Y)≤2187*L+(3*(3*C+2^s)+2^(s+d)) at hb
      have pd : 2^(s+d)≤512 :=
        Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : s+d≤9)
      exact Or.inl (hit second (by omega))
    · exact Or.inr ⟨d,e,dp,ep,df,ef,by omega,by omega,compose origin second⟩

private theorem sync_ones {Y w r : Nat} (align : Y=3*w+2) (wo : w%2=1)
    (run : Ones Y r) : Ones w r ∧ orbit Y r=3*orbit w r+2 := by
  induction r with
  | zero => exact ⟨fun i hi => by omega,align⟩
  | succ r ih =>
    obtain ⟨sync,half⟩ := ih (fun i hi => run i (by omega))
    let S := orbit w r
    let F := (3*S+1)/2
    have hS : S%2=1 := orbit_odd w wo r
    have old := run r (Nat.lt_succ_self r)
    rw [half] at old
    have oddOutput := orbit_odd Y (by omega : Y%2=1) (r+1)
    have good : 3*S+1=2*F ∧ F%2=1 ∧ 0<F ∧ orbit Y (r+1)=3*F+2 := by
      change 3*(3*S+2)+1=2*orbit Y (r+1) at old
      dsimp [F]
      omega
    have path : Segment S F 1 1 1 := edge (by omega) hS good.2.2.1 good.2.1
      (by decide) (by simpa using good.1)
    have eLocal : orbit S 1=F := A2Header.physical_endpoint path.physical
    have sEq : orbit w (r+1)=F := by
      change step S=F
      exact eLocal
    refine ⟨?_,by rw [sEq]; exact good.2.2.2⟩
    intro i hi
    by_cases before : i<r
    · exact sync i before
    · have equal : i=r := by omega
      rw [equal,sEq]
      exact good.1

/-- Backward start: scale the state plus one by a third, then carry its
    own book through all the ones and the different two-edge rupture. -/
theorem third_capture {N Y j S B r d : Nat} (origin : Segment N Y j S B)
    (yp : 5≤Y) (yo : Y%2=1) (ym : Y%3=2) (height : Y<3*N+2)
    (run : Ones Y r) (hd : 3≤d)
    (factor : 3*orbit Y r+1=2^d*orbit Y (r+1)) : Paid N := by
  let w := (Y+1)/3-1
  have hw : Y=3*w+2 ∧ 0<w ∧ w%2=1 ∧ w<N := by dsimp [w]; omega
  obtain ⟨copy,align⟩ := sync_ones hw.1 hw.2.2.1 run
  let X := orbit Y r
  let U := orbit w r
  let Z := orbit Y (r+1)
  let F := (3*U+1)/4
  have shape : X=3*U+2 := align
  have phase : X%8=5 := FixedSourceRun.phase_from_real_break X d Z hd factor
  have reserve : U%8=1 := by omega
  have fbook : 3*U+1=4*F ∧ 0<F ∧ F%2=1 := by dsimp [F]; omega
  have zh : 0<Z := orbit_pos Y (by omega) _
  have zo : Z%2=1 := orbit_odd Y yo _
  have finish : 3*F+1=2^(d-2)*Z := by
    apply Nat.mul_left_cancel (by decide : 0<4)
    calc
      4*(3*F+1) = 3*X+1 := by omega
      _ = 2^d*Z := factor
      _ = 4*(2^(d-2)*Z) := by
        have scale : (2:Nat)^d=2^(d-2)*4 := by
          calc
            2^d = 2^((d-2)+2) := congrArg (fun a : Nat => 2^a) (by omega)
            _ = 2^(d-2)*4 := Nat.pow_add 2 (d-2) 2
        rw [scale]
        change (2^(d-2)*4)*Z=4*(2^(d-2)*Z)
        ac_rfl
  have sourceFirst : Segment U F 1 2 1 := edge (orbit_pos _ hw.2.1 _)
    (orbit_odd _ hw.2.2.1 _) fbook.2.1 fbook.2.2 (by decide) fbook.1
  have sourceLast : Segment F Z 1 (d-2) 1 :=
    edge fbook.2.1 fbook.2.2 zh zo (by omega) finish
  have ownLast : Segment X Z 1 d 1 :=
    edge (orbit_pos _ (by omega : 0<Y) _) (orbit_odd _ yo _) zh zo (by omega) factor
  have own := compose (compose origin (A2HalfAdaptive.ones_segment Y r (by omega) yo run)) ownLast
  have aux := compose (compose (A2HalfAdaptive.ones_segment w r hw.2.1 hw.2.2.1 copy)
    sourceFirst) sourceLast
  exact Or.inr ⟨w,Z,_,_,_,_,_,_,hw.2.1,hw.2.2.1,hw.2.2.2,zh,zo,own,aux⟩

private theorem case21_height {N Q L Y : Nat}
    (lbook : 262144*L=177147*Q+420871) (ybook : 128*Y=243*L+319)
    (qcut : 8*Q<18*N+9) (large : 3271963≤L) (window : L<2*N+1) :
    Y<3*N+2 := by
  have nLarge : 1000≤N := by
    clear lbook ybook qcut
    omega
  have qScaled := Nat.mul_lt_mul_of_pos_left qcut (by decide : 0<(177147:Nat))
  have scaled : 2097152*L<3188646*N+4961291 := by
    clear ybook qcut large window nLarge
    omega
  have lheight : 16*L≤25*N := by
    clear lbook ybook qcut large window qScaled
    omega
  clear lbook qcut large window qScaled scaled nLarge
  omega

/-- Exact adaptive disjunction for (2,1).  The surviving rupture at 2
    returns its physical book, without inferring eventual payment. -/
theorem case21_adaptive {N Q L Y B : Nat} (origin : Segment N L 100 158 B)
    (toL : Segment Q L 11 18 420871) (tail : Segment L Y 5 7 319)
    (qcut : 8*Q<18*N+9) (large : 3271963≤L) (window : L<2*N+1) (yo : Y%2=1) :
    Paid N ∨ ∃ r, Ones Y r ∧ 3*orbit Y r+1=4*orbit Y (r+1) ∧
      Segment N (orbit Y (r+1)) (105+r+1) (165+r+2)
        (3*(3^r*(3^5*B+2^158*319)+2^165*(3^r-2^r))+2^(165+r)) := by
  have lbook : 262144*L=177147*Q+420871 := toL.book
  have ybook : 128*Y=243*L+319 := tail.book
  have height : Y<3*N+2 := case21_height lbook ybook qcut large window
  have yp : 5≤Y := by
    clear origin toL tail height qcut lbook window yo
    omega
  have ym : Y%3=2 := by
    clear origin toL tail height qcut lbook window yo
    omega
  have whole : Segment N Y 105 165 (3^5*B+2^158*319) := compose origin tail
  have ypos : 0<Y := Nat.lt_of_lt_of_le (by decide : 0<5) yp
  obtain ⟨r,d,run,db,fact⟩ := A2HalfAdaptive.first_break Y yo
  by_cases weak : d=2
  · rw [weak] at fact
    have last : Segment (orbit Y r) (orbit Y (r+1)) 1 2 1 :=
      edge (orbit_pos _ ypos _) (orbit_odd _ yo _)
        (orbit_pos _ ypos _) (orbit_odd _ yo _) (by decide) fact
    exact Or.inr ⟨r,run,fact,by
      simpa only [Nat.pow_one,Nat.mul_one] using compose
        (compose whole (A2HalfAdaptive.ones_segment Y r ypos yo run)) last⟩
  · have strong : 3≤d := Nat.lt_of_le_of_ne db (Ne.symm weak)
    exact Or.inl (third_capture whole yp yo ym height run strong fact)

end CollatzCharacterBridge.A2H18Q4841883Residuals
