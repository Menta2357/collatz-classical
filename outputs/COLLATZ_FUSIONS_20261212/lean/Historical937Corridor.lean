import Historical937Prefix

namespace Historical937Corridor

open Nexo701 TernaryBridge Historical937Price

set_option maxHeartbeats 150000

private theorem sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, Nat.add_assoc]

private theorem joinRun (i j x : Nat) : run (i+j) x = run j (run i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg F ih

private theorem joinTrace (i j x : Nat) :
    trace (i+j) x = trace i x ++ trace j (run i x) := by
  induction j with
  | zero => simp [trace]
  | succ j ih => rw [Nat.add_succ, trace, ih, joinRun, trace, List.append_assoc]

private theorem join {i j x y z a b} (h : Even937.Path i x y a)
    (k : Even937.Path j y z b) : Even937.Path (i+j) x z (a++b) := by
  exact ⟨by rw [joinRun,h.1,k.1], by rw [joinTrace,h.1,h.2,k.2]⟩

private theorem evenOdd (j : Nat) :
    Even937.Path 2 (12*j+2) (9*j+2) [0,1] := by
  have h0 : (12*j+2)%2=0 := by omega
  have h1 : F (12*j+2) = 6*j+1 := by unfold F; split <;> omega
  have hp : (6*j+1)%2=1 := by omega
  have h2 : F (6*j+1) = 9*j+2 := by unfold F; split <;> omega
  exact ⟨by simp only [run,h1,h2], by simp only [trace,run,h0,h1,hp]; rfl⟩

theorem toCorridor (p r u j : Nat) (hr : 6≤r) (hu : 0<u)
    (hd : cut p+1=2^r*u) (hj : 3^(r-1)*u=4*j+1) :
    Even937.Path (r+2) (cut p) (9*j+2) (List.replicate r 1 ++ [0,1]) := by
  have he : r-1+1=r := by omega
  have e : 3^r*u=3*(3^(r-1)*u) := by
    calc
      _ = 3^(r-1+1)*u := congrArg (fun i : Nat => 3^i*u) he.symm
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have hs := TernaryReduction.oddPrefix r u hu
  have hcut : 2^r*u-1=cut p := by omega
  have hend : 3^r*u-1=12*j+2 := by rw [e,hj]; omega
  rw [hcut,hend] at hs
  exact join (show Even937.Path _ _ _ _ from hs) (evenOdd j)

private def corridorPairs : Nat → List Nat
  | 0 => []
  | k+1 => [1,0] ++ corridorPairs k

private theorem pairPath (k a : Nat) :
    Even937.Path (2*k) (2*4^k*a+1) (2*3^k*a+1) (corridorPairs k) := by
  induction k generalizing a with
  | zero => simp [Even937.Path,run,trace,corridorPairs]
  | succ k ih =>
    let b := 4^k*a
    have e1 : 2*4^(k+1)*a+1=8*b+1 := by
      have h : 2*4^(k+1)*a=8*b := by
        dsimp [b]
        rw [Nat.pow_succ]
        change _ = (2*4)*(4^k*a)
        ac_rfl
      rw [h]
    have e2 : 2*4^k*(3*a)+1=6*b+1 := by
      have h : 2*4^k*(3*a)=6*b := by
        dsimp [b]
        change _ = (2*3)*(4^k*a)
        ac_rfl
      rw [h]
    have e3 : 2*3^k*(3*a)+1=2*3^(k+1)*a+1 := by rw [Nat.pow_succ]; ac_rfl
    have f1 : F (8*b+1)=12*b+2 := by unfold F; split <;> omega
    have f2 : F (12*b+2)=6*b+1 := by unfold F; split <;> omega
    have pr1 : (8*b+1)%2=1 := by omega
    have pr2 : (12*b+2)%2=0 := by omega
    have pp : Even937.Path 2 (8*b+1) (6*b+1) [1,0] := by
      exact ⟨by simp only [run,f1,f2], by simp only [trace,run,pr1,f1,pr2]; rfl⟩
    have rest := ih (3*a)
    rw [e2,e3] at rest
    have t : 2+2*k=2*(k+1) := by omega
    rw [e1,corridorPairs,← t]
    exact join pp rest

private theorem corridorHead (a : Nat) :
    Even937.Path 1 (36*a+2) (18*a+1) [0] := by
  have hp : (36*a+2)%2=0 := by omega
  refine ⟨?_, by simp only [trace,run,hp]; rfl⟩
  change F (36*a+2)=18*a+1
  unfold F
  rw [if_pos hp]
  omega

private theorem corridorTail (b W : Nat) (hb : b%2=1) (hl : 32*W=9*b+7) :
    Even937.Path 6 (2*b+1) W [1,1,0,0,0,0] := by
  have p0 : (2*b+1)%2=1 := by omega
  have f1 : F (2*b+1)=3*b+2 := by unfold F; split <;> omega
  have p1 : (3*b+2)%2=1 := by omega
  have f2 : F (3*b+2)=16*W := by unfold F; split <;> omega
  have f3 : F (16*W)=8*W := by unfold F; split <;> omega
  have f4 : F (8*W)=4*W := by unfold F; split <;> omega
  have f5 : F (4*W)=2*W := by unfold F; split <;> omega
  have f6 : F (2*W)=W := by unfold F; split <;> omega
  have p2 : (16*W)%2=0 := by omega
  have p3 : (8*W)%2=0 := by omega
  have p4 : (4*W)%2=0 := by omega
  have p5 : (2*W)%2=0 := by omega
  exact ⟨by simp only [run,f1,f2,f3,f4,f5,f6],
    by simp only [trace,run,f1,f2,f3,f4,f5,p0,p1,p2,p3,p4,p5]; rfl⟩

theorem throughCorridor (q w W : Nat) (hq : 13≤q) (hw : w%2=1)
    (hl : 32*W=3^(q+3)*w+7) :
    Even937.Path (2*q+5) (9*(4^q*w)+2) W
      ([0] ++ corridorPairs (q-1) ++ [1,1,0,0,0,0]) := by
  cases q with
  | zero => omega
  | succ k =>
    let a := 4^k*w
    let b := 3^k*(9*w)
    have hS : 9*(4^(k+1)*w)+2=36*a+2 := by
      have e : 9*(4^(k+1)*w)=36*a := by
        dsimp [a]
        rw [Nat.pow_succ]
        change _ = (9*4)*(4^k*w)
        ac_rfl
      rw [e]
    have hA : 2*4^k*(9*w)+1=18*a+1 := by
      have e : 2*4^k*(9*w)=18*a := by
        dsimp [a]
        change _ = (2*9)*(4^k*w)
        ac_rfl
      rw [e]
    have hB : 3^(k+1+3)*w=9*b := by
      have e : k+1+3=k+4 := by omega
      rw [e,Nat.pow_add]
      dsimp [b]
      change (3^k*(9*9))*w=9*(3^k*(9*w))
      ac_rfl
    have hp : b%2=1 := by
      dsimp [b]; rw [Nat.mul_mod, Nat.pow_mod]; simp [Nat.mul_mod,hw]
    have hh := pairPath k (9*w)
    rw [hA] at hh
    have hTail : Even937.Path 6 (2*3^k*(9*w)+1) W [1,1,0,0,0,0] := by
      simpa only [b,Nat.mul_assoc] using corridorTail b W hp (hB ▸ hl)
    have clock : 1+2*k+6=2*(k+1)+5 := by omega
    rw [hS, ← clock, Nat.add_sub_cancel]
    exact join (join (corridorHead a) hh) hTail

-- The additive is indexed by the very same physical orbit as the trace.
def additive : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => if run k x % 2 = 0 then additive k x else 3*additive k x+2^k

theorem orbitBook (k x : Nat) :
    2^k*run k x = 3^((trace k x).sum)*x + additive k x := by
  induction k with
  | zero => simp [run,trace,additive]
  | succ k ih =>
    let n := run k x
    have lhs : 2^(k+1)*run (k+1) x=2^k*(2*F n) := by
      rw [Nat.pow_succ,run,Nat.mul_assoc]
    rw [lhs,trace,sum_append,additive]
    change 2^k*(2*F n)=3^((trace k x).sum+[n%2].sum)*x+
      (if n%2=0 then additive k x else 3*additive k x+2^k)
    by_cases he : n%2=0
    · have edge : 2*F n=n := by unfold F; rw [if_pos he]; omega
      simpa only [edge,he,if_true,List.sum_cons,List.sum_nil,Nat.add_zero] using ih
    · have ho : n%2=1 := by omega
      have edge : 2*F n=3*n+1 := by unfold F; rw [if_neg he]; omega
      simp only [edge,ho,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_succ,he,if_false]
      calc
        2^k*(3*n+1)=3*(2^k*n)+2^k := by
          rw [Nat.mul_add,Nat.mul_one]; congr 1; ac_rfl
        _ = (3^((trace k x).sum)*3)*x+(3*additive k x+2^k) := by
          change 3*(2^k*run k x)+2^k = _
          rw [ih,Nat.mul_add,Nat.add_assoc]
          congr 1
          ac_rfl

private theorem factorTwo (n : Nat) (hn : 0<n) :
    ∃ h d, n=2^h*d ∧ d%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨r,d,hr,hodd⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨r+1,d,by rw [Nat.pow_succ, Nat.mul_comm (2^r) 2,Nat.mul_assoc,← hr]; omega,hodd⟩
    · exact ⟨0,n,by simp,by omega⟩

theorem middle (p r u q w W : Nat) (rlo : 6≤r) (qlo : 13≤q)
    (hu : 0<u) (hw : w%2=1) (hd : cut p+1=2^r*u)
    (hj : 3^(r-1)*u=4*(4^q*w)+1) (hl : 32*W=3^(q+3)*w+7) :
    run (7+r+2*q) (cut p)=W := by
  have path := join (toCorridor p r u (4^q*w) rlo hu hd hj) (throughCorridor q w W qlo hw hl)
  have clock : 7+r+2*q=(r+2)+(2*q+5) := by omega
  rw [clock]
  exact path.1

structure Book (origin terminal clock : Nat) : Prop where
  reaches : run clock origin=terminal
  balance : 2^clock*terminal=3^((trace clock origin).sum)*origin+additive clock origin

theorem captureBooks (p r u q w W : Nat) (rlo : 6≤r) (rhi : r≤10) (qlo : 13≤q)
    (hu : u%2=1) (hw : w%2=1) (oddW : W%2=1)
    (hd : cut p+1=2^r*u) (hj : 3^(r-1)*u=4*(4^q*w)+1)
    (hl : 32*W=3^(q+3)*w+7) :
    ∃ h d M k z, 0<h ∧ W+1=2^h*d ∧ d%2=1 ∧ 0<M ∧ M<seed p ∧ M%27=20 ∧
      Book (seed p) z ((85+r+2*q)+(h+2)) ∧ Book M z k ∧
      ((M=Even937.M1 W ∧ k=h+7) ∨ (M=Even937.M2 W ∧ k=h+3)) := by
  have localPath := middle p r u q w W rlo qlo (by omega) hw hd hj hl
  have clock : 85+r+2*q=78+(7+r+2*q) := by omega
  have atW : run (85+r+2*q) (seed p)=W := by
    rw [clock,joinRun,Historical937Prefix.reachesCut,localPath]
  obtain ⟨h,d,fact,odd⟩ := factorTwo (W+1) (by omega)
  have hpos : 0<h := by
    cases h with
    | zero => simp at fact; omega
    | succ h => omega
  have phase := corridorPhase q w W qlo hl
  have bound := historicalPriceBound p r u (4^q*w) rlo rhi hd hj
  obtain ⟨M,k,Mpos,Mlt,label,meet,which⟩ :=
    Even937.historical W (seed p) h d q w (85+r+2*q) atW (by omega) hpos fact odd phase qlo bound hl
  refine ⟨h,d,M,k,run k M,hpos,fact,odd,Mpos,Mlt,label,⟨meet.symm, ?_⟩,⟨rfl,orbitBook k M⟩,which⟩
  rw [meet]
  exact orbitBook _ _

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

theorem paidByMinimality {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (p r u q w W : Nat) (rlo : 6≤r) (rhi : r≤10) (qlo : 13≤q)
    (hu : u%2=1) (hw : w%2=1) (oddW : W%2=1)
    (hd : cut p+1=2^r*u) (hj : 3^(r-1)*u=4*(4^q*w)+1)
    (hl : 32*W=3^(q+3)*w+7)
    (smaller : ∀ M, 0<M → M<seed p → M%27=20 → C M) : C (seed p) := by
  obtain ⟨h,d,M,k,z,_,_,_,Mpos,Mlt,label,original,source,_⟩ :=
    captureBooks p r u q w W rlo rhi qlo hu hw oddW hd hj hl
  have hit := (along stable k M).mp (smaller M Mpos Mlt label)
  rw [source.reaches] at hit
  apply (along stable ((85+r+2*q)+(h+2)) (seed p)).mpr
  rwa [original.reaches]

end Historical937Corridor
