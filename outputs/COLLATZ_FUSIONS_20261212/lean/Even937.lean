import TernaryReduction
namespace Even937
open Nexo701 TernaryBridge

def M1 (W : Nat) := (32*W-70)/9
def M2 (W : Nat) := 2*W+1
def Path (k n z : Nat) (word : List Nat) := run k n=z ∧ trace k n=word

private theorem appendPath {k j n x z a b} (p : Path k n x a) (q : Path j x z b) :
    Path (k+j) n z (a++b) := by
  have appendRun (i : Nat) : run (k+i) n = run i (run k n) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg F ih
  have appendTrace (i : Nat) : trace (k+i) n = trace k n ++ trace i (run k n) := by
    induction i with
    | zero => simp [trace]
    | succ i ih => rw [Nat.add_succ, trace, ih, appendRun, trace, List.append_assoc]
  obtain ⟨pv,pt⟩ := p
  obtain ⟨qv,qt⟩ := q
  exact ⟨by rw [appendRun,pv,qv], by rw [appendTrace,pv,pt,qt]⟩

theorem sources (W : Nat) (hw : W ≥ 23) (hg : W%243=23) :
    0<M2 W ∧ M2 W<M1 W ∧ M1 W%27=20 ∧ M2 W%27=20 := by
  unfold M1 M2
  omega

theorem prefix6 (W : Nat) (hg : W%243=23) (odd : W%2=1) :
    Path 6 (M1 W) ((W-1)/2) [0,1,0,0,0,1] := by
  let k := W/486
  have we : W=23+486*k := by dsimp [k]; omega
  rw [we]
  have h0 : run 0 (M1 (23+486*k)) = 74+1728*k := by unfold run M1; omega
  have p0 : run 0 (M1 (23+486*k))%2=0 := by rw [h0]; omega
  have h1 : run 1 (M1 (23+486*k)) = 37+864*k := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (M1 (23+486*k))%2=1 := by rw [h1]; omega
  have h2 : run 2 (M1 (23+486*k)) = 56+1296*k := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (M1 (23+486*k))%2=0 := by rw [h2]; omega
  have h3 : run 3 (M1 (23+486*k)) = 28+648*k := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (M1 (23+486*k))%2=0 := by rw [h3]; omega
  have h4 : run 4 (M1 (23+486*k)) = 14+324*k := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (M1 (23+486*k))%2=0 := by rw [h4]; omega
  have h5 : run 5 (M1 (23+486*k)) = 7+162*k := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (M1 (23+486*k))%2=1 := by rw [h5]; omega
  have h6 : run 6 (M1 (23+486*k)) = 11+243*k := by rw [run,h5]; unfold F; split <;> omega
  exact ⟨by rw [h6]; omega, by simp only [trace,p0,p1,p2,p3,p4,p5] <;> rfl⟩

private theorem ee (n : Nat) (h : n%4=0) : Path 2 n (n/4) [0,0] := by
  unfold Path
  simp only [run,trace,List.nil_append,List.cons_append,List.cons.injEq,and_true]
  unfold F
  split <;> split <;> omega
private theorem eo (n : Nat) (h : n%4=2) : Path 2 n ((3*n+2)/4) [0,1] := by
  unfold Path
  simp only [run,trace,List.nil_append,List.cons_append,List.cons.injEq,and_true]
  unfold F
  split <;> split <;> omega

theorem paths (W h d : Nat) (hh : 0<h) (hf : W+1=2^h*d) (hd : d%2=1) (hg : W%243=23) :
    let A := 3^h*d-1
    Path h W A (List.replicate h 1) ∧
    ((A%4=0 ∧ Path (h+7) (M1 W) (A/4) ([0,1,0,0,0,1]++List.replicate (h-1) 1++[0,1]) ∧
        Path (h+2) W (A/4) (List.replicate h 1++[0,0])) ∨
     (A%4=2 ∧ Path (h+3) (M2 W) ((3*A+2)/4) (List.replicate (h+1) 1++[0,0]) ∧
        Path (h+2) W ((3*A+2)/4) (List.replicate h 1++[0,1]))) := by
  cases h with
  | zero => omega
  | succ k =>
    let b := 3^k*d
    have bp : b%2=1 := by dsimp [b]; rw [Nat.mul_mod,Nat.pow_mod,hd]; simp
    have e : 3^(k+1)*d=3*b := by dsimp [b]; rw [Nat.pow_succ]; ac_rfl
    have e2 : 2^(k+1)*d=2*(2^k*d) := by rw [Nat.pow_succ]; ac_rfl
    have p := TernaryReduction.oddPrefix (k+1) d (by omega)
    have ew : 2^(k+1)*d-1=W := by omega
    rw [ew,e] at p
    dsimp only
    rw [e]
    refine ⟨p, ?_⟩
    by_cases z : (3*b-1)%4=0
    · left
      have short := TernaryReduction.oddPrefix k d (by omega)
      have sw : 2^k*d-1=(W-1)/2 := by omega
      rw [sw] at short
      have q : Path k ((W-1)/2) (b-1) (List.replicate k 1) := short
      have tail := eo (b-1) (by omega)
      have endeq : (3*(b-1)+2)/4=(3*b-1)/4 := by omega
      rw [endeq] at tail
      have path := appendPath (appendPath (prefix6 W hg (by omega)) q) tail
      have clock : 6+k+2=k+1+7 := by omega
      rw [clock] at path
      exact ⟨z,path,appendPath (show Path _ _ _ _ from p) (ee _ z)⟩
    · right
      have zz : (3*b-1)%4=2 := by omega
      have long := TernaryReduction.oddPrefix (k+2) d (by omega)
      have el : 2^(k+2)*d=2*(2^(k+1)*d) := by rw [Nat.pow_succ]; ac_rfl
      have er : 3^(k+2)*d=9*b := by dsimp [b]; rw [Nat.pow_succ,Nat.pow_succ]; change _=(3*3)*(3^k*d); ac_rfl
      have sm : 2^(k+2)*d-1=M2 W := by unfold M2; omega
      rw [sm,er] at long
      have path := appendPath (show Path _ _ _ _ from long) (ee (9*b-1) (by omega))
      have endeq : (9*b-1)/4=(3*(3*b-1)+2)/4 := by omega
      rw [endeq] at path
      exact ⟨zz,path,appendPath (show Path _ _ _ _ from p) (eo _ zz)⟩

theorem growth (q : Nat) (hq : 13 ≤ q) : 12*3^q ≤ 4^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ]
    omega

theorem margin (W Y q w : Nat) (hq : 13≤q) (bound : 4^q*w<4*Y)
    (link : 32*W=3^(q+3)*w+7) : M1 W=3^(q+1)*w-7 ∧ M1 W<Y := by
  have h := Nat.mul_le_mul_right w (growth q hq)
  have eq (k : Nat) : 3^(q+k)*w=3^k*(3^q*w) := by rw [Nat.pow_add]; ac_rfl
  rw [eq 3] at link
  rw [eq 1]
  change 32*W=27*(3^q*w)+7 at link
  rw [Nat.mul_assoc] at h
  unfold M1
  omega

theorem historical (W Y h d q w prefixLen : Nat) (admission : run prefixLen Y=W)
    (hw : 23≤W) (hh : 0<h) (hf : W+1=2^h*d) (hd : d%2=1) (hg : W%243=23)
    (hq : 13≤q) (bound : 4^q*w<4*Y) (link : 32*W=3^(q+3)*w+7) :
    ∃ M k, 0<M ∧ M<Y ∧ M%27=20 ∧ run k M=run (prefixLen+(h+2)) Y ∧
      ((M=M1 W ∧ k=h+7) ∨ (M=M2 W ∧ k=h+3)) := by
  obtain ⟨pos,lt,g1,g2⟩ := sources W hw hg
  have my := (margin W Y q w hq bound link).2
  have adm (j : Nat) : run (prefixLen+j) Y=run j W := by
    induction j with
    | zero => exact admission
    | succ j ih => exact congrArg F ih
  rw [adm]
  obtain ⟨_,a|b⟩ := paths W h d hh hf hd hg
  · obtain ⟨_,p,t⟩ := a
    exact ⟨_,_,by omega,my,g1,p.1.trans t.1.symm,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨_,p,t⟩ := b
    exact ⟨_,_,pos,by omega,g2,p.1.trans t.1.symm,Or.inr ⟨rfl,rfl⟩⟩
end Even937
