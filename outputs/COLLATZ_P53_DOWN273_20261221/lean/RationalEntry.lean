import Std
namespace RationalEntry
def tick (D n : Nat) : Nat := if n%2=0 then n/2 else (3*n+D)/2
def run (D : Nat) : Nat → Nat → Nat
  | 0,n => n
  | j+1,n => run D j (tick D n)
def odds (D : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,n => n%2 + odds D j (tick D n)

theorem run_add (D i j n : Nat) : run D (i+j) n = run D j (run D i n) := by
  induction i generalizing n with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add]; exact ih (tick D n)

theorem odds_add (D i j n : Nat) :
    odds D (i+j) n = odds D i n + odds D j (run D i n) := by
  induction i generalizing n with
  | zero => simp [run,odds]
  | succ i ih =>
    rw [Nat.succ_add]
    simp only [run,odds]
    rw [ih,Nat.add_assoc]

private theorem tick_scale (D n : Nat) (dOdd : D%2=1) :
    tick (3*D) (3*n)=3*tick D n := by
  unfold tick
  by_cases hn : n%2=0
  · have hn' : 3*n%2=0 := by omega
    rw [if_pos hn,if_pos hn']
    omega
  · have hn' : (3*n)%2≠0 := by omega
    rw [if_neg hn,if_neg hn']
    omega

private theorem scale (D : Nat) (dOdd : D%2=1) (j n : Nat) :
    run (3*D) j (3*n)=3*run D j n ∧ odds (3*D) j (3*n)=odds D j n := by
  induction j generalizing n with
  | zero => simp [run,odds]
  | succ j ih =>
    simp only [run,odds,tick_scale D n dOdd]
    obtain ⟨hl,hr⟩ := ih (tick D n)
    exact ⟨hl,by rw [hr]; omega⟩

private theorem reachOdd (D n : Nat) (hn : 0<n) :
    ∃ j w, run D j n=w ∧ odds D j n=0 ∧ w%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ne : n%2=0
    · obtain ⟨j,w,hr,ho,hp⟩ := ih (n/2) (by omega) (by omega)
      have tt : tick D n=n/2 := by simp [tick,ne]
      exact ⟨j+1,w,by simpa only [run,tt] using hr,by simpa [odds,ne,tt] using ho,hp⟩
    · exact ⟨0,n,rfl,rfl,by omega⟩

theorem powOdd (k : Nat) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem entry (k n : Nat) (hn : 0<n) :
    ∃ j g, 0<g ∧ run (3^k) j n=3^k*g ∧ odds (3^k) j n=k := by
  induction k generalizing n with
  | zero => exact ⟨0,n,hn,by simp [run],rfl⟩
  | succ k ih =>
    let D : Nat := 3^k
    have dOdd : D%2=1 := powOdd k
    have dPos : 0<D := Nat.pow_pos (by decide)
    obtain ⟨i,w,hw,hi,ho⟩ := reachOdd (3*D) n hn
    let u := (w+D)/2
    have uPos : 0<u := by unfold u; omega
    have hTick : tick (3*D) w=3*u := by
      unfold tick u
      rw [if_neg (by omega : w%2≠0)]
      omega
    obtain ⟨j,g,hg,hr,hj⟩ := ih u uPos
    have hs := scale D dOdd j u
    have pd : 3^(k+1)=3*D := by unfold D; rw [Nat.pow_succ]; ac_rfl
    refine ⟨i+(j+1),g,hg,?_,?_⟩
    · rw [pd,run_add,hw,run,hTick,hs.1,hr]
      exact (Nat.mul_assoc 3 D g).symm
    · rw [pd,odds_add,hi,hw,odds,hTick,hs.2,hj,ho]
      omega

#print axioms entry
end RationalEntry
