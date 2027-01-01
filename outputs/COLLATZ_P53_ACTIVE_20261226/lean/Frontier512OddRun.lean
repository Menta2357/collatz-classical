import Init
namespace Frontier512OddRun

def F (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def G (n : Nat) := 3*n+2
def run : Nat → Nat → Nat
  | 0,n => n
  | h+1,n => F (run h n)

theorem odd_step (n : Nat) (h : n%2=1) : F (G n)=G (F n) := by
  have hh : G n%2≠0 := by unfold G; omega
  unfold F
  rw [if_neg hh,if_neg (by omega : n%2≠0)]
  unfold G
  omega

theorem oddPrefix (h n : Nat) (g : ∀ i<h, run i n%2=1) :
    run h (G n)=G (run h n) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change F (run h (G n))=G (F (run h n))
    rw [ih (fun i hi => g i (by omega))]
    exact odd_step _ (g h (by omega))

theorem direct_exit (n : Nat) (h : n%4=2) : F (F (G n))=F (F n) := by
  have h0 : n%2=0 := by omega
  have hg : G n%2=0 := by unfold G; omega
  have h1 : n/2%2≠0 := by omega
  have h2 : (G n/2)%2=0 := by unfold G; omega
  unfold F
  rw [if_pos hg,if_pos h0,if_pos h2,if_neg h1]
  unfold G
  omega

theorem other_exit (n : Nat) (h : n%4=0) :
    F (F (G n))=9*(n/4)+2 ∧ F (F n)=n/4 := by
  have h0 : n%2=0 := by omega
  have hg : G n%2=0 := by unfold G; omega
  have h1 : n/2%2=0 := by omega
  have h2 : (G n/2)%2≠0 := by unfold G; omega
  unfold F
  rw [if_pos hg,if_pos h0,if_neg h2,if_pos h1]
  unfold G
  omega

theorem direct_after_prefix (h n : Nat) (g : ∀ i<h, run i n%2=1) (exit : run h n%4=2) :
    run (h+2) (G n)=run (h+2) n := by
  change F (F (run h (G n)))=F (F (run h n))
  rw [oddPrefix h n g]
  exact direct_exit _ exit

#print axioms direct_after_prefix
#print axioms other_exit
end Frontier512OddRun
