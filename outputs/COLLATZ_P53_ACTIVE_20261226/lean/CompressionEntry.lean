import RepairBoth
namespace CompressionEntry
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Q19Second (z)
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

-- Equal constant AND slope on the whole progression. No convergence premise.
def Check (l x n : Nat) : Bool :=
  meet ⟨x,2^n⟩ n ⟨3^(l+1)*x-1,3^(l+1)*2^n⟩ n

theorem entry {l x n : Nat} (pos : 0<x) (ok : Check l x n=true) (w : Nat) :
    orbit (x+2^n*w) n = orbit (3^(l+1)*(x+2^n*w)-1) n := by
  have a : 0<3^(l+1)*x := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have tr := meet_sound ⟨x,2^n⟩ n ⟨3^(l+1)*x-1,3^(l+1)*2^n⟩ n ok w
  dsimp only [Prog.at] at tr
  rw [Nat.mul_add,← Nat.mul_assoc (3^(l+1)) (2^n) w,
      show 3^(l+1)*x + 3^(l+1)*2^n*w - 1 = 3^(l+1)*x-1+3^(l+1)*2^n*w by omega]
  exact tr

theorem available (l : Nat) (lo : 99≤l) (hi : l≤102) :
    ∃ x n : Nat, 0<x ∧ x%2=1 ∧ 1≤n ∧ n≤785 ∧ Check l x n=true := by
  have cases' : l=99 ∨ l=100 ∨ l=101 ∨ l=102 := by omega
  rcases cases' with rfl|rfl|rfl|rfl
  · exact ⟨161480849769765582433539168503270188380628190700849,777,by decide +kernel⟩
  · exact ⟨60262496558595624527875004319930467916895520835963832132027,785,by decide +kernel⟩
  · exact ⟨49380640284669718407192018748279265914109499019486771770857,734,by decide +kernel⟩
  · exact ⟨73642678835023730812086983414193215038574597626273311070518435,781,by decide +kernel⟩

private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl


-- Any odd seed gives a real line at every exact height H, with a nonnegative lift.
theorem crt (H x n : Nat) (pos : 0<x) (odd : x%2=1) (hn : 1≤n) :
    ∃ t₀, ∀ v : Nat, ∃ d w : Nat,
      0<d ∧ d%2=1 ∧ d=x+2^n*w ∧
      128*(2^H*d)=9*z.at (t₀+2^(7+H+n)*v)+7 := by
  obtain ⟨t,q,eq⟩ := solve (9*z.a+7) (9*z.d) (128*(2^H*x)) (7+H+n) (by decide +kernel)
  refine ⟨t, fun v => ?_⟩
  let w := q+9*z.d*v
  have ev : 2^n*w%2=0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 hn) (Nat.dvd_mul_right _ _))
  refine ⟨x+2^n*w,w,by omega,by omega,rfl,?_⟩
  have hl := line eq v
  change 128*(2^H*(x+2^n*w))=9*(z.a+z.d*(t+2^(7+H+n)*v))+7
  rw [Nat.mul_add 9,←Nat.mul_assoc 9 z.d,Nat.add_right_comm _ _ 7,hl]
  rw [Nat.mul_add (2^H),Nat.mul_add 128,Nat.pow_add 2 (7+H) n,Nat.pow_add 2 7 H]
  change 128*(2^H*x)+128*(2^H*(2^n*w))=128*(2^H*x)+128*2^H*2^n*w
  rw [Nat.mul_assoc (128*2^H),Nat.mul_assoc 128]

end CompressionEntry
