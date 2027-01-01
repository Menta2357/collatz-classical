import R370RegionCheap
namespace R370RegionReverse
open R370GlobalLeastHard
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut shortcut_odd)
open CollatzCharacterBridge.CoberturaV4Kernel (two_pow_converges C_step)
set_option maxHeartbeats 1500000

def n (k : Nat) := 4095+4096*k
def q (k : Nat) := 32762+32768*k
def w (k : Nat) := 2915+2916*k

theorem reverse_books (k : Nat) :
    X (q k)=2^4*shortcut (n k) ∧
    orbit (Y (q k)) 15=orbit (w k) 2 := by
  constructor
  · have h := shortcut_odd (x:=n k) (by unfold n;omega)
    unfold X q n at *
    norm_num
    omega
  · have hy : Y (q k)=884594+2^15*(27*k) := by unfold Y q; norm_num; omega
    have hw : w k=2915+2^2*(729*k) := by unfold w;norm_num;omega
    have a := (cylinder 884594 15 (27*k)).1
    have b := (cylinder 2915 2 (729*k)).1
    rw [hy,hw,a,b]
    norm_num [show orbit 884594 15=6560 by decide,show TerrasClock.oddCount 884594 15=5 by decide,
      show orbit 2915 2=6560 by decide,show TerrasClock.oddCount 2915 2=2 by decide]
    omega

theorem high_reverse (k v : Nat) (small : ∀ j<v,¬Hard j)
    (price : 8*(n k+1)≤v)
    (lower : ∀ m<n k,0<m→Converges m) : Converges (n k) := by
  classical
  have pq : q k<v := by unfold q n at *;omega
  have wh : Converges (w k) := lower _ (by unfold w n;omega) (by unfold w;omega)
  have joined : Joined (X (q k)) (Y (q k)) := not_not.mp (small _ pq)
  obtain ⟨s,t,e⟩ := joined
  have hy : Converges (Y (q k)) := by
    apply (converges_shift _ 15).mp
    rw [(reverse_books k).2]
    exact (converges_shift _ 2).mpr wh
  have hx : Converges (X (q k)) := by
    apply (converges_shift _ s).mp
    rw [e]
    exact (converges_shift _ t).mpr hy
  rw [(reverse_books k).1] at hx
  exact (C_step _).mp ((two_pow_converges 4 _).mp hx)
end R370RegionReverse
