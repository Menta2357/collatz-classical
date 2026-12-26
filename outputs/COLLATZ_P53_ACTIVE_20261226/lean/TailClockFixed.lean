import TailR38P28Scope
namespace TailClockFixed
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open P53Balance (newRank weights522)
open A1563Clock (a97 a81 a78)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
private theorem cheaper (p root : Prog) (t : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1) (ba : p.a<root.a) (bd : p.d≤root.d) : newRank (p.at t)<newRank (root.at t) := by
  have hi := AutoRank.upper weights522 p.a p.d t
  rw [wt] at hi
  have hi' := Nat.mul_le_mul_right (2*p.at t+1) hi
  rw [Nat.one_mul] at hi'
  have lo := Nat.mul_le_mul_right (2*root.at t+1) (show 1≤AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have sb : p.at t<root.at t := Nat.add_lt_add_of_lt_of_le ba (Nat.mul_le_mul_right t bd)
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le (by omega) lo)
private theorem change81 (v : Nat) (ih : ∀ j, newRank j<newRank (a81 v) → Transfer j) : Transfer (a81 v) := by
  let root : Prog := ⟨2399913424688983310644763,2417851639229258349412352⟩
  let p : Prog := ⟨343252390911173086669,345818039724285974784⟩
  have he : a81 v=root.at v := by rfl
  have tr := ih (p.at v) (by rw [he]; exact cheaper p root v (by decide +kernel) (by decide) (by decide))
  rw [he]
  intro hx
  have m0 := shift_meet (xp root) 81 (xp p) 8 (by decide +kernel) v
  have m1 := shift_meet (yp p) 4 (yp root) 77 (by decide +kernel) v
  rw [xp_at,xp_at] at m0
  rw [yp_at,yp_at] at m1
  exact m1 (tr (m0 hx))
private theorem ascend78 (v : Nat) (ih : ∀ j, newRank j<newRank (a78 v) → Transfer j) : Transfer (a78 v) := by
  let root : Prog := ⟨130029604858412688258587,604462909807314587353088⟩
  let p : Prog := ⟨176334154517560467455,819716834902011199488⟩
  let q : Prog := ⟨1114606013740629127620,5181419993454688075776⟩
  have he : a78 v=root.at v := by rfl
  have tr0 := ih (p.at v) (by rw [he]; exact cheaper p root v (by decide +kernel) (by decide) (by decide))
  have tr1 := ih (q.at v) (by rw [he]; exact cheaper q root v (by decide +kernel) (by decide) (by decide))
  rw [he]
  intro hx
  have m0 := shift_meet (xp root) 78 (xp p) 13 (by decide +kernel) v
  have m1 := shift_meet (yp p) 0 (xp q) 9 (by decide +kernel) v
  have m2 := shift_meet (yp q) 22 (yp root) 78 (by decide +kernel) v
  rw [xp_at,xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at,yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hx))))
private theorem exit (n : Nat) (free : A1563Clock.Free (A1563ReturnChain.z n))
    (ih : ∀ j, newRank j<newRank (A1563ReturnChain.a n) → Transfer j) : Transfer (A1563ReturnChain.a n) := by
  rcases free with ⟨_,bad⟩|⟨guard,_⟩
  · unfold A1563ReturnChain.z at bad; simp only [Nat.reducePow] at bad; omega
  · have g : (5763+1298*(n%4096))%8192=5763 := by
      have he : A1563ReturnChain.z n=14873716466177667+33354363399333138*(n%4096)+ (33354363399333138*4096)*(n/4096) := by
        unfold A1563ReturnChain.z; simp only [Nat.reducePow]; omega
      rw [he] at guard
      have step : (33354363399333138*4096*(n/4096))%8192=0 := by
        rw [show (33354363399333138:Nat)*4096=8192*16677181699666569 by decide,Nat.mul_assoc,Nat.mul_mod_right]
      rw [Nat.add_mod,step,Nat.add_zero,Nat.mod_mod,Nat.add_mod,Nat.mul_mod,
        show (14873716466177667:Nat)%8192=5763 by decide,
        show (33354363399333138:Nat)%8192=1298 by decide] at guard
      have hn : n%4096%8192=n%4096 := Nat.mod_eq_of_lt (by omega)
      rw [hn] at guard
      omega
    have check : ∀ x : Fin 4096, (5763+1298*x.val)%8192=5763 → x.val=0 := by decide +kernel
    have gn : n%4096=0 := check ⟨n%4096,Nat.mod_lt _ (by decide)⟩ g
    let q := n/4096
    have eq : n=4096*q := by unfold q; omega
    rw [eq] at ih ⊢
    let root : Prog := ⟨65807675665483609627,604462909807314587353088⟩
    let p : Prog := ⟨29747432932355335,273238944967337066496⟩
    have he : A1563ReturnChain.a (4096*q)=root.at q := by
      unfold A1563ReturnChain.a Prog.at root; simp only [Nat.reducePow]; omega
    have tr := ih (p.at q) (by rw [he]; exact cheaper p root q (by decide +kernel) (by decide) (by decide))
    rw [he]
    intro hx
    have m0 := shift_meet (xp root) 70 (xp p) 5 (by decide +kernel) q
    have m1 := shift_meet (yp p) 9 (yp root) 74 (by decide +kernel) q
    rw [xp_at,xp_at] at m0
    rw [yp_at,yp_at] at m1
    exact m1 (tr (m0 hx))
private theorem weight1563 (i : Nat) (ph : i%2048=1563) : AutoRank.wt weights522 i=1 := by
  have eq : i=1563+2048*(i/2048) := by omega
  have hi := AutoRank.upper weights522 1563 2048 (i/2048)
  rw [show AutoRank.high weights522 1563 2048=1 by decide +kernel] at hi
  rw [←eq] at hi
  exact Nat.le_antisymm hi (AutoRank.baseBound _ _)

theorem branch (i : Nat) (h : A1563Clock.Hit i)
    (ih : ∀ j, newRank j<newRank i → Transfer j) : Transfer i := by
  cases h with
  | direct v => exact A1563Clock.transfer97 v
  | change v => exact change81 v ih
  | ascend v => exact ascend78 v ih
  | exit n h => exact exit n h ih
  | via n h =>
    apply A1563ReturnChain.transferViaZ
    apply ih
    have wt := weight1563 _ (A1563Clock.support h)
    have lb := Nat.mul_le_mul_right (2*A1563ReturnChain.a n+1) (show 1≤AutoRank.wt weights522 (A1563ReturnChain.a n) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at lb
    unfold newRank AutoRank.rank
    rw [wt,Nat.one_mul]
    exact Nat.lt_of_lt_of_le (by have g := A1563ReturnChain.z_below_a n; omega) lb
#print axioms branch
end TailClockFixed
