import GapSeven205Union
import GapSeven205WideRare
namespace GapSeven205WideMod3
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
theorem q0 {j : Nat} (h : Phase1107AdaptiveNet.Cut j) : j%3=0 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107AdaptiveDirect.rows.all (fun r => decide (r.a%3=0 ∧ r.d%3=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%3=0 ∧ r.d%3=0)
  unfold Phase1107AdaptiveNet.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
theorem q1 {j : Nat} (h : Phase1107OvertakeNet.Cut j) : j%3=0 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107OvertakeNet.rows.all (fun r => decide (r.a%3=0 ∧ r.d%3=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%3=0 ∧ r.d%3=0)
  unfold Phase1107OvertakeNet.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
theorem q2 {j : Nat} (h : Phase1107Bridge85Net.Cut j) : j%3=0 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107Bridge85Net.rows.all (fun r => decide (r.a%3=0 ∧ r.d%3=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%3=0 ∧ r.d%3=0)
  unfold Phase1107Bridge85Net.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
theorem q3 {j : Nat} (h : Phase1107Reuse85Net.Cut j) : j%3=0 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107Reuse85Net.rows.all (fun r => decide (r.a%3=0 ∧ r.d%3=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%3=0 ∧ r.d%3=0)
  unfold Phase1107Reuse85Net.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
theorem q4 {j : Nat} (h : Phase1107Early412Net.Cut j) : j%3=0 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107Early412Net.rows.all (fun r => decide (r.a%3=0 ∧ r.d%3=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%3=0 ∧ r.d%3=0)
  unfold Phase1107Early412Net.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
theorem d1107 {j : Nat} (h : Every1107Net.Cut j) : j%3=0 := by
  obtain ⟨q,rfl,_,_,_⟩ := h
  unfold Phase1107Physical.a
  omega
theorem newPh {j : Nat} (h : GapSevenPortNet.Cut j) : j%2048=85 ∨ j%3=0 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  all_goals omega
theorem cutPh {j : Nat} (h : GapSevenUnion103.Cut j) : j%2048=85 ∨ j%3=0 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  all_goals omega
theorem a85 {j : Nat} (h : Joint73_1107_85.Cut85 j) : j%2048=85 := by
  obtain ⟨r, mem, t, rfl⟩ := h
  have hc : Joint73_1107_85.rows.all (fun r => decide (r.a%2048=85 ∧ r.d%2048=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%2048=85 ∧ r.d%2048=0)
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
theorem shadow {j : Nat} (h : Phase85ShadowNet.Cut j) : j%2048=85 := by
  obtain ⟨t,rfl⟩ := h
  unfold Phase85ShadowNet.b
  omega
theorem d85 {j : Nat} (h : Every85Net.Cut j) : j%2048=85 := by
  obtain ⟨q,rfl,_,_⟩ := h
  unfold Phase85Physical.a
  omega

private def phases (r : Nat×Nat) : Bool :=
  (decide (r.1%2048=85) && decide (r.2%2048=0)) ||
  (decide (r.1%3=0) && decide (r.2%3=0))
private theorem rowsPhase : GapSeven205Union.rows.all phases=true := by decide +kernel
theorem cut205 {j : Nat} (h : GapSeven205Union.Cut j) : j%2048=85 ∨ j%3=0 := by
  obtain ⟨r,hr,t,rfl⟩ := h
  have e := List.all_eq_true.mp rowsPhase r hr
  unfold phases at e
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨hb,hd⟩ | ⟨hb,hd⟩
  · left; rw [Nat.add_mod,Nat.mul_mod,hb,hd]; simp
  · right; rw [Nat.add_mod,Nat.mul_mod,hb,hd]; simp

theorem leaf (ext : GapSeven205Union.Exterior) {j : Nat}
    (h73 : j%2048≠73) (h85 : j%2048≠85) (h3 : j%3≠0)
    (hw : ¬ Phase1107GuardedCandidate.Cut j)
    (hl : Live j) (ha : ¬R107Adaptive.Added135 j) (h51 : j%2048≠51)
    (h1569 : j%2048≠1569) (hr : ¬Phase829.Removed j) : Transfer j :=
  ext j hl ha h51 h1569 hr h73 hw
    (fun h => h85 (a85 h)) (fun h => h3 (q0 h)) (fun h => h85 (shadow h))
    (fun h => h3 (q1 h)) (fun h => h3 (q2 h)) (fun h => h3 (q3 h))
    (fun h => h3 (q4 h)) (fun h => h3 (d1107 h)) (fun h => h85 (d85 h))
    (fun h => (newPh h).elim h85 h3) (fun h => (cutPh h).elim h85 h3) (fun h => (cut205 h).elim h85 h3)

#print axioms leaf
end GapSeven205WideMod3
