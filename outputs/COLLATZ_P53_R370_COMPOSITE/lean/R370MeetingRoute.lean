import R370ReturnTail

namespace R370MeetingRoute
open R370Multi
open R370FiniteWalk (Word)
open R370PotentialDrift
open R370PotentialTree
open R370UnboundedExcursion

def run : State → Word → State
  | q,[] => q
  | q,b::w => run (child q b.toNat) w

theorem run_append (q : State) (w v : Word) :
    run q (w++v)=run (run q w) v := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,run]; exact ih _

theorem even0 (b : Nat) (h : b%2=0) :
    child ⟨0,(b:Int)⟩ 0=⟨0,((b/2:Nat):Int)⟩ := by
  have he : second ⟨0,(b:Int)⟩ 0=0 := by unfold second; simp; omega
  unfold child; dsimp only
  rw [he]; norm_num [num,p,normalize]
  omega

theorem odd0 (b : Nat) (h : b%2=1) :
    child ⟨0,(b:Int)⟩ 0=⟨1,(((3*b+1)/2:Nat):Int)⟩ := by
  have he : second ⟨0,(b:Int)⟩ 0=1 := by unfold second; simp; omega
  unfold child; dsimp only
  rw [he]; norm_num [num,p,normalize]

theorem even1 (b : Nat) (h : b%2=0) :
    child ⟨1,(b:Int)⟩ 0=⟨1,((b/2:Nat):Int)⟩ := by
  have he : second ⟨1,(b:Int)⟩ 0=0 := by unfold second; simp; omega
  unfold child; dsimp only
  rw [he]; norm_num [num,p,normalize]

theorem odd1 (b : Nat) (h : b%2=1) :
    child ⟨1,(b:Int)⟩ 1=⟨0,(((b-1)/2:Nat):Int)⟩ := by
  have he : second ⟨1,(b:Int)⟩ 1=0 := by unfold second; simp; omega
  unfold child; dsimp only
  rw [he]; norm_num [num,p,normalize]
  rw [if_neg (by omega : ¬((b:Int)-1)/2<0)]
  congr 1
  omega

-- Explicit finite halving route at d=1 before the final odd-to-zero move.
theorem one_to_zero (b : Nat) (hp : 0<b) :
    ∃ (w : Word) (c : Nat),
      w.length≤b ∧ 0<w.length ∧ 2*c+1≤b ∧
      run ⟨1,(b:Int)⟩ w=⟨0,(c:Int)⟩ := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b%2=0
    · have hhalf : 0<b/2 := by omega
      obtain ⟨w,c,hl,hpos,hc,hr⟩ := ih (b/2) (by omega) hhalf
      refine ⟨false::w,c,?_,?_,?_,?_⟩
      · simp; omega
      · simp
      · omega
      · simp only [run,Bool.toNat_false,even1 b h,hr]
    · have hh : b%2=1 := by omega
      refine ⟨[true],(b-1)/2,?_,?_,?_,?_⟩
      · simp; omega
      · decide
      · omega
      · simp only [run,Bool.toNat_true,odd1 b hh]

theorem zero_shrink (b : Nat) (hp : 0<b) :
    ∃ (w : Word) (c : Nat),
      0<w.length ∧ w.length≤2*b+1 ∧ 4*c≤3*b ∧ c<b ∧
      run ⟨0,(b:Int)⟩ w=⟨0,(c:Int)⟩ := by
  by_cases h : b%2=0
  · refine ⟨[false],b/2,by decide,?_,?_,?_,?_⟩
    · simp
    · omega
    · omega
    · simp only [run,Bool.toNat_false,even0 b h]
  · have hh : b%2=1 := by omega
    let x := (3*b+1)/2
    have xp : 0<x := by unfold x; omega
    obtain ⟨w,c,hl,hpos,hc,hr⟩ := one_to_zero x xp
    refine ⟨false::w,c,by simp,?_,?_,?_,?_⟩
    · simp; unfold x at hl; omega
    · unfold x at hc; omega
    · unfold x at hc; omega
    · simp only [run,Bool.toNat_false,odd0 b hh,x,hr]

theorem route_to_zero (b : Nat) :
    ∃ w : Word, w.length≤12*b ∧ run ⟨0,(b:Int)⟩ w=⟨0,0⟩ := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hz : b=0
    · subst b; exact ⟨[],by decide,rfl⟩
    · obtain ⟨u,c,_,hl,hprice,hc,hr⟩ := zero_shrink b (by omega)
      obtain ⟨v,hv,hrv⟩ := ih c hc
      refine ⟨u++v,?_,?_⟩
      · simp only [List.length_append]; omega
      · rw [run_append,hr,hrv]

theorem hit_absorbed (w : Word) : run ⟨0,0⟩ w=⟨0,0⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [run,Bool.toNat_false]
      rw [show child ⟨0,0⟩ 0=⟨0,0⟩ by decide,ih]
    · simp only [run,Bool.toNat_true]
      rw [show child ⟨0,0⟩ 1=⟨0,0⟩ by decide,ih]

theorem route_exact (b L : Nat) (bound : 12*b≤L) :
    ∃ w : Word, w.length=L ∧ run ⟨0,(b:Int)⟩ w=⟨0,0⟩ := by
  obtain ⟨u,hl,hr⟩ := route_to_zero b
  refine ⟨u++List.replicate (L-u.length) false,?_,?_⟩
  · simp; omega
  · rw [run_append,hr,hit_absorbed]

theorem bounded_hit_word (b L : Nat) (bound : 12*b≤L) :
    ∃ w ∈ R370FiniteWalk.words L, run ⟨0,(b:Int)⟩ w=⟨0,0⟩ := by
  obtain ⟨w,hl,hr⟩ := route_exact b L bound
  refine ⟨w,?_,hr⟩
  have hc := R370FiniteWalk.multiplicity L w
  rw [hl,if_pos rfl] at hc
  by_contra hn
  have hh : (R370FiniteWalk.words L).count w=0 := List.count_eq_zero.mpr hn
  omega

end R370MeetingRoute
