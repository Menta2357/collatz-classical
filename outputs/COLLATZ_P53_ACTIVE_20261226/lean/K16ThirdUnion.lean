import ThirdK16
import K16ExpandedFresh

namespace K16ThirdUnion
open Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 0

def Third (i : Nat) : Prop :=
  ∃ u h a b t l, i=A.at u ∧ 3≤l ∧ ThirdK16.Domain u h a b t l

def Extra (i : Nat) : Prop := K16ExpandedFresh.Extra i ∨ Third i
def Candidate (i : Nat) : Prop := K17FirstTwo.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

private theorem seedResidue {c : Nat} (h : ExpandedK16.Seed c) : c%64=33 := by
  rcases h with h|h|h <;> omega

private theorem branchResidue {l c : Nat} (hl : 3≤l) (h : ThirdK16.Branch l c) :
    c%64=1 := by
  obtain ⟨_,d,rfl,_⟩ := h
  have fact : 4^l=64*4^(l-3) := by
    change 4^l = 4^3 * 4^(l-3)
    rw [←Nat.pow_add]
    congr 1
    omega
  rw [fact]
  have e : 1+2*(64*4^(l-3))*d = 1+64*(2*4^(l-3)*d) := by
    congr 1
    ac_rfl
  rw [e]
  omega

theorem depthTwoCovered {u h a b t : Nat} (dom : ThirdK16.Domain u h a b t 2) :
    ExpandedK16.Domain u h a b t := by
  obtain ⟨hh,e,f,_,d,c,hd⟩ := dom
  refine ⟨hh,e,f,?_⟩
  unfold ExpandedK16.Seed
  change 3^a*t=1+32*d at c
  change (9*d)%128=49 at hd
  omega

private theorem oddRight {x y : Nat} (h : x*y%2=1) : y%2=1 := by
  by_cases hn : y%2=1
  · exact hn
  have e : y%2=0 := by omega
  rw [Nat.mul_mod,e,Nat.mul_zero,Nat.zero_mod] at h
  contradiction

private theorem oddB {h a b t : Nat} (e : 3^(h+2)*b=1+2^(5+2*a)*t) :
    b%2=1 := by
  apply oddRight (x := 3^(h+2))
  rw [e, show 5+2*a=(4+2*a)+1 by omega, Nat.pow_succ]
  rw [show 1+2^(4+2*a)*2*t = 1+2*(2^(4+2*a)*t) by congr 1; ac_rfl]
  omega

private theorem cancelPow {n x y : Nat} (e : 2^n*x=2^n*y) : x=y :=
  Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e

theorem disjoint {i : Nat} (old : K16ExpandedFresh.Extra i) (new : Third i) : False := by
  obtain ⟨u,h,a,b,t,rfl,_,e₁,e₂,seed⟩ := old
  obtain ⟨v,j,k,d,s,l,eq,hl,_,f₁,f₂,branch⟩ := new
  have eu : u=v := by dsimp [A,Prog.at] at eq; omega
  subst v
  have eh := Base0K1L15.uniqueOddPow _ _ _ _ (oddB e₂) (oddB f₂) (e₁.symm.trans f₁)
  have e : h=j := by omega
  subst j
  have eb := cancelPow (e₁.symm.trans f₁)
  subst d
  have ot : t%2=1 := oddRight (x := 3^a) (by have := seedResidue seed; omega)
  have os : s%2=1 := oddRight (x := 3^k) (by have := branchResidue hl branch; omega)
  have eq₂ : 2^(5+2*a)*t=2^(5+2*k)*s := by omega
  have ea := Base0K1L15.uniqueOddPow _ _ _ _ ot os eq₂
  have ak : a=k := by omega
  subst k
  have et := cancelPow eq₂
  subst s
  have ho := seedResidue seed
  have hn := branchResidue hl branch
  omega

theorem keep_leaf (i : Nat) (old : ¬K17FirstTwo.Candidate i) (off : i%2048≠167) :
    ¬Candidate i := by
  rintro (h|h|⟨u,j,a,b,t,l,rfl,_,dom⟩)
  · exact old h
  · exact K16ExpandedFresh.keep_leaf i old off (.inr h)
  · apply off
    dsimp [A,Prog.at]
    omega

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live old
    by_cases h : Extra i
    · rcases h with ⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,_,dom⟩
      · exact ExpandedK16.transfer u h a b t dom
          (fun j lj oj off _ => rem j lj (keep_leaf j oj off))
      · exact ThirdK16.transfer u h a b t l dom
          (fun j lj oj off _ => rem j lj (keep_leaf j oj off))
    · exact rem i live (fun z => z.elim old h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,old|extra⟩
    · exact (out old).elim
    · exact extra
  · intro h
    have fresh : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
      rcases h with ⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩ <;>
        exact K16ExpandedFresh.fresh u
    exact ⟨fresh.1,fresh.2,.inr h⟩

theorem exact_delta_after_expanded (i : Nat) :
    (LiveNow i ∧ ¬K16ExpandedFresh.Candidate i ∧ Candidate i) ↔ Third i := by
  constructor
  · rintro ⟨_,out,h|old|third⟩
    · exact (out (.inl h)).elim
    · exact (out (.inr old)).elim
    · exact third
  · intro third
    obtain ⟨live,out,cand⟩ := (exact_delta i).mpr (.inr third)
    exact ⟨live,fun h => h.elim out (fun old => disjoint old third),cand⟩

end K16ThirdUnion
