import TerminalK16
import K16ThirdUnion

namespace K16TerminalUnion
open Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 0

def Terminal (i : Nat) : Prop :=
  ∃ u h a b t, i=A.at u ∧ TerminalK16.Domain u h a b t

def Candidate (i : Nat) : Prop := K16ThirdUnion.Candidate i ∨ Terminal i
def RemainingCandidate : Prop := Rest Candidate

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

private theorem sameSeed {u h a b t j k d s : Nat}
    (e₁ : 243*z.at u+86=2^(5+2*h)*b) (e₂ : 3^(h+2)*b=1+2^(5+2*a)*t)
    (f₁ : 243*z.at u+86=2^(5+2*j)*d) (f₂ : 3^(j+2)*d=1+2^(5+2*k)*s)
    (ot : t%2=1) (os : s%2=1) : 3^a*t=3^k*s := by
  have eh := Base0K1L15.uniqueOddPow _ _ _ _ (oddB e₂) (oddB f₂) (e₁.symm.trans f₁)
  have e : h=j := by omega
  subst j
  have eb := cancelPow (e₁.symm.trans f₁)
  subst d
  have eq₂ : 2^(5+2*a)*t=2^(5+2*k)*s := by omega
  have ea := Base0K1L15.uniqueOddPow _ _ _ _ ot os eq₂
  have ak : a=k := by omega
  subst k
  rw [cancelPow eq₂]

private theorem terminalResidue {c : Nat} (h : TerminalK16.Seed c) : c%8=7 ∨ c%8=5 := by
  rcases h with h|h <;> omega

private theorem terminalApart {u h a b t j k d s : Nat}
    (old : (243*z.at u+86=2^(5+2*h)*b) ∧ (3^(h+2)*b=1+2^(5+2*a)*t))
    (res : (3^a*t)%8=1) (term : TerminalK16.Domain u j k d s) : False := by
  obtain ⟨_,f₁,f₂,seed⟩ := term
  have tr := terminalResidue seed
  have ot : t%2=1 := oddRight (x:=3^a) (by omega)
  have os : s%2=1 := oddRight (x:=3^k) (by omega)
  have eq := sameSeed old.1 old.2 f₁ f₂ ot os
  omega

theorem disjoint {i : Nat} (old : K16ThirdUnion.Extra i) (term : Terminal i) : False := by
  obtain ⟨v,j,k,d,s,rfl,td⟩ := term
  rcases old with ⟨u,h,a,b,t,eq,_,e₁,e₂,seed⟩|⟨u,h,a,b,t,l,eq,hl,_,e₁,e₂,_,x,ec,_⟩
  · have uv : v=u := by dsimp [A,Prog.at] at eq; omega
    subst v
    apply terminalApart ⟨e₁,e₂⟩ _ td
    rcases seed with g|g|g <;> omega
  · have uv : v=u := by dsimp [A,Prog.at] at eq; omega
    subst v
    apply terminalApart ⟨e₁,e₂⟩ _ td
    have e : 4^l=4*(4^(l-1)) := by
      rw [show 4*(4^(l-1))=4^1*4^(l-1) by rfl,←Nat.pow_add]
      congr 1
      omega
    rw [ec,e,show 1+2*(4*4^(l-1))*x=1+8*(4^(l-1)*x) by
      rw [←Nat.mul_assoc 2 4 (4^(l-1)),Nat.mul_assoc]]
    omega

theorem keep_leaf (i : Nat) (old : ¬K17FirstTwo.Candidate i) (off : i%2048≠167) :
    ¬Candidate i := by
  rintro (h|⟨u,j,a,b,t,rfl,dom⟩)
  · exact K16ThirdUnion.keep_leaf i old off h
  · apply off
    dsimp [A,Prog.at]
    omega

theorem after_third : K16ThirdUnion.RemainingCandidate ↔ RemainingCandidate := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live old
    by_cases h : Terminal i
    · obtain ⟨u,h,a,b,t,rfl,dom⟩ := h
      exact TerminalK16.transfer u h a b t dom
        (fun j lj oj off _ => rem j lj (keep_leaf j oj off))
    · exact rem i live (fun z => z.elim old h)

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16ThirdUnion.remaining_iff.trans after_third

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K16ThirdUnion.convergence_iff_remaining.trans after_third

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔
      K16ThirdUnion.Extra i ∨ Terminal i := by
  constructor
  · rintro ⟨live,out,c|term⟩
    · exact .inl ((K16ThirdUnion.exact_delta i).mp ⟨live,out,c⟩)
    · exact .inr term
  · rintro (h|⟨u,h,a,b,t,rfl,dom⟩)
    · obtain ⟨live,out,s⟩ := (K16ThirdUnion.exact_delta i).mpr h
      exact ⟨live,out,.inl s⟩
    · exact ⟨(K16ExpandedFresh.fresh u).1,(K16ExpandedFresh.fresh u).2,
        .inr ⟨u,h,a,b,t,rfl,dom⟩⟩

theorem exact_delta_after_third (i : Nat) :
    (LiveNow i ∧ ¬K16ThirdUnion.Candidate i ∧ Candidate i) ↔ Terminal i := by
  constructor
  · rintro ⟨_,out,old|term⟩
    · exact (out old).elim
    · exact term
  · intro term
    obtain ⟨live,out,c⟩ := (exact_delta i).mpr (.inr term)
    exact ⟨live,fun h => h.elim out (fun old => disjoint old term),c⟩

end K16TerminalUnion
