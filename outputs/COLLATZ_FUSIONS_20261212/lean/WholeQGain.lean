import CollatzResidualBase0WholeQ
namespace CollatzResidualBase0WholeQ
open Base0Regional574 VecinosResiduals
open Base0Reserve14Alternative2 (q)
open Base0Reserve14Gap7 (t d v producer)
open Base0Orders10To12 (pivotIndex)
open CollatzResidualBase0Rango1418 (Guard)

theorem admission (u : Nat) : LowRank (w u) ∧ Eligible0 (w u) := by
  refine ⟨⟨1,31743+36864*u,by decide,by omega,by unfold w; omega⟩,?_,?_,?_⟩
  · rintro ⟨x,e⟩; unfold w at e; omega
  · rintro ⟨x,e⟩; unfold w at e; omega
  · rintro (⟨i,k,c,f,res,ph⟩ | ⟨i,k,c,f,_⟩)
    · have h : (9*i+1)%64=56 := by unfold w at f; omega
      cases k with
      | zero => simp at res ph; omega
      | succ k =>
        cases k with
        | zero => simp at res ph; omega
        | succ k =>
          have e : 2*4^(k+1+1)*c=32*(4^k*c) := by
            rw [Nat.pow_succ,Nat.pow_succ]
            change 2*(4^k*4*4)*c=(2*4*4)*(4^k*c)
            ac_rfl
          rw [e] at res
          omega
    · unfold w at f; omega

private theorem fixed_pivot (j h z : Nat) (lo : 10≤h) (hi : h≤12)
    (eq : B (t j)+1=2^h*z) (od : z%2=1) : pivotIndex h z = v j := by
  obtain ⟨_,en,odd,_,ep,_⟩ := producer j
  have cases' : h=10 ∨ h=11 ∨ h=12 := by omega
  rcases cases' with rfl | rfl | rfl
  · rw [show z=d j by omega]
    exact ep
  · omega
  · omega

private theorem not_prior (j : Nat) :
    ¬ CollatzResidualBase0Reserve13.Covered0 (w (t j)) := by
  have phase : (v j+1)%16384=0 := by unfold v; omega
  have high (k z : Nat) : v j ≠ VecinosRank.index k z := by
    unfold VecinosRank.index; omega
  rintro (early | ⟨u,h,p,z,e,eq,lo,_,_,en,od,_,ev,eo⟩)
  · rcases early with rupture | ⟨x,eq⟩
    · rcases rupture with reserve | ⟨f,x,u,z,eq,_,en,od,piv⟩
      · rcases reserve with ⟨u,h,z,eq,_,lo,hi,en,od,g⟩ | ⟨x,eq⟩
        · have e : u=t j := by unfold w at eq; omega
          subst u
          have piv := fixed_pivot j h z lo hi en od
          rcases g with ((⟨a,k,c,e,_⟩ | ⟨a,k,c,e,_⟩) | ⟨_,ng⟩ | ⟨k,z,_,e,_⟩) |
            (⟨k,z,_,_,e,_⟩ | ⟨z,e,hz⟩)
          · omega
          · omega
          · apply ng; exact ⟨(v j+1)/8192, by omega⟩
          · exact high k z (piv.symm.trans e)
          · exact high k z (piv.symm.trans e)
          · omega
        · unfold w t Base0Reserve67.t at eq; omega
      · have e : u=t j := by unfold w at eq; omega
        subst u
        rw [fixed_pivot j 10 z (by decide) (by decide) en od] at piv
        cases f <;> simp only [Base0FirstRupture.v,Base0FirstRupture.E,Base0FirstRupture.residue] at piv <;> omega
    · unfold w t Base0Shadow32.t at eq; omega
  · have e' : u=t j := by unfold w at eq; omega
    subst u
    rw [fixed_pivot j h z (by omega) (by omega) en od] at ev
    omega

/-- Exact overlap with the whole previous catalogue, at the same origin. -/
theorem old_iff (s : Nat) :
    CollatzResidualBase0Rango1418.Covered0 (w (t (q s))) ↔
      s%8=0 ∨ s%8192=6317 ∨ Guard s := by
  constructor
  · rintro ((((prior | ⟨j,eq,h⟩) | ⟨u,eq⟩) | ⟨r,eq⟩) | ⟨a,eq,g⟩)
    · exact False.elim (not_prior _ prior)
    · have same : j=q s := by unfold w t at eq; omega
      subst j
      exact False.elim (Base0Reserve14Alternative2.outside s h)
    · left; unfold w t q at eq; omega
    · right; left
      unfold w t q CollatzResidualBase06317.j CollatzResidualBase06317.s at eq
      unfold q at eq
      omega
    · right; right
      rw [show s=a by unfold w t q at eq; omega]
      exact g
  · rintro (h | h | h)
    · exact .inl (.inl (.inr ⟨s/8,by unfold q; rw [show 2+2^24*s=2+2^27*(s/8) by omega]⟩))
    · have e : s=CollatzResidualBase06317.s (s/8192) := by
        unfold CollatzResidualBase06317.s; omega
      exact .inl (.inr ⟨s/8192,congrArg (fun u => w (t (q u))) e⟩)
    · exact .inr ⟨s,rfl,h⟩

theorem strict_gain (r : Nat) :
    let i := w (t (q (328970+524288*r)))
    LowRank i ∧ Eligible0 i ∧ ¬ CollatzResidualBase0Rango1418.Covered0 i ∧ Covered0 i := by
  dsimp only
  exact ⟨(admission _).1,(admission _).2,by rw [old_iff]; unfold Guard; omega,
    .inr ⟨_,rfl⟩⟩

end CollatzResidualBase0WholeQ
