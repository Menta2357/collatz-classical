import SignedRationalUniversalDirectNetV2
namespace SignedRationalUniversalDirectFamilies
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open SignedRationalUniversalDirectNetV2 (Guard)
open SignedRationalShadowCRTV3 (period outer)
open SignedRationalShadowCycle41V2 (e m)
open ShadowBurdaDyadicSignedOddRunUniformV2 (c x)
set_option maxHeartbeats 500000
private theorem chooseTrit (e : Row) (em : e∈entries) (n0 l : Nat) :
    ∃ w : Nat, w<3 ∧ e.e.root.at (n0+2^l*w)%3=1 := by
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2.1
  let d := 2048*2^l
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod l with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.e.root.at n0) d mod
  have E' : e.e.root.at (n0+2^l*w)%3=1 := by
    have ex : e.e.root.at (n0+2^l*w)=e.e.root.at n0+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,E'⟩

theorem families (h : Nat) (H : h≠2) :
    ∃ k q z : Nat, e h≤k ∧ z<2^q ∧
      ∀ r : Row, r∈entries → ∀ n : Nat, (n=4 ∨ n=5) →
      ∃ t0 : Nat, t0<2^(period r h n k q) ∧
      (∀ w : Nat, let i:=r.e.root.at (t0+2^(period r h n k q)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      ∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(period r h n k q)*w)) := by
  obtain ⟨k,q,z,K,Z,J⟩ := SignedRationalUniversalDirectV2.families h
  refine ⟨k,q,z,K,Z,?_⟩
  intro r rm n N
  obtain ⟨t0,lt,F⟩ := J r rm n N
  have U : ∀ w : Nat, let i:=r.e.root.at (t0+2^(period r h n k q)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨d,b,H0,D,B,G,U,E,Hz,M,T⟩ := F w
    exact ⟨h3,h54,r,rm,_,n,h,b,d,_,rfl,N,H,D,B,G,U,M⟩
  obtain ⟨w,wl,E⟩ := chooseTrit r rm t0 (period r h n k q)
  exact ⟨t0,lt,U,w,wl,U w (by omega) (by omega)⟩
private theorem residueExact (h n u d : Nat) (N : n=4 ∨ n=5) (D : 0<d)
    (U : u+1=2^(n-1)*c (m h) d) : u%8192=if n=4 then 8183 else 8175 := by
  have E : 2^(m h)*d=4096*(2^(11*h)*d) := by
    unfold m
    rw [Nat.pow_add,Nat.mul_assoc]
  have P : 0<2^(11*h)*d := Nat.mul_pos (Nat.pow_pos (by decide)) D
  unfold c at U
  rw [E] at U
  rcases N with rfl|rfl
  · rw [if_pos rfl]
    change u+1=8*(4096*(2^(11*h)*d)-1) at U
    omega
  · rw [if_neg (by decide : 5≠4)]
    change u+1=16*(4096*(2^(11*h)*d)-1) at U
    omega
theorem unique (r f : Row) (rm : r∈entries) (fm : f∈entries)
    (t s n n' h h' b b' d d' : Nat) (N : n=4 ∨ n=5) (N' : n'=4 ∨ n'=5)
    (D : 0<d) (D' : 0<d') (B : b%2=1) (B' : b'%2=1)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^(outer h)*b)))
    (G' : f.e.base.at s+1=2^f.sep*(1+2*(4^(outer h')*b')))
    (U : 3^(outer h)*b+1=2^(n-1)*c (m h) d)
    (U' : 3^(outer h')*b'+1=2^(n'-1)*c (m h') d')
    (I : r.e.root.at t=f.e.root.at s) : r.e.root.a=f.e.root.a ∧ h=h' ∧ n=n' := by
  have P := List.all_eq_true.mp entryOK r rm
  have Q := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at P Q
  obtain ⟨_,rd,_,_,_⟩ := of_decide_eq_true P.1.2
  obtain ⟨_,fd,_,_,_⟩ := of_decide_eq_true Q.1.2
  have ea := (ShadowBurdaGenericCheck.sound r.e.root.a P.2).1.1
  have eb := (ShadowBurdaGenericCheck.sound f.e.root.a Q.2).1.1
  have phase : r.e.root.a=f.e.root.a := by
    unfold Prog.at at I
    rw [rd,fd] at I
    omega
  have R := ShadowBurdaDyadicQuadOddNegativeDisjointV2.sameBase r f rm fm t s I
  have S := ShadowBurdaDyadicGapDisjoint.sameSep r f rm fm t s I
  rw [G,G',←S] at R
  have Z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) R
  have V : 4^(outer h)*b=4^(outer h')*b' := Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat)) (Nat.add_left_cancel Z)
  obtain ⟨hh,bb⟩ := ShadowBurdaDyadicEvenReturnFreshV2.unique4 (outer h) (outer h') b b' (by omega) (by omega) V
  have H : h=h' := by unfold outer m at hh; omega
  have A := residueExact h n _ d N D U
  have A' := residueExact h' n' _ d' N' D' U'
  rw [hh,bb] at A
  refine ⟨phase,H,?_⟩
  rcases N with rfl|rfl <;> rcases N' with rfl|rfl
  · rfl
  · rw [if_pos rfl] at A
    rw [if_neg (by decide : 5≠4)] at A'
    exact False.elim ((by decide : 8183≠8175) (A.symm.trans A'))
  · rw [if_neg (by decide : 5≠4)] at A
    rw [if_pos rfl] at A'
    exact False.elim ((by decide : 8175≠8183) (A.symm.trans A'))
  · rfl
end SignedRationalUniversalDirectFamilies
