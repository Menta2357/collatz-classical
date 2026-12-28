import CrossInverse1175IndependentLeafDiag
namespace CrossInverse1175IndependentDenseV3
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted CrossInverse1175RefinedV3
set_option maxHeartbeats 1500000
theorem point (x : Row) (L : LeafOK x.phase x.period x.l) (R : LeafOK x.phase x.period x.r)
    (HL : meet (hi x.phase x.period) 16 (xp x.l) x.lc=true)
    (HQ : meet (yp x.r) x.rc (lo x.phase x.period) 16=true)
    (w : Nat) (K : Converges (Y (x.l.at w)) → Converges (X (x.r.at w))) (get : Rest28Triple.Get ((root x.phase x.period).at w)) : Transfer ((root x.phase x.period).at w) := by
  have p := payLeaf _ _ w x.l L get
  have q := payLeaf _ _ w x.r R get
  have H := shift_meet (hi x.phase x.period) 16 (xp x.l) x.lc HL w
  have Q := shift_meet (yp x.r) x.rc (lo x.phase x.period) 16 HQ w
  rw [xp_at] at H
  rw [yp_at] at Q
  have E : (root x.phase x.period).at w=Shadow1175Cut19BarrierV2.root.at (x.phase+x.period*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (x.phase+x.period*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (x.phase+x.period*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have HH : Shadow1175Terminal1607V3.high.at (x.phase+x.period*w)=(hi x.phase x.period).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at,hi]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have LL : Shadow1175Terminal1607V3.low.at (x.phase+x.period*w)=(lo x.phase x.period).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at,lo]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [HH] at A
  rw [LL] at B
  exact B (Q (q (K (p (H (A h))))))


structure Core where
 a : Nat
 b : Nat
 h : Nat
 j : Nat
 c : Nat
def GoodBase (x : Row) (d : Core) : Prop :=
  LeafOK x.phase x.period x.l ∧ LeafOK x.phase x.period x.r ∧
  meet (hi x.phase x.period) 16 (xp x.l) x.lc=true ∧
  meet (yp x.r) x.rc (lo x.phase x.period) 16=true ∧
  27*x.l.d=3^d.a*2^d.h*d.c ∧ 3*x.r.d=3^d.b*2^d.j*d.c ∧ d.c%2=1
instance (x : Row) (d : Core) : Decidable (GoodBase x d) := by unfold GoodBase; infer_instance
theorem dense (x : Row) (d : Core) (G : GoodBase x d) (N r : Nat) (Rr : r<2^N) :
    ∃ l s : Nat, s<2^(N+l) ∧ s%2^N=r ∧ ∀ t,
      Rest28Triple.Get ((root x.phase x.period).at (s+2^(N+l)*t)) →
      Transfer ((root x.phase x.period).at (s+2^(N+l)*t)) := by
  obtain ⟨L,R,HL,HQ,DL,DR,OD⟩ := G
  obtain ⟨k,l,s,S,V,F⟩ := AffineCommonCoreAsync.dense (27*x.l.a+20) (3*x.r.a+2) d.a d.b d.h d.j d.c N r OD Rr
  refine ⟨l,s,S,V,?_⟩
  intro t get
  let w:=s+2^(N+l)*t
  have E := F t
  have P : AffineGapUniversalLiftV2.X (27*x.l.a+20) d.a (2^d.h*d.c*w)=Y (x.l.at w) := by
    change 27*x.l.a+20+3^d.a*(2^d.h*d.c*w)=27*(x.l.a+x.l.d*w)+20
    have B : 3^d.a*(2^d.h*d.c*w)=27*x.l.d*w := by
      calc
        _=(3^d.a*2^d.h*d.c)*w := by ac_rfl
        _=_ := by rw [←DL]
    rw [B]
    calc
      _=27*x.l.a+27*(x.l.d*w)+20 := by
        rw [←Nat.mul_assoc]
        omega
      _=_ := congrArg (fun n : Nat=>n+20) (Nat.mul_add 27 x.l.a (x.l.d*w)).symm
  have Q : AffineGapUniversalLiftV2.X (3*x.r.a+2) d.b (2^d.j*d.c*w)=CollatzCharacterBridge.CoberturaInverted.X (x.r.at w) := by
    change 3*x.r.a+2+3^d.b*(2^d.j*d.c*w)=3*(x.r.a+x.r.d*w)+2
    have B : 3^d.b*(2^d.j*d.c*w)=3*x.r.d*w := by
      calc
        _=(3^d.b*2^d.j*d.c)*w := by ac_rfl
        _=_ := by rw [←DR]
    rw [B]
    calc
      _=3*x.r.a+3*(x.r.d*w)+2 := by
        rw [←Nat.mul_assoc]
        omega
      _=_ := congrArg (fun n : Nat=>n+2) (Nat.mul_add 3 x.r.a (x.r.d*w)).symm
  change orbit (AffineGapUniversalLiftV2.X (27*x.l.a+20) d.a (2^d.h*d.c*w)) (d.h+N+k)=
    orbit (AffineGapUniversalLiftV2.X (3*x.r.a+2) d.b (2^d.j*d.c*w)) (d.j+N+k) at E
  rw [P,Q] at E
  apply point x L R HL HQ w ?_ get
  intro H
  apply (converges_shift (CollatzCharacterBridge.CoberturaInverted.X (x.r.at w)) (d.j+N+k)).mp
  rw [←E]
  exact (converges_shift (Y (x.l.at w)) (d.h+N+k)).mpr H
end CrossInverse1175IndependentDenseV3
