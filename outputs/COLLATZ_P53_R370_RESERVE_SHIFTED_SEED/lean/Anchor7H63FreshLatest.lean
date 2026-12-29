import Anchor7H63Fresh102
import R370Anchor7Height69
namespace NexoAnchor7H63FreshLatest
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoAnchor7H63Fresh102 (i)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def z0 : Nat := 2331322757712037538772878665931
def v0 : Nat := 1119561756692043442309173884233552824146205689250960344666473594
theorem originEq : i = NexoPhase1021Gap15Direct.O.at v0 := by decide +kernel
theorem vUnique (v : Nat) (E : i=NexoPhase1021Gap15Direct.O.at v) : v=v0 := by
  dsimp [i,v0,NexoPhase1021Gap15Direct.O,Prog.at] at *; omega
theorem mEq : NexoPhase1021Gap15Direct.M v0=4^63*z0 := by decide +kernel
theorem nonzero4 (a z b d q : Nat) (hd : d%4=0) (hb : b%4≠0)
    (e : 3^a*z=b+d*q) : z%4≠0 := by
  intro h
  have H := congrArg (fun x : Nat => x%4) e
  change (3^a*z)%4=(b+d*q)%4 at H
  rw [Nat.mul_mod (3^a) z,h,Nat.mul_zero,Nat.zero_mod,Nat.add_mod,
    Nat.mul_mod d q,hd,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at H
  exact hb H.symm
theorem heightUnique (a z : Nat) (e : 4^a*z=4^63*z0) (nz : z%4≠0) :
    a=63 ∧ z=z0 := by
  have E : 2^(2*a)*z=2^126*z0 := by
    rw [Nat.pow_mul]
    exact e
  by_cases odd : z%2=1
  · have H := Base0K1L15.uniqueOddPow (2*a) 126 z z0 odd (by decide) E
    have ha : a=63 := by omega
    subst a
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4)) e⟩
  · let k := z/2
    have he : z=2*k := by dsimp [k]; omega
    have oddk : k%2=1 := by dsimp [k]; omega
    have E' : 2^(2*a+1)*k=2^126*z0 := by
      rw [Nat.pow_succ]
      rw [he] at E
      simpa only [Nat.mul_assoc] using E
    have H := Base0K1L15.uniqueOddPow (2*a+1) 126 k z0 oddk (by decide) E'
    omega
theorem terminalOff (a z b d q : Nat) (hd : d%4=0) (hb : b%4≠0)
    (hm : (3^63*z0)%d ≠ b%d)
    (e : 4^a*z=4^63*z0) (g : 3^a*z=b+d*q) : False := by
  obtain ⟨rfl,rfl⟩ := heightUnique a z e (nonzero4 a z b d q hd hb g)
  apply hm
  rw [g, Nat.add_mod, Nat.mul_mod d q,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
theorem after103 : LiveNow i ∧ ¬Job103Phase1021Gap15Delta.Updated i := by
  refine ⟨NexoAnchor7H63Fresh102.after102.1,?_⟩
  rintro (old|hit)
  · exact NexoAnchor7H63Fresh102.after102.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    have V := vUnique v E
    subst v
    exact terminalOff a z 474 1024 q (by decide) (by decide) (by decide +kernel) (F.symm.trans mEq) G
theorem after104 : LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i := by
  refine ⟨after103.1,?_⟩
  rintro (old|hit)
  · exact after103.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    have V := vUnique v E
    subst v
    exact terminalOff a z 1779 16384 q (by decide) (by decide) (by decide +kernel) (F.symm.trans mEq) G
theorem after105 : LiveNow i ∧ ¬Job105Phase1021Gap3ProjectionDelta.Updated i := by
  refine ⟨after104.1,?_⟩
  rintro (old|hit)
  · exact after104.2 old
  · obtain ⟨v,k,h,m,b,E,F,hh,hm,G,C,T,ec⟩ := hit.1
    have V := vUnique v E
    subst v
    have FF : NexoPhase1021Gap15Direct.M v0=626+1024*k := F
    have H := congrArg (fun n : Nat => n%1024) FF
    change (NexoPhase1021Gap15Direct.M v0)%1024=(626+1024*k)%1024 at H
    rw [Nat.add_mul_mod_self_left] at H
    exact (by decide +kernel : (NexoPhase1021Gap15Direct.M v0)%1024≠626%1024) H
theorem after106 : LiveNow i ∧ ¬Job106Phase1021Gap3HeightDelta.Updated i := by
  refine ⟨after105.1,?_⟩
  rintro (old|hit)
  · exact after105.2 old
  · obtain ⟨v,a,z,k,h,m,b,E,ha,F,G,hh,hm,E2,C,T,ec⟩ := hit.1
    have V := vUnique v E
    subst v
    exact terminalOff a z 626 1024 k (by decide) (by decide) (by decide +kernel) (F.symm.trans mEq) G
theorem notHeight (w : Nat) : i ≠ R370Y58Height.a.at w := by
  intro E
  have P := congrArg (fun x : Nat => x%262144) E
  dsimp [i,R370Y58Height.a,Prog.at] at P
  omega
theorem priorHeight : ¬R370Y58HeightActive.Prior i := by
  change ¬((Job106Phase1021Gap3HeightDelta.Updated i ∨ R370Y58.Cut i) ∨ R370Y58232.Cut i)
  rintro ((old|⟨t,E⟩)|⟨t,E⟩)
  · exact after106.2 old
  · have P := congrArg (fun x : Nat => x%262144) E
    dsimp [i,R370Y58.a,Prog.at] at P
    omega
  · have P := congrArg (fun x : Nat => x%262144) E
    dsimp [i,R370Y58232.a,Prog.at] at P
    omega
theorem offHeight : ¬R370Y58HeightActive.Updated i := by
  rintro (old|⟨h,r,_,_,E⟩)
  · exact priorHeight old
  · exact notHeight _ E
theorem offGapPrincipal : ¬Gap3PrincipalAfterHeight.Updated i := by
  rintro (old|hit)
  · exact offHeight old
  · obtain ⟨v,a,z,t,E,F,G⟩ := hit.1
    have V := vUnique v E
    subst v
    exact terminalOff a z 177778 262144 t (by decide) (by decide) (by decide +kernel) (F.symm.trans mEq) G
theorem offComplement : ¬R370Y58ComplementRebase.Updated i := by
  rintro (old|⟨h,r,z,_,_,_,E⟩)
  · exact offGapPrincipal old
  · exact notHeight _ E
theorem offResidue6 : ¬R370Y58Residue6.Updated i := by
  rintro (old|⟨h,r,_,_,E⟩)
  · exact offComplement old
  · exact notHeight _ E
theorem offReturn1414 : ¬R370Y58Return1414.Updated i := by
  rintro (old|⟨h,l,r,z,_,_,_,E⟩)
  · exact offResidue6 old
  · exact notHeight _ E
theorem fresh : LiveNow i ∧ ¬R370Y58_7046.Updated i := by
  refine ⟨after106.1,?_⟩
  rintro (old|⟨h,r,_,_,E⟩)
  · exact offReturn1414 old
  · exact notHeight _ E
theorem offH94 : LiveNow i ∧ ¬R370Anchor7H94.Updated i := by
  refine ⟨fresh.1,?_⟩
  rintro (old|⟨w,E⟩)
  · exact fresh.2 old
  · have H := congrArg (fun x : Nat => x%NexoAnchor7H94.O94.d) E
    dsimp [i,NexoAnchor7H94.O94,Prog.at] at H
    rw [Nat.add_mul_mod_self_left] at H
    exact (by decide +kernel : 293486397146279036140696078708520471532982944203003748592248053855229%1684996666696914987166688442938726917102321526408785780068975640576 ≠ 1765475621522587023133774945439699404185683276950680919110653%1684996666696914987166688442938726917102321526408785780068975640576) H
theorem fresh63 : LiveNow i ∧ ¬R370Anchor7Height69.Updated i := by
  refine ⟨offH94.1,?_⟩
  rintro (old|cut)
  · exact offH94.2 old
  · obtain ⟨v,E,F⟩ := (R370Anchor7Height69.cutIff i).mp cut
    have V : v=v0 := vUnique v E
    subst v
    exact (by decide +kernel : NexoPhase1021Gap15Direct.M v0%4^69≠0) F
end NexoAnchor7H63FreshLatest
#print axioms NexoAnchor7H63FreshLatest.fresh63
#print axioms NexoAnchor7H94.transferH94
