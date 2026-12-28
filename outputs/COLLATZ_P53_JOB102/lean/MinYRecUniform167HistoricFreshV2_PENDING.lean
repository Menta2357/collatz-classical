import RepairNet
import RepairDelta
import MinYRecUniform167ActiveV2_PENDING
namespace MinYRecUniform167HistoricFresh
open RepairCore RepairBoth Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Q19Decode (Walk)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def sep2 (a b k : Nat) : Bool :=
  match AffineTrace.go k a b, AffineTrace.go k (Hi a) (27*b) with
  | some (x,d), some (y,e) =>
    decide (((x<y ∧ d≤e) ∨ (y<x ∧ e≤d)) ∧
        ((y+1<27*x ∧ e≤27*d) ∨ (27*x<y+1 ∧ 27*d≤e)))
  | _,_ => false
theorem sep2_sound {a b k : Nat} (ha : 0<a) (h : sep2 a b k=true) (t : Nat) :
    away (a+b*t) k := by
  unfold sep2 at h
  split at h
  next x d y e l r =>
    obtain ⟨U,W⟩ := of_decide_eq_true h
    unfold away
    rw [show Hi (a+b*t)=Hi a+27*b*t by unfold Hi; rw [Nat.mul_add,Nat.mul_assoc];omega,
        AffineTrace.sound _ _ _ _ _ l t,AffineTrace.sound _ _ _ _ _ r t]
    constructor
    · rcases U with ⟨h0,h1⟩|⟨h0,h1⟩
      · have P := Nat.mul_le_mul_right t h1; omega
      · have P := Nat.mul_le_mul_right t h1; omega
    · unfold Hi
      rcases W with ⟨_,h₂⟩|⟨_,h₂⟩ <;>
        have P := Nat.mul_le_mul_right t h₂ <;> rw [Nat.mul_assoc 27 d t] at P <;> omega
  next => contradiction
theorem frame167 (u k : Nat) (Q : MinYRecIngress167.A+MinYRecIngress167.B*u=MinYRecIngress167.D*(113+128*k)) :
    ∃ b t, Frame u 1 0 b t (113+128*k) := by
  obtain ⟨b,t,B,T,S,_⟩ := MinYRecIngress167.frame u _ Q
  refine ⟨b,t,by decide,?_,?_,?_⟩
  · simpa only [K16Q64.z,Prog.at,MinYRecIngress167.Z] using B
  · simpa only [Nat.pow_zero,Nat.one_mul] using T
  · simpa only [Nat.pow_zero,Nat.one_mul] using S
theorem wall32768 (v : Nat) : ¬Route false (32768+65536*v) := by
  have H (k : Nat) (lo : 0<k) (hi : k≤16) : away (32768+65536*v) k := by
    have test : ∀ i : Fin 16, sep2 32768 65536 (i+1)=true := by decide +kernel
    have B := test ⟨k-1,by omega⟩
    simp only [Nat.sub_add_cancel lo] at B
    exact sep2_sound (by decide) B v
  intro r
  generalize he : 32768+65536*v=s at r
  cases r with
  | stop e =>
    rcases e with ⟨_,p⟩|⟨k,b,f⟩
    · cases p <;> omega
    · subst s
      by_cases Z : k=0
      · subst k; change 32768+65536*v=Hi (32768+65536*v) at f; unfold Hi at f; omega
      exact (H k (by omega) b).1 f
  | move j _ _ =>
    subst s
    obtain ⟨k,lo,hi,rfl,e⟩ := j
    exact (H k lo hi).2 e
def w (t : Nat) := 959062285734159155655313464417969609571028824560924458424295+1606938044258990275541962092341162602522202993782792835301376*t
def u (t : Nat) := 2109000269852273112882454926491463243688682183967995959530935845983654686+3533694129556768659166595001485837031654967793751237916243212402585239552*t
def k (t : Nat) := 13369516529582349914329908856907955177975248621847015655015187663961285884998205999418936+22401031783133231746677731660292012531805104561912013493535503236939006930848367201222656*t
def v (t : Nat) := 428460131029628167024435+717897987691852588770249*t
theorem uEq (t : Nat) : MinYRecUniformReal167.uorig (w t)=u t := by
  unfold MinYRecUniformReal167.uorig w u
  omega
theorem ingress (t : Nat) : MinYRecUniformAdmission.x (w t)+2=3*(2^(200+3*0)*v t) := by
  change MinYRecUniformAdmission.x (w t)+2=3*(1606938044258990275541962092341162602522202993782792835301376*v t)
  unfold MinYRecUniformAdmission.x w v
  omega
theorem Q (t : Nat) : MinYRecIngress167.A+MinYRecIngress167.B*u t=MinYRecIngress167.D*(113+128*k t) := by
  unfold MinYRecIngress167.A MinYRecIngress167.B MinYRecIngress167.D u k
  omega
theorem de (t : Nat) : 8+9*k t=32768+65536*(1836023693332537067092425227541680856350360681100816969225108169184136550369016326824+3076313568850694057008355483133363537387785965838746970242607561225144384424366833664*t) := by unfold k;omega
theorem noOld (t : Nat) : ¬Pass (113+128*k t) ∧ ¬∃ tag i, Q19Rec.Derives tag i (113+128*k t) := by
  have W : Walk 1 (113+128*k t) (8+9*k t) := .step _ (.nil _)
  exact ⟨impossible W (by rw [de];exact wall32768 _), rejects W (by rw [de];omega)⟩
theorem before (t : Nat) : LiveNow (A.at (u t)) ∧ ¬RepairDelta.Updated (A.at (u t)) := by
  obtain ⟨b,j,F⟩:=frame167 (u t) (k t) (Q t)
  have R:=MinYRecIngress167Link.residue (u t) (k t) (Q t)
  have P : u t%32768≠9062 := by rw [←Nat.mod_mod_of_dvd _ (show 32768∣4194304 by decide),R];decide
  obtain ⟨L,G⟩:=RepairNet.fresh167 F (by omega) (noOld t).2 P
  refine ⟨L,?_⟩
  rintro (old|⟨t',_,eq⟩|⟨u',h',a',b',t',s',G',R',eq⟩)
  · exact G old
  · have H0 : (A.at (u t))%2048=167 := by simp only [A,Prog.at];omega
    have H1 : Q19Second.org t'%2048=1021 := by
      unfold Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad
      omega
    rw [eq] at H0;omega
  · have U : u'=u t := by simp only [A,Prog.at] at eq;omega
    subst u'
    have C := RepairNet.unique_c F G'.2.1 G'.2.2.1 (by have := G'.2.2.2;omega)
    have S : s'=113+128*k t := by have F0:=F.2.2.2;have G0:=G'.2.2.2;omega
    subst s'
    exact (noOld t).1 (RepairBoth.reentry R').2.1
end MinYRecUniform167HistoricFresh
