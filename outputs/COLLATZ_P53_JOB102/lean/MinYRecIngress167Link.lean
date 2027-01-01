import MinYRecIngress167
import MinYRecCommonAdaptive
namespace MinYRecIngress167Link
open MinYRecIngress167 WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
def Y (u : Nat) := 27*Z u+10
theorem residue (u k : Nat) (E : A+B*u=D*(113+128*k)) : u%4194304=1872670 := by
  have G := congrArg (fun x : Nat => (1216195*x)%4194304) E
  change (1216195*(A+B*u))%4194304=(1216195*(D*(113+128*k)))%4194304 at G
  rw [Nat.mul_add,←Nat.mul_assoc 1216195 B u,←Nat.mul_assoc 1216195 D,
      Nat.mul_add,←Nat.mul_assoc (1216195*D) 128 k] at G
  rw [Nat.add_mod (1216195*A) ((1216195*B)*u), Nat.mul_mod (1216195*B), Nat.add_mod (1216195*D*113) ((1216195*D*128)*k), Nat.mul_mod (1216195*D*128)] at G
  have B1 : (1216195*B)%4194304=1 := by decide
  have K0 : (1216195*D*128)%4194304=0 := by decide
  rw [B1,K0] at G
  simp only [Nat.one_mul,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at G
  have Am : (1216195*A)%4194304=2944226 := by decide
  have Dm : (1216195*D*113)%4194304=622592 := by decide
  rw [Am,Dm] at G
  clear E B1 K0 Am Dm
  omega
def l : Prog := ⟨68301904362141502005069412,152978834596752938093248512⟩
def r : Prog := ⟨204905713086424506015208235,458936503790258814279745536⟩
def s : Prog := ⟨1519533944091832121633777,3403368237946560420836736⟩
def hS : Prog := ⟨41027416490479467284111978,91890942424557131362591872⟩
def terminal : Prog := ⟨1709475687103311136838000,3828789267689880473441328⟩
theorem lRun : run l 18=some terminal := by decide +kernel
theorem sRun : run s 3=some terminal := by decide +kernel
theorem rRun : run r 15=some hS := by decide +kernel
theorem yAt (t : Nat) : Y (1872670+4194304*t)=l.at t := by simp only [Y,Z,l,Prog.at]; omega
theorem rAt (t : Nat) : 3*Y (1872670+4194304*t)-1=r.at t := by simp only [Y,Z,r,Prog.at]; omega
theorem hAt (t : Nat) : 27*s.at t-1=hS.at t := by simp only [s,hS,Prog.at]; omega
theorem sAt (u k : Nat) (E : A+B*u=D*(113+128*k)) :
    113+128*k=s.at (u/4194304) := by
  have H := residue u k E
  have U : u=1872670+4194304*(u/4194304) := by omega
  rw [U] at E
  simp only [A,B,D,s,Prog.at] at E ⊢
  omega
theorem physical (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (u k p h v : Nat)
    (Q : A+B*u=D*(113+128*k)) (E : 8+9*k=2*(49+64*(2+8*p))) (V : 0<v)
    (N : 27+81*p=4^h*v) (H : (3^h*v)%8=3) :
    C (3*Y u-1) ↔ C (Y u) := by
  have U : u=1872670+4194304*(u/4194304) := by have H := residue u k Q; omega
  have S := sAt u k Q
  have B := MinYRecCommonAdaptive.both C I k p h v E V N H
  rw [S] at B
  have L := runSound C I (u/4194304) 18 l terminal lRun
  have L' := runSound C I (u/4194304) 3 s terminal sRun
  have R := runSound C I (u/4194304) 15 r hS rRun
  rw [←yAt] at L
  rw [←rAt,←hAt] at R
  rw [←U] at L R
  exact R.trans (B.symm.trans (L'.trans L.symm))
end MinYRecIngress167Link
