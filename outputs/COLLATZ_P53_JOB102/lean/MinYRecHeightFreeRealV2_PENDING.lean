import MinYRecHeightFreeCatalog_PENDING
namespace MinYRecHeightFreeReal
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
open MinYRecUniformReal167 (q uorig)
open Portable167HeightFreeAdmission (ingressX origin)
set_option maxHeartbeats 6000000
theorem yEq {v w : Nat} (E : Portable167HeightFree.x.at v=ingressX w) :
    Portable167HeightFree.y.at v=MinYRecUniformReal167.y w := by
  have H : Portable167HeightFree.y.at v=129140163*Portable167HeightFree.x.at v-56498821 := by
    simp only [Portable167HeightFree.x,Portable167HeightFree.y,PortableCollatz.Prog.at];omega
  rw [H,E]
  rfl
theorem actual (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {v w : Nat}
    (E : Portable167HeightFree.x.at v=ingressX w)
    (TA : C (3*Portable167HeightFree.A.at v+2) → C (27*Portable167HeightFree.A.at v+20))
    (TB : C (3*Portable167HeightFree.B.at v+2) → C (27*Portable167HeightFree.B.at v+20)) :
    C (3*MinYRecIngress167Link.Y (uorig w)-1) → C (MinYRecIngress167Link.Y (uorig w)) := by
  have P:=Portable167HeightFree.pair C I v TA TB
  rw [E,yEq E] at P
  have S:=runSound C I w 26 MinYRecUniformReal167.s MinYRecUniformReal167.xP MinYRecUniformReal167.sRun
  have H:=runSound C I w 26 MinYRecUniformReal167.h MinYRecUniformReal167.yP MinYRecUniformReal167.hRun
  rw [MinYRecUniformReal167.xLink] at S
  rw [MinYRecUniformReal167.yLink] at H
  rw [←MinYRecUniformReal167.sLink] at S
  rw [←MinYRecUniformReal167.hLink] at H
  have L:=runSound C I (q w) 18 MinYRecIngress167Link.l MinYRecIngress167Link.terminal MinYRecIngress167Link.lRun
  have L':=runSound C I (q w) 3 MinYRecIngress167Link.s MinYRecIngress167Link.terminal MinYRecIngress167Link.sRun
  have R:=runSound C I (q w) 15 MinYRecIngress167Link.r MinYRecIngress167Link.hS MinYRecIngress167Link.rRun
  rw [←MinYRecIngress167Link.yAt,←MinYRecUniformReal167.uLink] at L
  rw [←MinYRecIngress167Link.rAt,←MinYRecUniformReal167.uLink] at R
  exact fun H0 => L.mpr (L'.mp (S.mpr (P (H.mp (R.mp H0)))))
theorem paid {v w : Nat} (E : Portable167HeightFree.x.at v=ingressX w)
    (get : Get (K16Q64.A.at (uorig w))) :
    Transfer (K16Q64.A.at (uorig w)) := by
  let t:=uorig w
  have g0 : Get (MinYRecUniformAdmission.orig w) := MinYRecUniform167Active.originEq w ▸ get
  have g : Get (origin w) := g0
  have H1:=MinYRecHeightFreeCatalog.leafA E g
  have H2:=MinYRecHeightFreeCatalog.leafB E g
  unfold Transfer X Y at H1 H2
  have P:=actual Converges MinYRecDouble1021Active.inv E H1 H2
  have H : z.at t%128=46 := by simp only [t,uorig,z,Phase85Unweighted.Prog.at];omega
  have guard : K16Q64.guard t := by
    let x := z.at t
    change x%128=46 at H
    change ReverseQ64.GoodQ x
    refine ⟨11+32*(x/128),0,34+96*(x/128),by omega,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul];omega
    · simp only [Nat.pow_zero,Nat.one_mul];unfold ReverseQ64.Terminal;omega
  have C : Converges (3*y.at t-1) → Converges (y.at t) := by
    have Q : MinYRecIngress167Link.Y (uorig w)=y.at t := by
      simp only [t,MinYRecIngress167Link.Y,MinYRecIngress167.Z,K16Q64.y,Phase85Unweighted.Prog.at];omega
    rw [Q] at P
    exact P
  obtain ⟨bb,ii,jj,pp⟩:=ExpandedK16.leaves t (RepairDelta.below get)
  exact K16Q64.conditional _ guard C bb ii jj pp
end MinYRecHeightFreeReal
