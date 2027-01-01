import CollatzResidualBase0Rank0Q12H2Complete

namespace Base0Q12H1Exterior
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Q12H3Leaves (OutsideQ CleanOdd)
open Base0Corte58Q12 (aQ)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def a (n : Nat) : Nat := 44721+373546567492618420224*n
def b (n : Nat) : Nat := 26503+221360928884514619392*n
def c (n : Nat) : Nat := 2871+23988055525253185536*n
def u (n : Nat) : Nat := 392553+3278867339608044797952*n
def e0 (n : Nat) : Nat := 1991+16620815899787526144*n

theorem path_Xa (n : Nat) : Path (X (a n)) 14 (e0 n) 5 18449 "OEEEEEOEOEEOEO" := by
  have p : Path 134165 14 1991 5 18449 "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=134165+1120639702477855260672*n by unfold X a; omega,
      show e0 n=1991+16620815899787526144*n by unfold e0; rfl]
  exact liftAffine (z:=68398419340689408) p (by decide) (by decide) n

theorem path_Xb (n : Nat) : Path (X (b n)) 18 (e0 n) 8 257033 "OOOEEEEEEOEOEOOOEE" := by
  have p : Path 79511 18 1991 8 257033 "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b n)=79511+664082786653543858176*n by unfold X b; omega,
      show e0 n=1991+16620815899787526144*n by unfold e0; rfl]
  exact liftAffine (z:=2533274790395904) p (by decide) (by decide) n
def e1 (n : Nat) : Nat := 4601+38424226636031774976*n

theorem path_Yb (n : Nat) : Path (Y (b n)) 58 (e1 n) 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have p : Path 715601 58 4601 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b n)=715601+5976745079881894723584*n by unfold Y b; omega,
      show e1 n=4601+38424226636031774976*n by unfold e1; rfl]
  exact liftAffine (z:=20736) p (by decide) (by decide) n

theorem path_Xc (n : Nat) : Path (X (c n)) 12 (e1 n) 7 4691 "OOOEOOEOEEEO" := by
  have p : Path 8615 12 4601 7 4691 "OOOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (c n)=8615+71964166575759556608*n by unfold X c; omega,
      show e1 n=4601+38424226636031774976*n by unfold e1; rfl]
  exact liftAffine (z:=17569376605410048) p (by decide) (by decide) n
def e2 (n : Nat) : Nat := 13100+109418989131512359209*n

theorem path_Yc (n : Nat) : Path (Y (c n)) 20 (e2 n) 11 898661 "OEOEOOOOOEEEOEOOEOEE" := by
  have p : Path 77537 20 13100 11 898661 "OEOEOOOOOEEEOEOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (c n)=77537+647677499181836009472*n by unfold Y c; omega,
      show e2 n=13100+109418989131512359209*n by unfold e2; rfl]
  exact liftAffine (z:=617673396283947) p (by decide) (by decide) n

theorem path_Xu (n : Nat) : Path (X (u n)) 16 (e2 n) 6 6731 "OEEOOOEEEEOOEEEE" := by
  have p : Path 1177661 16 13100 6 6731 "OEEOOOEEEEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (u n)=1177661+9836602018824134393856*n by unfold X u; omega,
      show e2 n=13100+109418989131512359209*n by unfold e2; rfl]
  exact liftAffine (z:=150094635296999121) p (by decide) (by decide) n
def e3 (n : Nat) : Nat := 1061093+8862938119652501095929*n

theorem path_Yu (n : Nat) : Path (Y (u n)) 16 (e3 n) 8 73337 "OOOEOOEEEEOEEOEO" := by
  have p : Path 10598951 16 1061093 8 73337 "OOOEOOEEEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u n)=10598951+88529418169417209544704*n by unfold Y u; omega,
      show e3 n=1061093+8862938119652501095929*n by unfold e3; rfl]
  exact liftAffine (z:=1350851717672992089) p (by decide) (by decide) n

theorem path_Ya (n : Nat) : Path (Y (a n)) 62 (e3 n) 39 20088297747717508043 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEO" := by
  have p : Path 1207487 62 1061093 39 20088297747717508043 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a n)=1207487+10085757322300697346048*n by unfold Y a; omega,
      show e3 n=1061093+8862938119652501095929*n by unfold e3; rfl]
  exact liftAffine (z:=2187) p (by decide) (by decide) n

theorem pay_b (clean : CleanOdd) (n : Nat) : Transfer (b n) := by
  apply clean
  · unfold b; omega
  · unfold b; omega
  · unfold b; omega
  · unfold b; omega
  · unfold b; omega
  · intro j; unfold b aQ; omega

theorem pay_c (clean : CleanOdd) (n : Nat) : Transfer (c n) := by
  apply clean
  · unfold c; omega
  · unfold c; omega
  · unfold c; omega
  · unfold c; omega
  · unfold c; omega
  · intro j; unfold c aQ; omega

theorem pay_u (clean : CleanOdd) (n : Nat) : Transfer (u n) := by
  apply clean
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · intro j; unfold u aQ; omega

private theorem conv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have sh := converges_shift x k
  rw [p.1] at sh
  exact sh.symm

private theorem meet {x y T k l o p B C : Nat} {w v : String}
    (h : Path x k T o B w) (g : Path y l T p C v) :
    Converges x → Converges y :=
  fun hx => (conv g).mpr ((conv h).mp hx)

theorem aEq (n : Nat) : a n = aQ (4*n) := by unfold a aQ; omega

theorem transferFamily (rem : OutsideQ) (n : Nat) : Transfer (aQ (4*n)) := by
  have clean := Base0Q12H3Leaves.underOutside rem
  rw [←aEq]
  intro hx
  have hb := pay_b clean n (meet (path_Xa n) (path_Xb n) hx)
  have hc := pay_c clean n (meet (path_Yb n) (path_Xc n) hb)
  have hu := pay_u clean n (meet (path_Yc n) (path_Xu n) hc)
  exact meet (path_Yu n) (path_Ya n) hu

theorem transferMod (rem : OutsideQ) (z : Nat) (hz : z%4=0) :
    Transfer (aQ z) := by
  rw [show z = 4*(z/4) by omega]
  exact transferFamily rem (z/4)

theorem transfer44721 (rem : OutsideQ) : Transfer 44721 := by
  exact transferFamily rem 0

end Base0Q12H1Exterior
