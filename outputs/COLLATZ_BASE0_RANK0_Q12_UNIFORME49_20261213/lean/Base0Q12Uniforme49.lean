import CollatzResidualBase0Rank0Q12H1Complete

namespace Base0Q12Uniforme49
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Q12H3Leaves (OutsideQ CleanOdd)
open Base0Corte58Q12 (aQ)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def a (n : Nat) : Nat := 44721+93386641873154605056*n
def b (n : Nat) : Nat := 26503+55340232221128654848*n
def c (n : Nat) : Nat := 2871+5997013881313296384*n
def u (n : Nat) : Nat := 392553+819716834902011199488*n
def e0 (n : Nat) : Nat := 1991+4155203974946881536*n

theorem path_Xa (n : Nat) : Path (X (a n)) 14 (e0 n) 5 18449 "OEEEEEOEOEEOEO" := by
  have p : Path 134165 14 1991 5 18449 "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=134165+280159925619463815168*n by unfold X a; omega,
      show e0 n=1991+4155203974946881536*n by unfold e0; rfl]
  exact liftAffine (z:=17099604835172352) p (by decide) (by decide) n

theorem path_Xb (n : Nat) : Path (X (b n)) 18 (e0 n) 8 257033 "OOOEEEEEEOEOEOOOEE" := by
  have p : Path 79511 18 1991 8 257033 "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b n)=79511+166020696663385964544*n by unfold X b; omega,
      show e0 n=1991+4155203974946881536*n by unfold e0; rfl]
  exact liftAffine (z:=633318697598976) p (by decide) (by decide) n
def e1 (n : Nat) : Nat := 4601+9606056659007943744*n

theorem path_Yb (n : Nat) : Path (Y (b n)) 58 (e1 n) 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have p : Path 715601 58 4601 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b n)=715601+1494186269970473680896*n by unfold Y b; omega,
      show e1 n=4601+9606056659007943744*n by unfold e1; rfl]
  exact liftAffine (z:=5184) p (by decide) (by decide) n

theorem path_Xc (n : Nat) : Path (X (c n)) 12 (e1 n) 7 4691 "OOOEOOEOEEEO" := by
  have p : Path 8615 12 4601 7 4691 "OOOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (c n)=8615+17991041643939889152*n by unfold X c; omega,
      show e1 n=4601+9606056659007943744*n by unfold e1; rfl]
  exact liftAffine (z:=4392344151352512) p (by decide) (by decide) n
def e2 (n : Nat) : Nat := 52400+109418989131512359209*n

theorem path_Yc (n : Nat) : Path (Y (c n)) 18 (e2 n) 11 898661 "OEOEOOOOOEEEOEOOEO" := by
  have p : Path 77537 18 52400 11 898661 "OEOEOOOOOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (c n)=77537+161919374795459002368*n by unfold Y c; omega,
      show e2 n=52400+109418989131512359209*n by unfold e2; rfl]
  exact liftAffine (z:=617673396283947) p (by decide) (by decide) n

theorem path_Xu (n : Nat) : Path (X (u n)) 14 (e2 n) 6 6731 "OEEOOOEEEEOOEE" := by
  have p : Path 1177661 14 52400 6 6731 "OEEOOOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (u n)=1177661+2459150504706033598464*n by unfold X u; omega,
      show e2 n=52400+109418989131512359209*n by unfold e2; rfl]
  exact liftAffine (z:=150094635296999121) p (by decide) (by decide) n
def e3 (n : Nat) : Nat := 35771462+74696696580445770553344*n

theorem path_Yu (n : Nat) : Path (Y (u n)) 3 (e3 n) 3 19 "OOO" := by
  have p : Path 10598951 3 35771462 3 19 "OOO" := by
    unfold Path
    decide +kernel
  rw [show Y (u n)=10598951+22132354542354302386176*n by unfold Y u; omega,
      show e3 n=35771462+74696696580445770553344*n by unfold e3; rfl]
  exact liftAffine (z:=2766544317794287798272) p (by decide) (by decide) n

theorem path_Ya (n : Nat) : Path (Y (a n)) 49 (e3 n) 34 62767726945796041 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOO" := by
  have p : Path 1207487 49 35771462 34 62767726945796041 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (a n)=1207487+2521439330575174336512*n by unfold Y a; omega,
      show e3 n=35771462+74696696580445770553344*n by unfold e3; rfl]
  exact liftAffine (z:=4478976) p (by decide) (by decide) n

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

theorem aEq (n : Nat) : a n = aQ n := by unfold a aQ; omega

theorem transferFamily (rem : OutsideQ) (n : Nat) : Transfer (aQ n) := by
  have clean := Base0Q12H3Leaves.underOutside rem
  rw [←aEq]
  intro hx
  have hb := pay_b clean n (meet (path_Xa n) (path_Xb n) hx)
  have hc := pay_c clean n (meet (path_Yb n) (path_Xc n) hb)
  have hu := pay_u clean n (meet (path_Yc n) (path_Xu n) hc)
  exact meet (path_Yu n) (path_Ya n) hu

end Base0Q12Uniforme49
