import MinYRecDoubleIngress
import Q19Last
namespace MinYRecDouble1021Active
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def t (w : Nat) := 5592994025642423450973648446008835833111500321677592977959174070261+107839786668602559178668060348078522694548577690162289924414440996864*w
def origin (w : Nat) := 38539744215710504881624852355003214797450153103371868751110793198544392039501739644263293871346765709798397+743093551580783169761905970077876168818087056490523084090978783961363011852669077814686011207680722443698176*w
def j1 : Prog := ⟨227058261067649283142099275247999171844503995371380188513437133915490149468603782129226575042561702721,4377961843445141047489113347437571077808999200031405163578443105221175008088145448552550714972550725632⟩
def j2 : Prog := ⟨170293695800736962356574456435999378883377996528535141385077850436617612101452836596919931281921272513,3283471382583855785616835010578178308356749400023553872683832328915881256066109086414413036229413044224⟩
theorem origin_at (w : Nat) : Q19Second.org (t w)=origin w := by
  unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad t origin
  omega
theorem s_at (w : Nat) : Q19Second.z.at (t w)=MinYRecDoubleIngress.s1021.at w := by
  simp only [Q19Second.z,Prog.at,t,MinYRecDoubleIngress.s1021,WMinPhysicalReuseCore.Prog.at]
  omega
theorem h_at (w : Nat) : Q19Second.highZ.at (t w)=MinYRecDoubleIngress.h1021.at w := by
  simp only [Q19Second.highZ,Q19Second.z,Prog.at,t,MinYRecDoubleIngress.h1021,WMinPhysicalReuseCore.Prog.at]
  omega
theorem inv (n : Nat) : Converges (WMinReturn911.F n) ↔ Converges n := by
  have E : WMinReturn911.F n=TerrasClock.shortcut n := by
    unfold WMinReturn911.F TerrasClock.shortcut
    split <;> split <;> omega
  rw [E]
  have H := converges_shift n 1
  change Converges (TerrasClock.shortcut n) ↔ Converges n at H
  exact H
theorem leaf1 (w : Nat) (get : Get (origin w)) : Transfer (j1.at w) := by
  have down : NewDown (origin w) (j1.at w) := by
    exact AutoRank.sound weights522 ⟨38539744215710504881624852355003214797450153103371868751110793198544392039501739644263293871346765709798397,743093551580783169761905970077876168818087056490523084090978783961363011852669077814686011207680722443698176,j1.a,j1.d⟩ (by decide +kernel) w
  exact Q19Exact.payExact (p:=j1) (w:=w) (by decide +kernel) (by decide +kernel) down
    (by dsimp [j1,Prog.at];omega) (by decide +kernel) get
theorem leaf2 (w : Nat) (get : Get (origin w)) : Transfer (j2.at w) := by
  have down : NewDown (origin w) (j2.at w) := by
    exact AutoRank.sound weights522 ⟨38539744215710504881624852355003214797450153103371868751110793198544392039501739644263293871346765709798397,743093551580783169761905970077876168818087056490523084090978783961363011852669077814686011207680722443698176,j2.a,j2.d⟩ (by decide +kernel) w
  exact Q19Exact.payExact (p:=j2) (w:=w) (by decide +kernel) (by decide +kernel) down
    (by dsimp [j2,Prog.at];omega) (by decide +kernel) get
theorem paid (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  have g : Get (origin w) := origin_at w ▸ get
  have H1 := leaf1 w g
  have H2 := leaf2 w g
  have B := MinYRecDoubleIngress.directed1021 Converges inv w
  have E1 : j1.at w=MinYRecDoubleAdmission.j1021_1.at w := by rfl
  have E2 : j2.at w=MinYRecDoubleAdmission.j1021_2.at w := by rfl
  unfold Transfer X Y at H1 H2
  rw [E1] at H1
  rw [E2] at H2
  have core := B H1 H2
  have l := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t w)
  have r := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t w)
  rw [s_at] at l
  rw [h_at] at r
  exact Q19Last.transfer_of_bridge _ get (fun h => r (core (l h)))
#print axioms paid
end MinYRecDouble1021Active

