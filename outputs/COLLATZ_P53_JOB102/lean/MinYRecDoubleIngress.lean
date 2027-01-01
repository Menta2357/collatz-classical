import MinYRecDoubleAdmission
namespace MinYRecDoubleIngress
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore MinYRecDoubleAdmission
set_option maxHeartbeats 6000000
def s167 : Prog := ⟨138543907739762016813574044157211909589402657819257433885544189071136144491566107074174065,2867332068241053663574749652517377604071053383924737727172544414328192887148591001756499968⟩
def h167 : Prog := ⟨3740685508973574453966499192244721558913871761119950714909693104920675901272284891002699754,77417965842508448916518240617969195309918441365967918633658699186861207953011957047425499136⟩
def x167 : Prog := ⟨167221673234115889100722932468863795351112116625306787263290275853306467888010362879,3460852764957030814134399918525033979561259211568590341522933506378287432477412687872⟩
def y167 : Prog := ⟨21595034138586463079357282916867062956441260972267128432187630140010961352011924007826710456,446935090185551647333339109385509607701079683067219242384497301251853578690984568330058203136⟩
def q167 (w : Nat) := 104062302732540673262254+2153693963075557766310747*w
theorem L167 : run s167 26 = some x167 := by decide +kernel
theorem R167 : run h167 26 = some y167 := by decide +kernel
theorem linkX167 (w : Nat) : MinYRecDoubleSource.x.at (q167 w) = x167.at w := by
  simp only [MinYRecDoubleSource.x,q167,x167,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkY167 (w : Nat) : MinYRecDoubleSource.y.at (q167 w) = y167.at w := by
  simp only [MinYRecDoubleSource.y,q167,y167,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkA1167 (w : Nat) : MinYRecDoubleSource.a1.at (q167 w) = 3*(j167_1.at w)+2 := by
  simp only [MinYRecDoubleSource.a1,q167,j167_1,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkB1167 (w : Nat) : MinYRecDoubleSource.b1.at (q167 w) = 27*(j167_1.at w)+20 := by
  simp only [MinYRecDoubleSource.b1,q167,j167_1,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkA2167 (w : Nat) : MinYRecDoubleSource.a2.at (q167 w) = 3*(j167_2.at w)+2 := by
  simp only [MinYRecDoubleSource.a2,q167,j167_2,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkB2167 (w : Nat) : MinYRecDoubleSource.b2.at (q167 w) = 27*(j167_2.at w)+20 := by
  simp only [MinYRecDoubleSource.b2,q167,j167_2,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem directed167 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat)
    (H1 : C (3*j167_1.at w+2) → C (27*j167_1.at w+20))
    (H2 : C (3*j167_2.at w+2) → C (27*j167_2.at w+20)) :
    C (s167.at w) → C (h167.at w) := by
  have B := MinYRecDoubleSource.transfer C I (q167 w)
  rw [linkA1167,linkB1167,linkA2167,linkB2167,linkX167,linkY167] at B
  exact fun H => (runSound C I w 26 h167 y167 R167).mpr (B H1 H2 ((runSound C I w 26 s167 x167 L167).mp H))
def s1021 : Prog := ⟨30618292587097661358025963174182867748974102552795827231309909482069058509412381616504100456768154836081,590358245621441900593099860777096004434754262496415985185754829925462809321120782132386756494734741471232⟩
def h1021 : Prog := ⟨826693899851636856666701005702937429222300768925487335245367556015864579754134303645610712332740180574186,15939672631778931316013696240981592119738365087403231600015380407987495851670261117574442425357838019723264⟩
def x1021 : Prog := ⟨36956097178979375511409387247395698542399738829977244224192241848224308181738896830928804531666943,712558893789899259031431208892833834278808463546778184176178890823758953139346589933683384598396928⟩
def y1021 : Prog := ⟨4772516413537236727181616628858801835264364683660690605402994655615108419151994760186329258614607624232888,92019971691127278064898248439707610890680312428210492829355762678139435481124580337530031477428668820619264⟩
def q1021 (w : Nat) := 22997835735490969368950853375893747068+443426488243037769948249630619149892803*w
theorem L1021 : run s1021 26 = some x1021 := by decide +kernel
theorem R1021 : run h1021 26 = some y1021 := by decide +kernel
theorem linkX1021 (w : Nat) : MinYRecDoubleSource.x.at (q1021 w) = x1021.at w := by
  simp only [MinYRecDoubleSource.x,q1021,x1021,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkY1021 (w : Nat) : MinYRecDoubleSource.y.at (q1021 w) = y1021.at w := by
  simp only [MinYRecDoubleSource.y,q1021,y1021,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkA11021 (w : Nat) : MinYRecDoubleSource.a1.at (q1021 w) = 3*(j1021_1.at w)+2 := by
  simp only [MinYRecDoubleSource.a1,q1021,j1021_1,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkB11021 (w : Nat) : MinYRecDoubleSource.b1.at (q1021 w) = 27*(j1021_1.at w)+20 := by
  simp only [MinYRecDoubleSource.b1,q1021,j1021_1,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkA21021 (w : Nat) : MinYRecDoubleSource.a2.at (q1021 w) = 3*(j1021_2.at w)+2 := by
  simp only [MinYRecDoubleSource.a2,q1021,j1021_2,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem linkB21021 (w : Nat) : MinYRecDoubleSource.b2.at (q1021 w) = 27*(j1021_2.at w)+20 := by
  simp only [MinYRecDoubleSource.b2,q1021,j1021_2,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem directed1021 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat)
    (H1 : C (3*j1021_1.at w+2) → C (27*j1021_1.at w+20))
    (H2 : C (3*j1021_2.at w+2) → C (27*j1021_2.at w+20)) :
    C (s1021.at w) → C (h1021.at w) := by
  have B := MinYRecDoubleSource.transfer C I (q1021 w)
  rw [linkA11021,linkB11021,linkA21021,linkB21021,linkX1021,linkY1021] at B
  exact fun H => (runSound C I w 26 h1021 y1021 R1021).mpr (B H1 H2 ((runSound C I w 26 s1021 x1021 L1021).mp H))
end MinYRecDoubleIngress
