import TailH200ZeroCRTV2
namespace TailH200Common27Minus7V2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailH200ZeroCRTV2 (D J)
open TailH200ZeroDyadic (A jump physical)
open TailH200ThreePorts (u zeroPort)
open TailH200TernaryZeroOne (last)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Port (a : Nat) := Converges (27*a-7) → Converges a
def oddA (j : Nat) := 32869+59049*j
def evenB (h t : Nat) := 2+3^h*D h 14 t
def evenA (h t : Nat) := 1+3*(evenB h t/64)
private theorem revShift (a b l r k : Nat) (L : orbit a k=l) (R : orbit b k=r) :
    (Converges b → Converges a) ↔ (Converges r → Converges l) := by
  have x := converges_shift a k
  have y := converges_shift b k
  rw [L] at x
  rw [R] at y
  exact ⟨fun h c => x.mpr (h (y.mp c)),fun h c => x.mp (h (y.mpr c))⟩
theorem oddPhysical (j : Nat) :
    orbit (u (2*j+1)) 6=oddA j ∧ orbit (81*u (2*j+1)+1) 6=27*oddA j-7 := by
  constructor
  · have e := meet_sound ⟨77911,139968⟩ 6 ⟨32869,59049⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at e
    rw [show u (2*j+1)=77911+139968*j by unfold u;omega]
    exact e
  · have e := meet_sound ⟨6310792,11337408⟩ 6 ⟨887456,1594323⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at e
    rw [show 81*u (2*j+1)+1=6310792+11337408*j by unfold u;omega,
        show 27*oddA j-7=887456+1594323*j by unfold oddA;omega]
    exact e
theorem oddPort (j : Nat) : Transfer (last.at (2*j+1)) ↔ Port (oddA j) := by
  obtain ⟨L,R⟩ := oddPhysical j
  exact (zeroPort (2*j+1)).trans (revShift _ _ _ _ _ L R)
theorem complementPhysical (h t : Nat) :
    orbit (evenB h t) 6=evenA h t ∧ orbit (3*evenB h t-4) 6=27*evenA h t-7 := by
  have mod : evenB h t%64=16 := (TailH200ZeroCRTV2.holdoutGuard h t).1
  let v := evenB h t/64
  have e : evenB h t=16+64*v := by dsimp [v];omega
  have l := meet_sound ⟨16,64⟩ 6 ⟨1,3⟩ 0 (by decide +kernel) v
  have r := meet_sound ⟨44,192⟩ 6 ⟨20,81⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at l r
  constructor
  · rw [e]
    exact l
  · rw [e,show 3*(16+64*v)-4=44+192*v by omega]
    have eq : 27*evenA h t-7=20+81*v := by unfold evenA v;omega
    rwa [eq]
theorem complementPort (h t : Nat) : Transfer (last.at (2*J h 14 t)) ↔ Port (evenA h t) := by
  let j := J h 14 t
  let d := D h 14 t
  have eq : A j=2+4^h*d := TailH200ZeroCRTV2.affineA h 14 t
  obtain ⟨L,R⟩ := physical j
  have N0 := (zeroPort (2*j)).trans (revShift _ _ _ _ _ L R)
  rw [eq] at N0
  obtain ⟨U,V⟩ := jump h d
  have N1 := N0.trans (revShift _ _ _ _ _ U V)
  change Transfer (last.at (2*j)) ↔ (Converges (3*evenB h t-4) → Converges (evenB h t)) at N1
  obtain ⟨X,Y⟩ := complementPhysical h t
  exact N1.trans (revShift _ _ _ _ _ X Y)
theorem oddClass (j : Nat) : oddA j%9=1 := by unfold oddA;omega
private theorem splitClass (n : Nat) (m3 : n%3=2) (m64 : n%64=16) :
    (1+3*(n/64))%9=4 := by
  have eq : n=16+64*(n/64) := by omega
  have mv : (n/64)%3=1 := by omega
  omega
theorem evenClass (h t : Nat) : evenA h t%9=4 := by
  have hd : 3∣D h 14 t := by
    refine ⟨3344*44287^h*(64*35983)+14*43^h*(59049*51)+(59049*64)*(t+1),?_⟩
    unfold D
    omega
  obtain ⟨d,e⟩ := hd
  have E : evenB h t%3=2 := by
    unfold evenB
    rw [e,show 3^h*(3*d)=3*(3^h*d) by ac_rfl]
    omega
  have mod : evenB h t%64=16 := (TailH200ZeroCRTV2.holdoutGuard h t).1
  exact splitClass (evenB h t) E mod
theorem disjoint (j h t : Nat) : oddA j≠evenA h t := by
  intro e
  have x := oddClass j
  rw [e,evenClass] at x
  contradiction
end TailH200Common27Minus7V2
