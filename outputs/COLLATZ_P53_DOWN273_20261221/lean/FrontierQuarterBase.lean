import FrontierQuarterMiddle
namespace FrontierQuarterBase
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet)
open CentralBridge (Below)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
theorem point (ih : Below 33667736358376531) : Transfer 33667736358376531 := by
  have h := CentralBridge.below 33667736358376531 ih
  have p0 := GapSkewFast103.paid 33667736358376531 0 4151822629384191 0 0 h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  change Converges 12455467888152575 → Converges 112099210993373177 at p0
  have p1 := GapSkewFast103.paid 33667736358376531 0 236993570831509 0 0 h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  change Converges 710980712494529 → Converges 6398826412450763 at p1
  have p2 := GapSkewFast103.paid 33667736358376531 0 1997377913839219 0 0 h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  change Converges 5992133741517659 → Converges 53929203673658933 at p2
  have p3 := GapSkewFast103.paid 33667736358376531 0 665792637946437 0 0 h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  change Converges 1997377913839313 → Converges 17976401224553819 at p3
  have p4 := GapSkewFast103.paid 33667736358376531 0 518977828673023 0 0 h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  change Converges 1556933486019071 → Converges 14012401374171641 at p4
  have m0 := shift_meet ⟨101003209075129595,0⟩ 0 ⟨12455467888152575,0⟩ 16 (by decide +kernel) 0
  change Converges 101003209075129595 → Converges 12455467888152575 at m0
  have m1 := shift_meet ⟨112099210993373177,0⟩ 41 ⟨4799119809338090,0⟩ 0 (by decide +kernel) 0
  change Converges 112099210993373177 → Converges 4799119809338090 at m1
  have m2 := shift_meet ⟨4799119809338090,0⟩ 11 ⟨710980712494529,0⟩ 13 (by decide +kernel) 0
  change Converges 4799119809338090 → Converges 710980712494529 at m2
  have m3 := shift_meet ⟨6398826412450763,0⟩ 13 ⟨5992133741517659,0⟩ 24 (by decide +kernel) 0
  change Converges 6398826412450763 → Converges 5992133741517659 at m3
  have m4 := shift_meet ⟨53929203673658933,0⟩ 24 ⟨1997377913839313,0⟩ 24 (by decide +kernel) 0
  change Converges 53929203673658933 → Converges 1997377913839313 at m4
  have m5 := shift_meet ⟨17976401224553819,0⟩ 24 ⟨59248392707879,0⟩ 11 (by decide +kernel) 0
  change Converges 17976401224553819 → Converges 59248392707879 at m5
  have m6 := shift_meet ⟨59248392707879,0⟩ 0 ⟨1556933486019071,0⟩ 38 (by decide +kernel) 0
  change Converges 59248392707879 → Converges 1556933486019071 at m6
  have m7 := shift_meet ⟨14012401374171641,0⟩ 37 ⟨887723517261881,0⟩ 14 (by decide +kernel) 0
  change Converges 14012401374171641 → Converges 887723517261881 at m7
  have e : Salida545875.a 5351342576 = 33667736358376531 := by rfl
  rw [←e] at h ⊢
  apply Salida545875.viaExit 5351342576 h
  intro hx
  change Converges 101003209075129595 at hx
  change Converges 887723517261881
  have h0 := p0 (m0 hx)
  have h1 := p1 (m2 (m1 h0))
  have h2 := p2 (m3 h1)
  have h3 := p3 (m4 h2)
  exact m7 (p4 (m6 (m5 h3)))
#print axioms point
end FrontierQuarterBase
