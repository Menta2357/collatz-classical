import Job95PaletteHistory63Delta1021
import TailExact149
namespace NexoPaletteGuardedIx2Bank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
open NexoPaletteHistoricalBridge63 (Good payLeaf)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O (r : Nat) : Prog := ⟨10976344567366118397+11673330234144325632*r,11673330234144325632*256⟩
def J2 (r : Nat) : Prog := ⟨3097566112026117+3294258113514384*r,3294258113514384*256⟩
def J0 (r : Nat) : Prog := ⟨293363905320114771+311992186885373952*r,311992186885373952*256⟩
theorem point113 (v : Nat) : TailExact149.PointFresh ((J2 113).at v) := by
  apply TailExact149.fresh (J2 113) v (by decide +kernel)
  · rintro ⟨u,E⟩
    dsimp only [J2,Prog.at,HostMulti.J415] at E
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem pay113 (v : Nat) (get : Get ((O 113).at v)) : Transfer ((J2 113).at v) :=
  TailExact149.payExact (p:=J2 113) (w:=v) (by decide +kernel) (by decide +kernel)
    (point113 v)
    (AutoRank.sound weights522 ⟨(O 113).a,(O 113).d,(J2 113).a,(J2 113).d⟩ (by decide +kernel) v)
    ⟨TailExact149.notPhase v (by decide +kernel : TailExact149.neq (J2 113) 167),TailExact149.notPhase v (by decide +kernel : TailExact149.neq (J2 113) 1021)⟩
    (by decide +kernel) get
theorem paidOf (r : Nat)
    (p2 : ∀ v, Get ((O r).at v) → Transfer ((J2 r).at v))
    (p0 : Good (O r) (J0 r))
    (hx : meet (xp (O r)) 53 (xp (J2 r)) 0 = true)
    (hm : meet (yp (J2 r)) 12 (xp (J0 r)) 36 = true)
    (hy : meet (yp (J0 r)) 7 (yp (O r)) 36 = true)
    (v : Nat) (get : Get ((O r).at v)) : Transfer ((O r).at v) := by
  have Hx := shift_meet (xp (O r)) 53 (xp (J2 r)) 0 hx v
  have Hm := shift_meet (yp (J2 r)) 12 (xp (J0 r)) 36 hm v
  have Hy := shift_meet (yp (J0 r)) 7 (yp (O r)) 36 hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at Hm
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (payLeaf (O r) (J0 r) p0 v get (Hm (p2 v get (Hx H))))
theorem paid110 (v : Nat) (get : Get ((O 110).at v)) : Transfer ((O 110).at v) :=
  paidOf 110 (payLeaf (O 110) (J2 110) (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v get
theorem paid113 (v : Nat) (get : Get ((O 113).at v)) : Transfer ((O 113).at v) :=
  paidOf 113 pay113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v get
#print axioms paidOf
#print axioms paid110
#print axioms paid113
end NexoPaletteGuardedIx2Bank
