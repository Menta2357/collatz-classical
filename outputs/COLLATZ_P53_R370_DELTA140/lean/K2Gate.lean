import K2Live438
import K2Labels
namespace K2Gate
open CentralBridge CollatzCharacterBridge.CoberturaInverted K2Period K2LiveBook
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
def Extra (C : Nat → Prop) := Rest (fun i => K2Live438.Updated i ∨ C i)
theorem outside (C : Nat → Prop) (rem : Extra C) (i : Nat)
    (li : LiveNow i) (off : ¬C i) (ha : ¬R370O2Band85.Updated i) : Transfer i := by
 by_cases u : K2Live438.Updated i
 · rcases u with ((((((old|d)|c)|g)|asyn)|comp)|late)
   · exact False.elim (ha old)
   · obtain ⟨r,rfl⟩ := d
     exact R370Direct142.pay r
   · obtain ⟨v,rfl,hv⟩ := c
     exact R370Cut149.pay v hv
   · exact R370GlobalSync160.direct 160 i g.2.2
   · exact R370Async360.direct 360 i asyn.2.2
   · exact K2Composite.pay i comp
   · exact K2Live438.pay i late
 · exact rem i li (fun bad => bad.elim u off)
theorem gate (C : Nat → Prop) (hc : ∀ i, C i → i%2048=1137) (rem : Extra C)
    (s : Row) (net : Bool) (ad : Admitted s net) (z : Nat) :
    Transfer (s.j z) ↔ (R370O2Band85.Updated (s.j z) →
      (net=true → ¬CompressionDelta.Updated (s.j z)) → Transfer (s.j z)) := by
 obtain ⟨_,_,li,off,cn⟩ := ad z
 refine ⟨fun h _ _ => h,fun h => ?_⟩
 by_cases ha : R370O2Band85.Updated (s.j z)
 · exact h ha cn
 · exact outside C rem _ li (fun cc => off (hc _ cc)) ha
theorem syncLift (i k r0 : Nat) (res : i%2^k=r0)
    (meet : orbit (X r0) k=orbit (Y r0) k)
    (cnt : oddCount (X r0) k=oddCount (Y r0) k+2) : Transfer i := by
 apply R370GlobalSync160.direct k
 have form : i=r0+2^k*(i/2^k) := by rw [←res,Nat.mod_add_div]
 generalize i/2^k=v at form
 subst i
 unfold R370GlobalSync160.Sync
 have hx : X (r0+2^k*v)=X r0+2^k*(3*v) := by unfold X; ring
 have hy : Y (r0+2^k*v)=Y r0+2^k*(27*v) := by unfold Y; ring
 rw [hx,hy,(R370Cut149.liftOrbit k (X r0) _).2,(R370Cut149.liftOrbit k (Y r0) _).2,meet,cnt,pow_add]
 ring
theorem pay (s : Row) (a b k r0 : Nat) (ok : s.ok a b)
    (base : (s.residue+Q*a)%2^k=r0) (step : Q*b%2^k=0)
    (meet : orbit (X r0) k=orbit (Y r0) k)
    (cnt : oddCount (X r0) k=oddCount (Y r0) k+2) (z : Nat) : Transfer (s.j z) := by
 apply syncLift _ k r0 _ meet cnt
 have h := K2Period.form s a b ok z
 have e : s.j z = s.residue+Q*(a+b*quotient z) := by
   unfold Row.j
   rw [h,Nat.add_sub_cancel,Nat.add_mul,Nat.add_sub_cancel,Nat.mul_right_comm 3,
       Nat.mul_div_cancel_left _ (by exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))]
 rw [e,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,Nat.add_mod,base,Nat.mul_mod,step,
     Nat.zero_mul,Nat.zero_mod,Nat.add_zero,← base,Nat.mod_mod]
end K2Gate
