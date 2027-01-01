import PhaseSeven
import A1563P28Chain110

namespace P28N21
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def j (k : Nat) := 1131526230731283793148997322094524451782656*k-871696101
def v (k : Nat) := 8621666959624149980193489071536387129344*k-6641891
def d (k : Nat) := 2^110*k-1
def left (k : Nat) := 3^21*d k-1
def right (k : Nat) := 3^22*d k-1

theorem xj (k : Nat) (hk : 0<k) :
    Path (X (j k)) 53 (X (v k)) 29 7958706544728151
      "OOEEOOOOOEEEOOOEOOEOEOEEOOEOEEEOOEEEOOOOEOEOEOOOOEEEE" := by
  have base : Path 3394578692193851379446991966283570740259667 53
      25865000878872449940580467214609141462361 29 7958706544728151
      "OOEEOOOOOEEEOOOEOOEOEOEEOOEOEEEOOEEEOOOOEOEOEOOOOEEEE" := by
    unfold Path; decide +kernel
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show X (j (t+1)) = 3394578692193851379446991966283570740259667+
        3394578692193851379446991966283573355347968*t by unfold X j; omega,
      show X (v (t+1)) = 25865000878872449940580467214609141462361+
        25865000878872449940580467214609161388032*t by unfold X v; omega]
  exact liftAffine (z:=376873942297556594410389504) base
    (by decide) (by decide) t

theorem yj (k : Nat) (hk : 0<k) :
    Path (Y (j k)) 62 (12275771901496104171017682681933635498738+
      12275771901496104171017682681933644955648*(k-1)) 32
      3128217150871788947
      "OEEOEOOEOEOEOOEEOEOOOOOEEOOOOEEEOEEEOEEEOOOOOOEEOOOOEOEEEEEEEO" := by
  have base : Path 30551208229744662415022927696552136662337005 62
      12275771901496104171017682681933635498738 32 3128217150871788947
      "OEEOEOOEOEOEOOEEOEOOOOOEEOOOOEEEOEEEOEEEOOOOOOEEOOOOEOEEEEEEEO" := by
    unfold Path; decide +kernel
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show Y (j (t+1)) = 30551208229744662415022927696552136662337005+
        30551208229744662415022927696552160198131712*t by unfold Y j; omega,
      show t+1-1=t by omega]
  exact liftAffine (z:=6624737266949237011120128) base
    (by decide) (by decide) t

theorem yv (k : Nat) (hk : 0<k) :
    Path (Y (v k)) 9 (12275771901496104171017682681933635498738+
      12275771901496104171017682681933644955648*(k-1)) 3 79
      "OOEEEEOEE" := by
  have base : Path 232785007909852049465224204931482273161251 9
      12275771901496104171017682681933635498738 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show Y (v (t+1)) = 232785007909852049465224204931482273161251+
        232785007909852049465224204931482452492288*t by unfold Y v; omega,
      show t+1-1=t by omega]
  exact liftAffine (z:=454658218573929784111766025256801665024) base
    (by decide) (by decide) t

theorem leftBook (k : Nat) (hk : 0<k) : Path (left k) 2 (X (j k)) 0 0 "EE" := by
  have base : Path 13578314768775405517787967865134282961038668 2
      3394578692193851379446991966283570740259667 0 0 "EE" := by
    unfold Path; decide +kernel
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show left (t+1) = 13578314768775405517787967865134282961038668+
        13578314768775405517787967865134293421391872*t by unfold left d; simp only [Nat.reducePow]; omega,
      show X (j (t+1)) = 3394578692193851379446991966283570740259667+
        3394578692193851379446991966283573355347968*t by unfold X j; omega]
  exact liftAffine (z:=3394578692193851379446991966283573355347968) base
    (by decide) (by decide) t

theorem rightBook (k : Nat) (hk : 0<k) : Path (right k) 2 (Y (j k)) 1 2 "EO" := by
  have base : Path 40734944306326216553363903595402848883116006 2
      30551208229744662415022927696552136662337005 1 2 "EO" := by
    unfold Path; decide +kernel
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show right (t+1) = 40734944306326216553363903595402848883116006+
        40734944306326216553363903595402880264175616*t by unfold right d; simp only [Nat.reducePow]; omega,
      show Y (j (t+1)) = 30551208229744662415022927696552136662337005+
        30551208229744662415022927696552160198131712*t by unfold Y j; omega]
  exact liftAffine (z:=10183736076581554138340975898850720066043904) base
    (by decide) (by decide) t

theorem safe (k : Nat) (hk : 0<k) : P53Three.Safe (v k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show v (t+1) = 8621666959624149980193489071536380487453+
        8621666959624149980193489071536387129344*t by unfold v; omega]
  exact P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel)

theorem phase (k : Nat) (hk : 0<k) : v k%2048=1821 := by
  unfold v
  omega

theorem jphase (k : Nat) (hk : 0<k) : j k%2048=283 := by
  unfold j
  omega

theorem paid (src : PhaseSeven.Sources) (k : Nat) (hk : 0<k) : Transfer (v k) := by
  by_cases direct : Base0Direct27.Direct (v k)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (v k)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hv := P53Three.uOfSafe (safe k hk) direct fav
  have ph := phase k hk
  exact src _ hv.1 (PhaseSeven.avoidsParent hv (by omega) (by omega) (by omega))
    (by omega) (by omega)

theorem down (k : Nat) (hk : 0<k) :
    4096*(2*v k+1)<729*(2*j k+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold v j
  omega

theorem downRank (k : Nat) (hk : 0<k) : P53Three.Down (j k) (v k) := by
  have hj := jphase k hk
  have hv := phase k hk
  have ndj : j k%1179648≠771 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    unfold j
    omega
  have ndv : v k%1179648≠771 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    unfold v
    omega
  have wj : P53Three.weight (j k)=1 := by
    simp [P53Three.weight, hj, ndj]
  have wv : P53Three.weight (v k)=1 := by
    simp [P53Three.weight, hv, ndv]
  simpa [P53Three.Down, P53Three.rank, wj, wv] using down k hk

theorem transport (k : Nat) (hk : 0<k) (tr : Transfer (v k)) : Transfer (j k) := by
  intro hx
  have xshift := converges_shift (X (j k)) 53
  rw [(xj k hk).1] at xshift
  have hxi : Converges (X (v k)) := xshift.mpr hx
  have hyi : Converges (Y (v k)) := tr hxi
  have vshift := converges_shift (Y (v k)) 9
  rw [(yv k hk).1] at vshift
  have htail := vshift.mpr hyi
  have jshift := converges_shift (Y (j k)) 62
  rw [(yj k hk).1] at jshift
  exact jshift.mp htail

theorem step (src : PhaseSeven.Sources) (k : Nat) (hk : 0<k) :
    Converges (left k) → Converges (right k) := by
  intro hx
  have leftShift := converges_shift (left k) 2
  rw [(leftBook k hk).1] at leftShift
  have hxi : Converges (X (j k)) := leftShift.mpr hx
  have hyi := transport k hk (paid src k hk) hxi
  have rightShift := converges_shift (right k) 2
  rw [(rightBook k hk).1] at rightShift
  exact rightShift.mp hyi

end P28N21
