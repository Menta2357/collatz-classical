import Salida545875

namespace Entrada701Densa
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def t (s : Nat) : Nat := 7122437+8388608*s

theorem tStrict (s : Nat) : t s < t (s+1) := by
  unfold t
  omega

theorem tResidue (s : Nat) : t s%8388608=7122437 := by
  unfold t
  omega

/-- The two original prefixes leave odd slopes in the same parameter. -/
theorem leftPrefix (u : Nat) :
    Path (X (Salida545875.a u)) 21 (33614432+387420489*u) 16 100726597
      "OOEOOEOOOOEOEOOEOOOOO" := by
  have base : Path 1637627 21 33614432 16 100726597
      "OOEOOEOOOOEOEOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (Salida545875.a u)=1637627+18874368*u by
    unfold X Salida545875.a
    omega]
  exact liftAffine (z:=9) base (by decide) (by decide) u

theorem rightPrefix (u : Nat) :
    Path (X (Salida545875.b u)) 11 (1708+19683*u) 5 485
      "OEOOEOEOEEE" := by
  have base : Path 14393 11 1708 5 485 "OEOOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (Salida545875.b u)=14393+165888*u by
    unfold X Salida545875.b
    omega]
  exact liftAffine (z:=81) base (by decide) (by decide) u

/-- The first original arm has its own physical clock and book. -/
theorem leftBook (s : Nat) :
    Path (X (Salida545875.a (t s))) 44
      (26644423340+31381059609*s) 20 8804862147797
      "OOEOOEOOOOEOEOOEOOOOOOEEOEEOEEEEEEEEEEEEEEEO" := by
  have base : Path 134431498632443 44 26644423340 20 8804862147797
      "OOEOOEOOOOEOEOOEOOOOOOEEOEEOEEEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (Salida545875.a (t s))=134431498632443+158329674399744*s by
    unfold X Salida545875.a t
    omega]
  exact liftAffine (z:=9) base (by decide) (by decide) s

/-- The second original arm meets the first with its separate physical book. -/
theorem rightBook (s : Nat) :
    Path (X (Salida545875.b (t s))) 34
      (26644423340+31381059609*s) 18 8678327999
      "OEOOEOEOEEEOOEOOOOOOEEOEOOOEEEEOEE" := by
  have base : Path 1181526843449 34 26644423340 18 8678327999
      "OEOOEOEOEEEOOEOOOOOOEEOEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (Salida545875.b (t s))=1181526843449+1391569403904*s by
    unfold X Salida545875.b t
    omega]
  exact liftAffine (z:=81) base (by decide) (by decide) s

/-- A physical common terminal is an oriented entrance to the already
certified exit. The two words and their costs remain separate hypotheses. -/
theorem entranceOfBooks (u n z oa ca ob cb : Nat) (wa wb : String)
    (pa : Path (X (Salida545875.a u)) (21+n) z oa ca wa)
    (pb : Path (X (Salida545875.b u)) (11+n) z ob cb wb) :
    Converges (X (Salida545875.a u)) →
      Converges (X (Salida545875.b u)) := by
  intro hx
  have h := (converges_shift (X (Salida545875.a u)) (21+n)).mpr hx
  rw [pa.1] at h
  rw [←pb.1] at h
  exact (converges_shift (X (Salida545875.b u)) (11+n)).mp h

theorem viaExitOfBooks (u n z oa ca ob cb : Nat) (wa wb : String)
    (ih : Salida545875.Restricted (Salida545875.a u))
    (pa : Path (X (Salida545875.a u)) (21+n) z oa ca wa)
    (pb : Path (X (Salida545875.b u)) (11+n) z ob cb wb) :
    Transfer (Salida545875.a u) :=
  Salida545875.viaExit u ih (entranceOfBooks u n z oa ca ob cb wa wb pa pb)

/-- A selectable later coincidence: both suffixes must be physical books
on the same original parameter and must end at the same state. -/
theorem entranceOfSuffix (u n z oa ca ob cb : Nat) (wa wb : String)
    (pa : Path (33614432+387420489*u) n z oa ca wa)
    (pb : Path (1708+19683*u) n z ob cb wb) :
    Converges (X (Salida545875.a u)) →
      Converges (X (Salida545875.b u)) := by
  intro hx
  have hleft := (converges_shift (X (Salida545875.a u)) 21).mpr hx
  rw [(leftPrefix u).1] at hleft
  have h := (converges_shift (33614432+387420489*u) n).mpr hleft
  rw [pa.1] at h
  rw [←pb.1] at h
  have hright := (converges_shift (1708+19683*u) n).mp h
  rw [←(rightPrefix u).1] at hright
  exact (converges_shift (X (Salida545875.b u)) 11).mp hright

theorem transferOfSuffix (u n z oa ca ob cb : Nat) (wa wb : String)
    (ih : Salida545875.Restricted (Salida545875.a u))
    (pa : Path (33614432+387420489*u) n z oa ca wa)
    (pb : Path (1708+19683*u) n z ob cb wb) :
    Transfer (Salida545875.a u) :=
  Salida545875.viaExit u ih (entranceOfSuffix u n z oa ca ob cb wa wb pa pb)

theorem entranceProgression (s : Nat) :
    Converges (X (Salida545875.a (t s))) →
      Converges (X (Salida545875.b (t s))) := by
  intro hx
  have h := (converges_shift (X (Salida545875.a (t s))) 44).mpr hx
  rw [(leftBook s).1] at h
  rw [←(rightBook s).1] at h
  exact (converges_shift (X (Salida545875.b (t s))) 34).mp h

theorem transferProgression (s : Nat)
    (ih : Salida545875.Restricted (Salida545875.a (t s))) :
    Transfer (Salida545875.a (t s)) :=
  Salida545875.viaExit (t s) ih (entranceProgression s)

/-- The boundary b(0) reaches 1 without a call to an induction hypothesis. -/
theorem rightZeroBook :
    Path (X (Salida545875.b 0)) 49 1 22 111282362468975
      "OEOOEOEOEEEEEOOEOEOEOOOOEEEEEOOEOEOEEEOOOEOEEOEEE" := by
  unfold Path X Salida545875.b
  decide +kernel

theorem rightZeroConverges : Converges (X (Salida545875.b 0)) := by
  apply (converges_shift (X (Salida545875.b 0)) 49).mp
  rw [rightZeroBook.1]
  exact ⟨0,rfl⟩

theorem transferZero (ih : Salida545875.Restricted (Salida545875.a 0)) :
    Transfer (Salida545875.a 0) :=
  Salida545875.viaExit 0 ih (fun _ => rightZeroConverges)

end Entrada701Densa
