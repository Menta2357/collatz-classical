import Shadow1175Inverse1607

namespace Shadow1175DifferenceFour
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175Cut19BarrierV2 (j root)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def startLeft : Prog := ⟨176414235283,0⟩
private def startRight : Prog := ⟨58804745095,0⟩
private def cutLeft : Prog := ⟨198466014694,0⟩
private def cutRight : Prog := ⟨198466014698,0⟩
private def center : Prog := ⟨20,0⟩

theorem differenceFour (a : Nat) :
    orbit (3*(8*a+7)-2) 3 = 27*a+22 ∧
    orbit (8*a+7) 3 = 27*a+26 := by
  have l := meet_sound ⟨19,24⟩ 3 ⟨22,27⟩ 0 (by decide +kernel) a
  have r := meet_sound ⟨7,8⟩ 3 ⟨26,27⟩ 0 (by decide +kernel) a
  change orbit (19+24*a) 3=22+27*a at l
  change orbit (7+8*a) 3=26+27*a at r
  constructor
  · rw [show 3*(8*a+7)-2=19+24*a by omega]
    simpa only [Nat.add_comm] using l
  · simpa only [Nat.add_comm] using r

theorem terminal :
    orbit 198466014694 138 = 20 ∧ orbit 198466014698 325 = 20 := by
  exact ⟨meet_sound cutLeft 138 center 0 (by decide +kernel) 0,
    meet_sound cutRight 325 center 0 (by decide +kernel) 0⟩

theorem inverse : Converges 198466014694 → Converges 198466014698 := by
  intro h
  have p := (converges_shift 198466014694 138).mpr h
  rw [terminal.1] at p
  apply (converges_shift 198466014698 325).mp
  rwa [terminal.2]

theorem auxiliary : Transfer (j.at 0) := by
  let singleton : Prog := ⟨10430608156231,0⟩
  have l0 := shift_meet (xp singleton) 36 startLeft 0 (by decide +kernel) 0
  have l1 := shift_meet startLeft 3 cutLeft 0 (by decide +kernel) 0
  have r1 := shift_meet cutRight 0 startRight 3 (by decide +kernel) 0
  have r0 := shift_meet startRight 0 (yp singleton) 36 (by decide +kernel) 0
  rw [xp_at] at l0
  rw [yp_at] at r0
  change Transfer (singleton.at 0)
  exact fun h => r0 (r1 (inverse (l1 (l0 h))))

theorem point : Transfer 49448809036951 :=
  Shadow1175Cut19BarrierV2.firstLink 0 auxiliary
end Shadow1175DifferenceFour
