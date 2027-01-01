import Job49CommonHistoricDelta
namespace HistoricalV7Get167
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem v7a0 (t : Nat) (get : Rest28Triple.Get (Port1021HoldoutV7Down273.a0 t)) : Transfer (Port1021HoldoutV7Down273.a0 t) := by
  have gp : Rest28Triple.Get (1248197324663805+5699868278390784*t) := get
  have u1 : Transfer (41653557572019+190210142896128*t) :=
    Rest28Triple.pay (a:=1248197324663805) (d:=5699868278390784) (w:=t) (p:=⟨41653557572019,190210142896128⟩) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) gp
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨1248197324663805,5699868278390784⟩) 46
    (Phase85Unweighted.xp ⟨41653557572019,190210142896128⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨41653557572019,190210142896128⟩) 19
    (Phase85Unweighted.yp ⟨1248197324663805,5699868278390784⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e0 hx))

theorem v7a1 (t : Nat) (get : Rest28Triple.Get (Port1021HoldoutV7Down273.a1 t)) : Transfer (Port1021HoldoutV7Down273.a1 t) := by
  have gp : Rest28Triple.Get (11222966811847677+11399736556781568*t) := get
  have u1 : Transfer (374521307640243+380420285792256*t) :=
    Rest28Triple.pay (a:=11222966811847677) (d:=11399736556781568) (w:=t) (p:=⟨374521307640243,380420285792256⟩) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) gp
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨11222966811847677,11399736556781568⟩) 47
    (Phase85Unweighted.xp ⟨374521307640243,380420285792256⟩) 31 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨374521307640243,380420285792256⟩) 19
    (Phase85Unweighted.yp ⟨11222966811847677,11399736556781568⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e0 hx))

theorem j5 (t : Nat) (hg : PortV7J5Down273.Guard t) (get : Rest28Triple.Get (PortV7J5Down273.a0 t)) : Transfer (PortV7J5Down273.a0 t) := by
  have gp : Rest28Triple.Get (8373032672652285+11399736556781568*t) := get
  have u1 : Transfer (279416236192179+380420285792256*t) :=
    Rest28Triple.pay (a:=8373032672652285) (d:=11399736556781568) (w:=t) (p:=⟨279416236192179,380420285792256⟩) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) gp
  obtain ⟨h,q,hz,cut⟩ := hg
  have entrance : Converges (X (PortV7J5Down273.a0 t)) → Converges (X (279416236192179+380420285792256*t)) := by
    intro hx
    have eA := Phase85Unweighted.meet_sound (Phase85Unweighted.xp ⟨8373032672652285,11399736556781568⟩) 46
      ⟨302451406214705,411782264189298⟩ 0 (by decide +kernel) t
    have eC := Phase85Unweighted.meet_sound (Phase85Unweighted.xp ⟨279416236192179,380420285792256⟩) 30
      ⟨907354218644117,1235346792567894⟩ 0 (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at eA eC
    change orbit (X (PortV7J5Down273.a0 t)) 46 = PortV7J5Down273.z t at eA
    change orbit (X (279416236192179+380420285792256*t)) 30 =
      907354218644117+1235346792567894*t at eC
    rw [show 907354218644117+1235346792567894*t=3*PortV7J5Down273.z t+2 by unfold PortV7J5Down273.z; omega] at eC
    have g := (converges_shift (X (PortV7J5Down273.a0 t)) 46).mpr hx
    rw [eA] at g
    have gp := (converges_shift (PortV7J5Down273.z t) (h+2)).mpr g
    rw [PortV7OddRunKernel.join h q (PortV7J5Down273.z t) hz cut] at gp
    have gC := (converges_shift (3*PortV7J5Down273.z t+2) (h+2)).mp gp
    rw [←eC] at gC
    exact (converges_shift (X (279416236192179+380420285792256*t)) 30).mp gC
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨279416236192179,380420285792256⟩) 19
    (Phase85Unweighted.yp ⟨8373032672652285,11399736556781568⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (entrance hx))

theorem j1 (t : Nat) (get : Rest28Triple.Get (PortV7J1OddBlind2.a0 t)) : Transfer (PortV7J1OddBlind2.a0 t) := by
  have gp : Rest28Triple.Get (14072900951043069+22799473113563136*t) := get
  have u1 : Transfer (469626379088307+760840571584512*t) :=
    Rest28Triple.pay (a:=14072900951043069) (d:=22799473113563136) (w:=t) (p:=⟨469626379088307,760840571584512⟩) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) gp
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨14072900951043069,22799473113563136⟩) 48
    (Phase85Unweighted.xp ⟨469626379088307,760840571584512⟩) 32 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨469626379088307,760840571584512⟩) 19
    (Phase85Unweighted.yp ⟨14072900951043069,22799473113563136⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e0 hx))
#print axioms v7a0
#print axioms v7a1
#print axioms j5
#print axioms j1
end HistoricalV7Get167
