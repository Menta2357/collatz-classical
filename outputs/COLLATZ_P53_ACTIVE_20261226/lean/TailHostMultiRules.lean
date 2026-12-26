import TailHostPortsScope
namespace TailHostMultiRules
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock Frontier2047HostPartition
open P53Balance (NewDown weights522)
open HostMulti (J61 J295 J109 J627 J567 J141 J619 J345 J415)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem transferH (u : Nat) (p : Transfer (J61 u)) : Transfer (H u) := by
  unfold J61 at p
  have x := shift_meet (xp ⟨541065761875,5944066965504⟩) 12 (xp ⟨64854660759613,712483534798848⟩) 30 (by decide +kernel) u
  have y := shift_meet (yp ⟨64854660759613,712483534798848⟩) 26 (yp ⟨541065761875,5944066965504⟩) 8 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl]
  exact fun hx => y (p (x hx))

theorem transfer295 (u : Nat) (p : Transfer (H u)) : Transfer (J295 u) := by
  have x := shift_meet (xp ⟨291845973418279,3206175906594816⟩) 29 (xp ⟨541065761875,5944066965504⟩) 12 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨291845973418279,3206175906594816⟩) 25 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (291845973418279+3206175906594816*u)
  exact fun hx => y (p (x hx))

theorem transfer109 (u : Nat) (p : Transfer (H u)) : Transfer (J109 u) := by
  have x := shift_meet (xp ⟨115297174683757,1266637395197952⟩) 34 (xp ⟨541065761875,5944066965504⟩) 12 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨115297174683757,1266637395197952⟩) 30 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (115297174683757+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem transfer627 (u : Nat) (p : Transfer (H u)) : Transfer (J627 u) := by
  have x := shift_meet (xp ⟨691783048102515,7599824371187712⟩) 35 (xp ⟨541065761875,5944066965504⟩) 12 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨691783048102515,7599824371187712⟩) 31 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (691783048102515+7599824371187712*u)
  exact fun hx => y (p (x hx))

theorem transfer567 (u : Nat) (p : Transfer (H u)) : Transfer (J567 u) := by
  have x := shift_meet (xp ⟨518837286076983,5699868278390784⟩) 44 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨518837286076983,5699868278390784⟩) 29 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (518837286076983+5699868278390784*u)
  exact fun hx => y (p (x hx))

theorem transfer141 (u : Nat) (p : Transfer (H u)) : Transfer (J141 u) := by
  have x := shift_meet (xp ⟨129709321519245,1424967069597696⟩) 42 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨129709321519245,1424967069597696⟩) 27 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (129709321519245+1424967069597696*u)
  exact fun hx => y (p (x hx))

theorem transfer619 (u : Nat) (p : Transfer (H u)) : Transfer (J619 u) := by
  have x := shift_meet (xp ⟨614918264980075,6755399441055744⟩) 49 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨614918264980075,6755399441055744⟩) 34 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (614918264980075+6755399441055744*u)
  exact fun hx => y (p (x hx))

theorem transfer345 (u : Nat) (p : Transfer (H u)) : Transfer (J345 u) := by
  have x := shift_meet (xp ⟨345891524051289,3799912185593856⟩) 45 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨345891524051289,3799912185593856⟩) 30 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (345891524051289+3799912185593856*u)
  exact fun hx => y (p (x hx))

theorem transfer415 (u : Nat) (p : Transfer (H u)) : Transfer (J415 u) := by
  have x := shift_meet (xp ⟨461188698735007,5066549580791808⟩) 47 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨461188698735007,5066549580791808⟩) 32 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (461188698735007+5066549580791808*u)
  exact fun hx => y (p (x hx))

theorem transfer2009 (t : Nat) (p : Transfer (H (24+27*t))) : Transfer (Host24.J t) := by
  have x := shift_meet (xp ⟨3390510517714905,3799912185593856⟩) 22 (xp ⟨143198672933971,160489808068608⟩) 0 (by decide +kernel) t
  have y := shift_meet (yp ⟨143198672933971,160489808068608⟩) 10 (yp ⟨3390510517714905,3799912185593856⟩) 32 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H (24+27*t)=143198672933971+160489808068608*t by unfold H; omega] at p
  unfold Host24.J
  exact fun hx => y (p (x hx))


theorem down295 (u : Nat) : NewDown (J295 u) (H u) :=
  AutoRank.sound weights522 ⟨291845973418279,3206175906594816,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down109 (u : Nat) : NewDown (J109 u) (H u) :=
  AutoRank.sound weights522 ⟨115297174683757,1266637395197952,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down627 (u : Nat) : NewDown (J627 u) (H u) :=
  AutoRank.sound weights522 ⟨691783048102515,7599824371187712,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down567 (u : Nat) : NewDown (J567 u) (H u) :=
  AutoRank.sound weights522 ⟨518837286076983,5699868278390784,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down141 (u : Nat) : NewDown (J141 u) (H u) :=
  AutoRank.sound weights522 ⟨129709321519245,1424967069597696,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down619 (u : Nat) : NewDown (J619 u) (H u) :=
  AutoRank.sound weights522 ⟨614918264980075,6755399441055744,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down345 (u : Nat) : NewDown (J345 u) (H u) :=
  AutoRank.sound weights522 ⟨345891524051289,3799912185593856,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down415 (u : Nat) : NewDown (J415 u) (H u) :=
  AutoRank.sound weights522 ⟨461188698735007,5066549580791808,541065761875,5944066965504⟩ (by decide +kernel) u

theorem down2009 (t : Nat) : NewDown (Host24.J t) (H (24+27*t)) := by
  rw [show H (24+27*t)=143198672933971+160489808068608*t by unfold H; omega]
  exact AutoRank.sound weights522 ⟨3390510517714905,3799912185593856,143198672933971,160489808068608⟩ (by decide +kernel) t

theorem solve (i : Nat) (mem : HostMulti.Removed i) (notH : ¬HostAll.Cut i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  rcases mem with h|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact (notH h).elim
  · exact transfer295 t (ih _ (down295 t))
  · exact transfer109 t (ih _ (down109 t))
  · exact transfer627 t (ih _ (down627 t))
  · exact transfer567 t (ih _ (down567 t))
  · exact transfer141 t (ih _ (down141 t))
  · exact transfer619 t (ih _ (down619 t))
  · exact transfer345 t (ih _ (down345 t))
  · exact transfer415 t (ih _ (down415 t))
  · exact transfer2009 t (ih _ (down2009 t))

#print axioms solve
#print axioms transferH
end TailHostMultiRules
