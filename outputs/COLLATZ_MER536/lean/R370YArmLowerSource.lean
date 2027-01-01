import R370XArmEnlarged
namespace R370YArmLowerSource
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths R370AffineCertificate
open R370RegionNineSixteenthsYOnly
open TerrasClock (orbit orbit_add shortcut shortcut_odd shortcut_even)
set_option maxHeartbeats 1500000

theorem linked (i k t : Nat) (ki : k<i) (eq : orbit (Y k) t=Y i)
    (sm : ∀j<i,¬Hard j) (xc : Converges (X k)) : Converges (Y i) := by
  classical
  have yc := joinedTransfer k (not_not.mp (sm k ki)) xc
  have c := (converges_shift (Y k) t).mpr yc
  rwa [eq] at c

theorem armNine (v : Nat) (sm : ∀j<9+27*v,¬Hard j) : Converges (Y (9+27*v)) := by
  have p := shortcut_odd (x:=Y (5+16*v)) (by unfold Y;omega)
  have f : shortcut (Y (5+16*v))=233+648*v := by unfold Y at p ⊢;omega
  have q := shortcut_odd (x:=233+648*v) (by omega)
  have g : shortcut (233+648*v)=350+972*v := by omega
  have p2 := shortcut_even (x:=350+972*v) (by omega)
  have f2 : shortcut (350+972*v)=175+486*v := by omega
  have q2 := shortcut_odd (x:=175+486*v) (by omega)
  have g2 : shortcut (175+486*v)=Y (9+27*v) := by unfold Y;omega
  have es : orbit (Y (5+16*v)) 4=Y (9+27*v) := by
    change shortcut (shortcut (shortcut (shortcut (Y (5+16*v)))))=_
    rw [f,g,f2,g2]
  apply linked _ (5+16*v) 4 (by omega) es sm
  have p3 := shortcut_odd (x:=X (5+16*v)) (by unfold X;omega)
  have f3 : shortcut (X (5+16*v))=26+72*v := by unfold X at p3 ⊢;omega
  have q3 := shortcut_even (x:=26+72*v) (by omega)
  have g3 : shortcut (26+72*v)=13+36*v := by omega
  have ex : orbit (X (5+16*v)) 2=13+36*v := by
    change shortcut (shortcut (X (5+16*v)))=_
    rw [f3,g3]
  apply (converges_shift (X (5+16*v)) 2).mp
  rw [ex]
  apply regionNineSixteenths _ sm <;> omega

theorem armEightLinked (v : Nat) (sm : ∀j<8+9*v,¬Hard j)
    (xc : Converges (X (7+8*v))) : Converges (Y (8+9*v)) := by
  have p := shortcut_odd (x:=Y (7+8*v)) (by unfold Y;omega)
  have f : shortcut (Y (7+8*v))=314+324*v := by unfold Y at p ⊢;omega
  have q := shortcut_even (x:=314+324*v) (by omega)
  have g : shortcut (314+324*v)=157+162*v := by omega
  have p2 := shortcut_odd (x:=157+162*v) (by omega)
  have f2 : shortcut (157+162*v)=Y (8+9*v) := by unfold Y;omega
  have e : orbit (Y (7+8*v)) 3=Y (8+9*v) := by change shortcut (shortcut (shortcut (Y (7+8*v))))=_;rw [f,g,f2]
  exact linked _ (7+8*v) 3 (by omega) e sm xc

theorem armTwentySix (v : Nat) (sm : ∀j<26+27*v,¬Hard j) : Converges (Y (26+27*v)) := by
  have e : 26+27*v=8+9*(2+3*v) := by omega
  rw [e] at sm ⊢
  apply armEightLinked _ sm
  rw [show 7+8*(2+3*v)=2+3*(7+8*v) by omega]
  exact R370XArmEnlarged.armModThree _ (fun j hj => sm j (by omega))

theorem yGuard (i : Nat) (r : i%27=9 ∨ i%27=26) (sm : ∀j<i,¬Hard j) : Converges (Y i) := by
  have e := Nat.mod_add_div i 27
  rcases r with r|r
  · rw [show i=9+27*(i/27) by omega] at sm ⊢
    exact armNine _ sm
  · rw [show i=26+27*(i/27) by omega] at sm ⊢
    exact armTwentySix _ sm

theorem exclude_guard (i : Nat) (r : i%27=9 ∨ i%27=26) (sm : ∀j<i,¬Hard j)
    (xc : Converges (X i)) : ¬Hard i :=
  arms_exclude _ xc (yGuard i r sm)
end R370YArmLowerSource
