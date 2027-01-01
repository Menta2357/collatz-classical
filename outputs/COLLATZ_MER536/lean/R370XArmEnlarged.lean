import R370XArmAdaptiveYFusion
namespace R370XArmEnlarged
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths R370AffineCertificate
open R370RegionNineSixteenthsYOnly
open TerrasClock (orbit orbit_add shortcut shortcut_odd shortcut_even)
set_option maxHeartbeats 1500000

theorem armEven (i : Nat) (hi : 2≤i) (ev : i%2=0) (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  by_cases large : 8≤i
  · have s := shortcut_even (x:=X i) (by unfold X;omega)
    apply (converges_shift (X i) 1).mp
    change Converges (shortcut (X i))
    apply regionNineSixteenths _ sm
    · unfold X at s ⊢;omega
    · unfold X at s ⊢;omega
  · have cases : i=2 ∨ i=4 ∨ i=6 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨3,by decide⟩
    · exact ⟨12,by decide⟩
    · exact ⟨6,by decide⟩

theorem armModThree (v : Nat) (sm : ∀j<2+3*v,¬Hard j) : Converges (X (2+3*v)) := by
  by_cases z : v=0
  · subst v;exact ⟨3,by decide⟩
  have p := shortcut_odd (x:=4*v+3) (by omega)
  have f : shortcut (4*v+3)=6*v+5 := by omega
  have q := shortcut_odd (x:=6*v+5) (by omega)
  have g : shortcut (6*v+5)=X (2+3*v) := by unfold X;omega
  have e : orbit (4*v+3) 2=X (2+3*v) := by change shortcut (shortcut (4*v+3))=_;rw [f,g]
  have c := regionNineSixteenths (2+3*v) sm (4*v+3) (by omega) (by omega)
  have a := (converges_shift (4*v+3) 2).mpr c
  rwa [e] at a

theorem armSix (v : Nat) (sm : ∀j<6+27*v,¬Hard j) : Converges (X (6+27*v)) := by
  have p := shortcut_odd (x:=7+32*v) (by omega)
  have f : shortcut (7+32*v)=11+48*v := by omega
  have q := shortcut_odd (x:=11+48*v) (by omega)
  have g : shortcut (11+48*v)=17+72*v := by omega
  have p2 := shortcut_odd (x:=17+72*v) (by omega)
  have f2 : shortcut (17+72*v)=26+108*v := by omega
  have q2 := shortcut_even (x:=26+108*v) (by omega)
  have g2 : shortcut (26+108*v)=13+54*v := by omega
  have p3 := shortcut_odd (x:=13+54*v) (by omega)
  have f3 : shortcut (13+54*v)=X (6+27*v) := by unfold X;omega
  have e : orbit (7+32*v) 5=X (6+27*v) := by
    change shortcut (shortcut (shortcut (shortcut (shortcut (7+32*v)))))=_
    rw [f,g,f2,g2,f3]
  have c := regionNineSixteenths (6+27*v) sm (7+32*v) (by omega) (by omega)
  have a := (converges_shift (7+32*v) 5).mpr c
  rwa [e] at a

theorem newGuard (i : Nat) (hi : 2≤i) (r : i%2=0 ∨ i%3=2 ∨ i%27=6)
    (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  rcases r with a|b|c
  · exact armEven i hi a sm
  · have e := Nat.mod_add_div i 3
    rw [show i=2+3*(i/3) by omega] at sm ⊢
    exact armModThree _ sm
  · have e := Nat.mod_add_div i 27
    rw [show i=6+27*(i/27) by omega] at sm ⊢
    exact armSix _ sm

theorem bank_excludes_new (r : YRow) (rs : List YRow) (mem : r∈rs) (good : goodBank rs) (v : Nat)
    (hi : 2≤eval r.idx v)
    (guard : eval r.idx v%2=0 ∨ eval r.idx v%3=2 ∨ eval r.idx v%27=6)
    (sm : ∀j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) :=
  arms_exclude _ (newGuard _ hi guard sm) (armY r v (bank_mem r rs mem good) sm)
end R370XArmEnlarged
