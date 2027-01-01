import R370YArmEightCounted
namespace R370XArmShortOddRun
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths R370XArmAdaptiveYFusion R370RegionNineSixteenthsYOnly R370AffineCertificate
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false

theorem shortRatio (h : Nat) (hh : h≤6) : 3^h<12*2^h := by
  have c : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shortMargin (h : Nat) (hp : 1≤h) (hh : h≤6) : 3^h+12≤12*2^h := by
  have c : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem armShort (i h u : Nat) (hi : 2≤i) (hp : 1≤h) (hh : h≤6)
    (entry : i+1=2^h*u) (odd : u%2=1)
    (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  let U:=3^h*u
  have up : 0<u := by omega
  have parity : U%2=1 := by
    unfold U
    rw [Nat.mul_mod,odd]
    have p : 3^h%2=1 := by
      have c : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [p]
  by_cases phase : U%4=3
  · exact R370XArmAdaptiveOddRun.armX i h u hi entry phase sm
  have ph : U%4=1 := by omega
  have d3 : U%3=0 := by
    obtain ⟨a,rfl⟩ : ∃a,h=a+1 := ⟨h-1,by omega⟩
    unfold U;rw [pow_succ, Nat.mul_assoc,show 3^a*(3*u)=3*(3^a*u) by ac_rfl];omega
  let j := (U-9)/12
  have eU : U=12*j+9 := by dsimp [j];omega
  have ratio := Nat.mul_le_mul_right u (shortMargin h hp hh)
  rw [Nat.add_mul,Nat.mul_assoc,←entry] at ratio
  have ji : j<i := by change U+12*u≤12*(i+1) at ratio;omega
  have a : orbit i h+1=U := oddRun_endpoint entry
  have e : X i+1=2^h*(3*u) := by unfold X;rw [show 2^h*(3*u)=3*(2^h*u) by ac_rfl,←entry];omega
  have b : orbit (X i) h+1=3*U := by
    have q := oddRun_endpoint e
    unfold U
    rw [show 3*(3^h*u)=3^h*(3*u) by ac_rfl]
    exact q
  have ae : orbit i (h+2)=X j := by
    rw [orbit_add]
    change shortcut (shortcut (orbit i h))=X j
    have f := shortcut_even (x:=orbit i h) (by omega)
    have g := shortcut_even (x:=shortcut (orbit i h)) (by omega)
    unfold X
    omega
  have be : orbit (X i) (h+2)=Y j := by
    rw [orbit_add]
    change shortcut (shortcut (orbit (X i) h))=Y j
    have f := shortcut_even (x:=orbit (X i) h) (by omega)
    have g := shortcut_odd (x:=shortcut (orbit (X i) h)) (by omega)
    unfold Y
    omega
  have c := regionNineSixteenths i sm i (by omega) (by omega)
  have xc := (converges_shift i (h+2)).mpr c
  rw [ae] at xc
  classical
  have yc := joinedTransfer j (not_not.mp (sm j ji)) xc
  apply (converges_shift (X i) (h+2)).mp
  rwa [be]

theorem shortGuard (i : Nat) (hi : 2≤i) (r : (i+1)%128≠0)
    (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  by_cases ev : i%2=0
  · exact R370XArmEnlarged.armEven i hi ev sm
  have hh : (i+1)%4=2 ∨ (i+1)%8=4 ∨ (i+1)%16=8 ∨ (i+1)%32=16 ∨ (i+1)%64=32 ∨ (i+1)%128=64 := by omega
  rcases hh with a|a|a|a|a|a
  · exact armShort i 1 ((i+1)/2) hi (by decide) (by decide) (by norm_num <;> omega) (by omega) sm
  · exact armShort i 2 ((i+1)/4) hi (by decide) (by decide) (by norm_num <;> omega) (by omega) sm
  · exact armShort i 3 ((i+1)/8) hi (by decide) (by decide) (by norm_num <;> omega) (by omega) sm
  · exact armShort i 4 ((i+1)/16) hi (by decide) (by decide) (by norm_num <;> omega) (by omega) sm
  · exact armShort i 5 ((i+1)/32) hi (by decide) (by decide) (by norm_num <;> omega) (by omega) sm
  · exact armShort i 6 ((i+1)/64) hi (by decide) (by decide) (by norm_num <;> omega) (by omega) sm

theorem shortYBank (r : YRow) (rs : List YRow) (mem : r∈rs) (good : goodBank rs) (v : Nat)
    (hi : 2≤eval r.idx v) (guard : (eval r.idx v+1)%128≠0)
    (sm : ∀j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) :=
  arms_exclude _ (shortGuard _ hi guard sm) (armY r v (bank_mem r rs mem good) sm)
end R370XArmShortOddRun
