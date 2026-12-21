import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51R15Adaptive
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%256=135)
    (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,h,c,pre,entry,odd,phase⟩
      cases pre <;> try omega
      rename_i q
      have hm : (51+81*q)%16=4 := by omega
      rcases h with _|_|_|k
      · rw [show (2:Nat)^0=1 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1)=2 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1+1)=4 by decide] at entry
        rw [show (3:Nat)^(0+1+1)=9 by decide] at phase
        omega
      · have he : 2^(k+1+1+1)*c = 8*(2^k*c) := by
          rw [show k+1+1+1=k+3 by omega, Nat.pow_add, show (2:Nat)^3=8 by decide]
          ac_rfl
        rw [he] at entry
        omega
    · rintro ⟨_,_,_,_,_,rowBank,_,_,_⟩
      cases rowBank <;> unfold A11Favorable.a at res <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49




private theorem added135Phase {i : Nat} (h : R107Adaptive.Added135 i) : i%2048=1137 := by
  obtain ⟨t, rfl⟩ := h
  unfold R107Adaptive.index61
  omega
def a (v : Nat) := 105092663347+115964116992*v
def c (v : Nat) := 16625987755+18345885696*v
def d (v : Nat) := 3328952199+3673320192*v
theorem aX (v : Nat) : Path (X (a v)) 15 (21042265754+23219011584*v) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 315277990043 15 21042265754 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 315277990043+347892350976*v by unfold X a; omega]
  exact liftAffine (z:=10616832) book (by decide) (by decide) v
theorem cX (v : Nat) : Path (X (c v)) 6 (21042265754+23219011584*v) 3 47 "OOEEEO" := by
  have book : Path 49877963267 6 21042265754 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c v) = 49877963267+55037657088*v by unfold X c; omega]
  exact liftAffine (z:=859963392) book (by decide) (by decide) v
theorem cY (v : Nat) : Path (Y (c v)) 20 (8426410256+9298091736*v) 9 1696841 "OEEOOEOEEEOOEEEEOOEO" := by
  have book : Path 448901669405 20 8426410256 9 1696841 "OEEOOEOEEEOOEEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (c v) = 448901669405+495338913792*v by unfold Y c; omega]
  exact liftAffine (z:=472392) book (by decide) (by decide) v
theorem dX (v : Nat) : Path (X (d v)) 5 (8426410256+9298091736*v) 3 19 "OOOEE" := by
  have book : Path 9986856599 5 8426410256 3 19 "OOOEE" := by unfold Path; decide +kernel
  rw [show X (d v) = 9986856599+11019960576*v by unfold X d; omega]
  exact liftAffine (z:=344373768) book (by decide) (by decide) v
theorem dY (v : Nat) : Path (Y (d v)) 5 (25279230767+27894275208*v) 2 7 "OEOEE" := by
  have book : Path 89881709393 5 25279230767 2 7 "OEOEE" := by unfold Path; decide +kernel
  rw [show Y (d v) = 89881709393+99179645184*v by unfold Y d; omega]
  exact liftAffine (z:=3099363912) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 29 (8426410255+9298091736*v) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEE" := by
  have book : Path 2837501910389 29 8426410255 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (a v) = 2837501910389+3131031158784*v by unfold Y a; omega]
  exact liftAffine (z:=5832) book (by decide) (by decide) v

theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem kepta (v : Nat) : ¬R107Adaptive.Added135 (a v) := by
  intro h; have p := added135Phase h; unfold a at p; omega

theorem livec (v : Nat) : Live (c v) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptc (v : Nat) : ¬R107Adaptive.Added135 (c v) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem pricec (v : Nat) : NewDown (a v) (c v) :=
  AutoRank.sound weights522 ⟨105092663347,115964116992,16625987755,18345885696⟩ (by decide +kernel) v
theorem lived (v : Nat) : Live (d v) :=
  actual (Or.inr (Or.inr (by unfold d; omega)))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptd (v : Nat) : ¬R107Adaptive.Added135 (d v) := by
  intro h; have p := added135Phase h; unfold d at p; omega
theorem priced (v : Nat) : NewDown (a v) (d v) :=
  AutoRank.sound weights522 ⟨105092663347,115964116992,3328952199,3673320192⟩ (by decide +kernel) v

private theorem pathConv {x y k o b : Nat} {s : String} (p : Path x k y o b s) :
    Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem oddRun (h u : Nat) (hu : 0<u) :
    orbit (2^h*u-1) h = 3^h*u-1 := by
  induction h generalizing u with
  | zero => simp [orbit]
  | succ h ih =>
    have hp : 0 < 2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have e : shortcut (2^(h+1)*u-1)=2^h*(3*u)-1 := by
      rw [show 2^(h+1)*u = 2*(2^h*u) by rw [Nat.pow_succ]; ac_rfl]
      have hodd : (2*(2^h*u)-1)%2=1 := by omega
      have hh := shortcut_odd hodd
      rw [show 2^h*(3*u)=3*(2^h*u) by ac_rfl]
      omega
    calc
      orbit (2^(h+1)*u-1) (h+1) = orbit (2^(h+1)*u-1) (1+h) := by rw [Nat.add_comm h 1]
      _ = orbit (2^h*(3*u)-1) h := by rw [orbit_add]; change orbit (shortcut (2^(h+1)*u-1)) h = _; rw [e]
      _ = 3^(h+1)*u-1 := by rw [ih (3*u) (by omega), Nat.pow_succ]; congr 1; ac_rfl

theorem twoMeet (m : Nat) (hm : m%4=3) :
    orbit (m-1) 2 = orbit (3*m-1) 2 := by
  let x := (m-1)/2
  have hx : x%2=1 := by unfold x; omega
  have h1 : shortcut (m-1)=x := by unfold x shortcut; split <;> omega
  have h2 : shortcut (3*m-1)=3*x+1 := by unfold x shortcut; split <;> omega
  change shortcut (shortcut (m-1)) = shortcut (shortcut (3*m-1))
  rw [h1,h2]
  have e : (3*x+1)%2=0 := by omega
  have hl := shortcut_odd hx
  have hr := shortcut_even e
  omega

theorem pairMeet (h u : Nat) (hu : 0<u) (hm : (3^h*u)%4=3) :
    orbit (2^h*u-1) (h+2) = orbit (3*(2^h*u-1)+2) (h+2) := by
  have hp : 0 < 2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have e : 3*(2^h*u-1)+2=2^h*(3*u)-1 := by
    rw [show 2^h*(3*u)=3*(2^h*u) by ac_rfl]
    omega
  rw [e, orbit_add, orbit_add, oddRun h u hu, oddRun h (3*u) (by omega)]
  rw [show 3^h*(3*u)=3*(3^h*u) by ac_rfl]
  exact twoMeet _ hm

def Guard (v : Nat) : Prop :=
  ∃ h u : Nat, 0<u ∧ 8426410256+9298091736*v=2^h*u ∧ (3^h*u)%4=3

theorem pays (v : Nat) (hg : Guard v) (hc : Transfer (c v)) (hd : Transfer (d v)) : Transfer (a v) := by
  intro hx
  have cx := (P53Three.meeting (aX v) (cX v)).mp hx
  have dx := (P53Three.meeting (cY v) (dX v)).mp (hc cx)
  have dy := (pathConv (dY v)).mp (hd dx)
  apply (pathConv (aY v)).mpr
  obtain ⟨h,u,hu,hs,hm⟩ := hg
  have e : 8426410255+9298091736*v=2^h*u-1 := by omega
  have f : 25279230767+27894275208*v=3*(2^h*u-1)+2 := by omega
  apply (converges_shift _ (h+2)).mp
  rw [e, pairMeet h u hu hm, ← f]
  exact (converges_shift _ (h+2)).mpr dy

def AddedAdaptive (i : Nat) : Prop := ∃ v, Guard v ∧ i=a v
def Residual : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬AddedAdaptive i → Transfer i

private theorem phase {i : Nat} (h : AddedAdaptive i) : i%2048=51 := by
  obtain ⟨v,_,rfl⟩ := h
  unfold a
  omega

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases hn : AddedAdaptive i
    · obtain ⟨v,hg,rfl⟩ := hn
      exact pays v hg
        (h _ (livec v) (keptc v) (fun hc => by have hp := phase hc; unfold c at hp; omega))
        (h _ (lived v) (keptd v) (fun hd => by have hp := phase hd; unfold d at hp; omega))
    · exact h i hi h135 hn

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51R15Adaptive
