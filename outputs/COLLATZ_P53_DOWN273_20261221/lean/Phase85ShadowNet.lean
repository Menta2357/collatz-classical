import Phase1107AdaptiveNet
import Phase85ShadowTwo
import P53FlexAffine
namespace Phase85ShadowNet
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live NewDown weights522)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def masks : List (Nat × Nat) := [(32,3),(256,199),(2048,7),(2048,13),(2048,21),(2048,25),(2048,1),(2048,27),(2048,31),(2048,33),(2048,37),(2048,39),(2048,677),(2048,29),(2048,217),(2048,1557),(2048,43),(2048,49),(2048,55),(2048,57),(2048,69),(2048,1137),(2048,51),(2048,1569),(2048,2041),(2048,555),(2048,1239),(2048,405),(2048,829),(2048,73),(2048,341),(2048,1075)]
def MaskOK (b s : Nat) : Bool :=
  masks.all (fun p => decide (b%Nat.gcd s p.1 ≠ p.2%Nat.gcd s p.1))
private theorem avoid {b s t m r : Nat} (ok : MaskOK b s = true)
    (mem : (m,r) ∈ masks) : (b+s*t)%m ≠ r := by
  have hh := List.all_eq_true.mp ok (m,r) mem
  exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)

def a (t : Nat) := 85+28311552*t
def b (t : Nat) := 88244361363541+118747255799808*t
def Cut (j : Nat) : Prop := ∃ t : Nat, j=b t
private theorem bPhase (t : Nat) : b t%2048=85 := by unfold b; omega
private theorem phase85 {j : Nat} (h : Joint73_1107_85.Cut85 j) : j%2048=85 := by
  obtain ⟨r, hr, t, rfl⟩ := h
  have checked : Joint73_1107_85.rows.all (fun r => decide (r.a%2048=85 ∧ r.d%2048=0))=true := by
    decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp checked r hr) :
    r.a%2048=85 ∧ r.d%2048=0)
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
private theorem phase1107 {j : Nat} (h : Phase1107AdaptiveNet.Cut j) : j%2048=1107 := by
  obtain ⟨r, hr, t, rfl, _⟩ := h
  have checked : Phase1107AdaptiveDirect.rows.all (fun r => decide (r.a%2048=1107 ∧ r.d%2048=0))=true := by
    decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp checked r hr) :
    r.a%2048=1107 ∧ r.d%2048=0)
  unfold Phase1107AdaptiveNet.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Cut j → Transfer j

private theorem give {origin : Nat} (ih : Exterior) {j : Nat} (hp : j%2048=1013 ∨ j%2048=2003) (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (_price : NewDown origin j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih j live (fun h => n 2048 1137 (by decide) (Dual51.addedPhase h))
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_ (by omega)
    (fun hc => by have h := Phase1107GuardedCandidate.cut_phase j hc; omega)
    (fun hc => by have h := phase85 hc; omega)
    (fun hc => by have h := phase1107 hc; omega)
    (fun ⟨t, h⟩ => by rw [h] at hp; have hh := bPhase t; omega)
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h


private theorem p0 (t : Nat) : Path (X (88244361363541+118747255799808*t)) 35 (8954930313593+12050326889856*t) 19 123500589349 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOO" := by
  have book : Path 264733084090625 35 8954930313593 19 123500589349 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (88244361363541+118747255799808*t)=264733084090625+356241767399424*t by unfold X; omega]
  exact liftAffine (z:=10368) book (by decide) (by decide) t

private theorem p1 (t : Nat) : Path (X (2208600062965+2972033482752*t)) 17 (8954930313593+12050326889856*t) 11 724837 "OEOEOOOOEOEOEOEOO" := by
  have book : Path 6625800188897 17 8954930313593 11 724837 "OEOEOOOOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2208600062965+2972033482752*t)=6625800188897+8916100448256*t by unfold X; omega]
  exact liftAffine (z:=68024448) book (by decide) (by decide) t

private theorem p2 (t : Nat) : Path (Y (2208600062965+2972033482752*t)) 24 (5666791839068+7625597484987*t) 13 12400463 "OOEOEOOOEEOEOOEOEOEEOOEE" := by
  have book : Path 59632201700075 24 5666791839068 13 12400463 "OOEOEOOOEEOEOOEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (2208600062965+2972033482752*t)=59632201700075+80244904034304*t by unfold Y; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) t

private theorem p3 (t : Nat) : Path (X (8834400251859+11888133931008*t)) 26 (5666791839068+7625597484987*t) 15 191496599 "OOEOOEOEOOEEOEOOEOEEOEOOEO" := by
  have book : Path 26503200755579 26 5666791839068 15 191496599 "OOEOOEOEOOEEOEOOEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (8834400251859+11888133931008*t)=26503200755579+35664401793024*t by unfold X; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) t

private theorem p4 (t : Nat) : Path (Y (8834400251859+11888133931008*t)) 19 (36851565077+49589822592*t) 4 272923 "OEEEEEEEEOEOEEEEEEO" := by
  have book : Path 238528806800213 19 36851565077 4 272923 "OEEEEEEEEOEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (8834400251859+11888133931008*t)=238528806800213+320979616137216*t by unfold Y; omega]
  exact liftAffine (z:=612220032) book (by decide) (by decide) t

private theorem p5 (t : Nat) : Path (Y (88244361363541+118747255799808*t)) 35 (36851565077+49589822592*t) 12 17192145829 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEO" := by
  have book : Path 2382597756815627 35 36851565077 12 17192145829 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (88244361363541+118747255799808*t)=2382597756815627+3206175906594816*t by unfold Y; omega]
  exact liftAffine (z:=93312) book (by decide) (by decide) t

theorem transfer (t : Nat) (ih : Exterior) : Transfer (88244361363541+118747255799808*t) := by
  have price0 : NewDown (88244361363541+118747255799808*t) (2208600062965+2972033482752*t) :=
    AutoRank.sound weights522 (⟨88244361363541,118747255799808,2208600062965,2972033482752⟩ : Four.Row) (by decide +kernel) t
  have leaf0 : Transfer (2208600062965+2972033482752*t) := give ih (origin:=88244361363541+118747255799808*t) (Or.inl (by omega))
    (P53Flex.affineFlex 2208600062965 2972033482752 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 2208600062965 2972033482752 = true) mem) price0
  have price1 : NewDown (88244361363541+118747255799808*t) (8834400251859+11888133931008*t) :=
    AutoRank.sound weights522 (⟨88244361363541,118747255799808,8834400251859,11888133931008⟩ : Four.Row) (by decide +kernel) t
  have leaf1 : Transfer (8834400251859+11888133931008*t) := give ih (origin:=88244361363541+118747255799808*t) (Or.inr (by omega))
    (P53Flex.affineFlex 8834400251859 11888133931008 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 8834400251859 11888133931008 = true) mem) price1
  intro hx
  have t0 := (P53Three.meeting (p0 t) (p1 t)).mp hx
  have t1 := (P53Three.meeting (p2 t) (p3 t)).mp (leaf0 t0)
  exact (P53Three.meeting (p4 t) (p5 t)).mp (leaf1 t1)
private theorem nodirect (t : Nat) : ¬ Base0Direct27.Direct (a t) := by
  rintro ⟨s,rev,h,c,p,_,_,_⟩
  have pm : (a t)%1024=85 := by unfold a; omega
  have bad : ∀ {i s rev}, Base0Direct27.Prefix i s rev → i%1024 ≠ 85 := by
    intro i s rev p
    cases p <;> omega
  exact bad p pm

private theorem nofav (t : Nat) : ¬ CollatzResidualBase0Rank0A11Favorable.Removed (a t) := by
  rintro ⟨_,_,s,h,u,bank,_,_,_⟩
  have phase : a t % 2048 = 85 := by unfold a; omega
  have bad : ∀ {i s}, A11Favorable.Bank i s → i%2048 ≠ 85 := by
    intro i s p
    cases p <;> unfold A11Favorable.a <;> omega
  exact bad bank phase

private theorem noneighbor (t : Nat) : ¬ Fusion701Pruned.NeighborGuard (a t) := by
  have p : a t%128=85 := by unfold a; omega
  rintro (⟨j,k,c,eq,_,_⟩ | ⟨j,k,c,eq,h,_⟩)
  · omega
  · rw [Nat.mul_assoc] at h
    omega

private theorem originLive (t : Nat) : Live (a t) := by
  have flex : P53Flex.FlexSafe (a t) :=
    P53Flex.affineFlex 85 28311552 t (by unfold P53Flex.AffineFlex; decide +kernel)
  have hu := P53Flex.uOfFlex flex (noneighbor t) (nodirect t) (nofav t)
  have n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → (a t)%m≠r := by
    intro m r mem
    have hh := List.all_eq_true.mp (show Phase1107DoubleWide.MaskOK 85 28311552 = true by decide +kernel) (m,r) mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
  refine ⟨(P53Local521.liveSpec (a t)).mpr ⟨hu.1,?_⟩,?_⟩
  · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
    · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
    · exact n 2048 7 (by decide) seven
    · exact n 256 199 (by decide) e199
    · exact n 2048 13 (by decide) h13
    · exact n 2048 21 (by decide) h21
    · exact n 2048 25 (by decide) h25
    · rcases prev with h|h|h
      · exact n 2048 1 (by decide) h
      · exact n 2048 27 (by decide) h
      · exact n 2048 31 (by decide) h
    · rcases mid with h|h
      · exact n 2048 33 (by decide) h
      · exact n 2048 37 (by decide) h
    · rcases last with h|h
      · exact n 2048 39 (by decide) h
      · exact n 2048 677 (by decide) h
    · exact n 2048 29 (by decide) ph29
    · rcases both with h|h
      · exact n 2048 217 (by decide) h
      · exact n 2048 1557 (by decide) h
    · exact n 2048 43 (by decide) ph43
    · exact n 2048 49 (by decide) ph49
  · rintro (h|h|h)
    · exact n 2048 55 (by decide) h
    · exact n 2048 57 (by decide) h
    · exact n 2048 69 (by decide) h


theorem active (t : Nat) : Phase1107GuardedCandidate.Active (b t) := by
  have eq : b t=a (3116903+4194304*t) := by unfold a b; omega
  rw [eq]
  refine ⟨originLive _,?_,?_,?_,?_⟩
  · intro hx
    have p := Dual51.addedPhase hx
    unfold a at p
    omega
  · unfold a; omega
  · unfold a; omega
  · unfold Phase829.Removed MultiPhase523.Block a
    omega

theorem disjoint {j : Nat} (h : Cut j) : ¬Joint73_1107_85.Cut85 j := by
  obtain ⟨t,rfl⟩ := h
  rintro ⟨r,hr,v,h⟩
  have all : Joint73_1107_85.rows.all (fun r =>
    decide (r.a%Nat.gcd r.d 118747255799808 ≠ 88244361363541%Nat.gcd r.d 118747255799808)) = true := by
    decide +kernel
  have ne := of_decide_eq_true (List.all_eq_true.mp all r hr)
  have h1 := Nat.mod_add_div r.a (Nat.gcd r.d 118747255799808)
  have e1 : 0 < Nat.gcd r.d 118747255799808 :=
    Nat.gcd_pos_of_pos_right _ (by decide)
  have e2 : Nat.gcd r.d 118747255799808 ∣ r.d := Nat.gcd_dvd_left _ _
  have e3 : Nat.gcd r.d 118747255799808 ∣ (118747255799808 : Nat) := Nat.gcd_dvd_right _ _
  have hm := congrArg (fun x : Nat => x % Nat.gcd r.d 118747255799808) h
  change (88244361363541+118747255799808*t)%Nat.gcd r.d 118747255799808 =
    (r.a+r.d*v)%Nat.gcd r.d 118747255799808 at hm
  rw [Nat.add_mod 88244361363541 (118747255799808*t), Nat.add_mod r.a (r.d*v),
    Nat.mul_mod 118747255799808 t, Nat.mul_mod r.d v, Nat.mod_eq_zero_of_dvd e2,
    Nat.mod_eq_zero_of_dvd e3] at hm
  simp only [Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at hm
  exact ne hm.symm

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Phase1107AdaptiveNet.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107 h85 hnew
    by_cases c : Cut j
    · obtain ⟨t, rfl⟩ := c
      exact transfer t h
    · exact h j hj ha h51 h1569 hr h73 h1107 h85 hnew c

theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
#print axioms active
#print axioms disjoint
#print axioms remaining_iff
end Phase85ShadowNet
