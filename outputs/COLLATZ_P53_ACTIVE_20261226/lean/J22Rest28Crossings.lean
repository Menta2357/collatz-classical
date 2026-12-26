import J22ExteriorCRT125363
import J22HistoricalGuardExact
import J22EarlyOddSource
import CollatzResidualBase0Rank0P53No1001_149

namespace J22Rest28Crossings
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock GapSkewFast103
open P53Balance (Live)
open GapSeven205Compose (masks)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (NewlyRemoved)
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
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
  refine ih live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

def Avoid85 (b d : Nat) : Bool :=
  Joint73_1107_85.rows.all (fun r => decide (b % Nat.gcd d r.d ≠ r.a % Nat.gcd d r.d))

private theorem not85 (b d t : Nat) (h : Avoid85 b d = true) :
    ¬Joint73_1107_85.Cut85 (b+d*t) := by
  rintro ⟨r, hr, u, eq⟩
  have sep := of_decide_eq_true (List.all_eq_true.mp h r hr)
  let g := Nat.gcd d r.d
  have hd : g ∣ d*t := Nat.dvd_trans (Nat.gcd_dvd_left d r.d) (Nat.dvd_mul_right d t)
  have hr' : g ∣ r.d*u := Nat.dvd_trans (Nat.gcd_dvd_right d r.d) (Nat.dvd_mul_right r.d u)
  apply sep
  change b%g = r.a%g
  calc
    b%g = (b+d*t)%g := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    _ = (r.a+r.d*u)%g := by rw [eq]
    _ = r.a%g := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hr', Nat.add_zero, Nat.mod_mod]


private theorem not56 (b d t : Nat)
    (h : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152) :
    ¬ Phase1107AdaptiveNet.Cut (b+d*t) := by
  rintro ⟨r, hr, u, eq, _⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%49152=1107 ∧ r.d%49152=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply P53Three.affineAvoid (t:=t) h
  change b+d*t=r.a+r.d*u at eq
  have he : (r.a+r.d*u)%49152=1107 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hd]
    simp
  rw [eq]
  exact he

private theorem notNine (b d t : Nat)
    (h : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456) :
    ¬ NineCRT.Cut (b+d*t) := by
  rintro ⟨v,_,_,eq⟩
  have eq' : b+d*t=88448257512461395+219122084616339456*v := by
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  apply P53Three.affineAvoid (t:=t) h
  omega

private theorem localPay (b d t : Nat) (ext : LiveNow (b+d*t) → Transfer (b+d*t))
    (hf : AffineFlex b d)
    (hm : masks.all (fun p => decide (b%Nat.gcd d p.1 ≠ p.2%Nat.gcd d p.1))=true)
    (hr : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d)
    (h73 : b%Nat.gcd d 2048 ≠ 73%Nat.gcd d 2048)
    (h85 : Avoid85 b d = true)
    (h56 : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152)
    (hN : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456)
    (h17 : ¬Phase1107GuardedCandidate.Cut (b+d*t)) : Transfer (b+d*t) := by
  apply give
  · intro l a p q c
    apply ext
    refine ⟨⟨⟨l,a,p,q,c⟩,?_,not56 b d t h56⟩, notNine b d t hN⟩
    rintro (e|e|e)
    · exact P53Three.affineAvoid (t:=t) h73 e
    · exact h17 e
    · exact not85 b d t h85 e
  · exact affineFlex b d t hf
  · intro m r mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  · exact retain t hr






open J22EarlyOddSource (a b da db)
def late : List (Nat×Nat) := [(880602513408,3921),(60183678025728,268033),(4760622968832,21201),(5015306502144,22335),(5283615080448,23529),(39582418599936,176277)]
def leafOK (a d b s : Nat) : Bool :=
  decide (AffineFlex b s) &&
  masks.all (fun p => decide (b%Nat.gcd s p.1 ≠ p.2%Nat.gcd s p.1)) &&
  decide (b%Nat.gcd s R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd s R107Adaptive.row.d) &&
  decide (b%Nat.gcd s 2048 ≠ 73%Nat.gcd s 2048) &&
  Avoid85 b s &&
  decide (b%Nat.gcd s 49152 ≠ 1107%Nat.gcd s 49152) &&
  decide (b%Nat.gcd s 219122084616339456 ≠ 88448257512461395%Nat.gcd s 219122084616339456) &&
  decide (b%Nat.gcd s 2048 ≠ 1107%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 186773283746309210112 ≠ 34323005035654769661%Nat.gcd s 186773283746309210112) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,s⟩


def Proposed (i : Nat) := ∃ w z, (w=125 ∨ w=363) ∧ i=a (w+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

abbrev LateOK (b d : Nat) : Prop := late.all (fun r => decide (b%Nat.gcd d r.1 ≠ r.2%Nat.gcd d r.1))=true
private theorem noLate (b d t m r v : Nat) (ok : LateOK b d)
    (mem : (m,r) ∈ late) (lt : r<m) (eq : b+d*t=r+m*v) : False := by
  apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp ok (m,r) mem))
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt

private theorem pay (a da b d t : Nat) (rst : Rest Cut)
    (h : leafOK a da b d=true) (hist : ¬Blind2.Removed (b+d*t))
    (hFull : JointGate92V7Last22Guard.Avoid42 b d) (hLate : LateOK b d) :
    Transfer (b+d*t) := by
  simp only [leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, h73, h85, h56, hN, hp, hPhase, _⟩ := h
  have ph := P53Three.affineAvoid (t:=t) hPhase
  have outside : ¬ Cut (b+d*t) := by
    rintro (active | recent)
    · rcases active with active|hUV
      · rcases active with active|⟨v,e⟩
        · rcases active with active|⟨v,e⟩
          · rcases active with active|⟨v,e⟩
            · rcases active with active|⟨v,e⟩
              · rcases active with level|new
                · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp level with historical|⟨k,eq⟩
                  · exact hist historical
                  · exact JointGate92V7Last22Guard.avoid42 b d t hFull ⟨2^41*k, by unfold Full2065.a; omega⟩
                · exact JointGate92V7Last22Guard.avoid42 b d t hFull new
              · exact noLate b d t 880602513408 3921 v hLate (by decide) (by decide) e
            · exact noLate b d t 60183678025728 268033 v hLate (by decide) (by decide) e
          · exact noLate b d t 4760622968832 21201 v hLate (by decide) (by decide) e
        · exact noLate b d t 5015306502144 22335 v hLate (by decide) (by decide) e
      · rcases hUV with ⟨v,e⟩|⟨v,e⟩
        · exact noLate b d t 5283615080448 23529 v hLate (by decide) (by decide) e
        · exact noLate b d t 39582418599936 176277 v hLate (by decide) (by decide) e
    · obtain ⟨w,v,_,e⟩ := recent
      apply ph
      rw [e]
      unfold J22EarlyOddSource.a
      omega
  apply localPay b d t (fun live => rst _ live outside) hf hm hr h73 h85 h56 hN
  intro hc
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ hc)


open Phase85Unweighted


private theorem patch125 (t : Nat)
    (ht : Transfer (1865338710989796154088138919+2447661353548047009491976192*t)) : Transfer (264993399273801282605175275449+347719209667631552239673278464*t) := by
  have H := shift_meet (xp ⟨264993399273801282605175275449,347719209667631552239673278464⟩) 28 (xp ⟨1865338710989796154088138919,2447661353548047009491976192⟩) 5 (by decide +kernel) t
  have G := shift_meet (yp ⟨1865338710989796154088138919,2447661353548047009491976192⟩) 13 (yp ⟨264993399273801282605175275449,347719209667631552239673278464⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (ht (H hx))

theorem from125 (z : Nat) (rst : Rest Cut) : Transfer (a (125+512*z)) := by
  apply J22EarlyOddSource.route
  by_cases hit : z%274877906944=209481756892
  · have eq : z=209481756892+274877906944*(z/274877906944) := by omega
    rw [eq]
    rw [show b (125+512*(209481756892+274877906944*(z/274877906944)))=264993399273801282605175275449+347719209667631552239673278464*(z/274877906944) by unfold b; omega]
    apply patch125
    exact pay 20032304957291800032403900737088509 26286002846332564869435637666676736 1865338710989796154088138919 2447661353548047009491976192 (z/274877906944) rst
      (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel)) (by decide +kernel) (by decide +kernel)
  · rw [show b (125+512*z)=309290733251616697+1264995115589523456*z by unfold b; omega]
    exact pay 23380983473324306033661 95627921278110315577344 309290733251616697 1264995115589523456 z rst
      (by decide +kernel) (J22ExteriorCRT125363.outside125 z hit) (by decide +kernel) (by decide +kernel)

private theorem patch363 (t : Nat)
    (ht : Transfer (143816409426250036252027047+2447661353548047009491976192*t)) : Transfer (20430819872382537623059562401+347719209667631552239673278464*t) := by
  have H := shift_meet (xp ⟨20430819872382537623059562401,347719209667631552239673278464⟩) 28 (xp ⟨143816409426250036252027047,2447661353548047009491976192⟩) 5 (by decide +kernel) t
  have G := shift_meet (yp ⟨143816409426250036252027047,2447661353548047009491976192⟩) 13 (yp ⟨20430819872382537623059562401,347719209667631552239673278464⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (ht (H hx))

theorem from363 (z : Nat) (rst : Rest Cut) : Transfer (a (363+512*z)) := by
  apply J22EarlyOddSource.route
  by_cases hit : z%274877906944=16150908110
  · have eq : z=16150908110+274877906944*(z/274877906944) := by omega
    rw [eq]
    rw [show b (363+512*(16150908110+274877906944*(z/274877906944)))=20430819872382537623059562401+347719209667631552239673278464*(z/274877906944) by unfold b; omega]
    apply patch363
    exact pay 1544477769380906486337730439900157 26286002846332564869435637666676736 143816409426250036252027047 2447661353548047009491976192 (z/274877906944) rst
      (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel)) (by decide +kernel) (by decide +kernel)
  · rw [show b (363+512*z)=897315806513934241+1264995115589523456*z by unfold b; omega]
    exact pay 67833025004945898040317 95627921278110315577344 897315806513934241 1264995115589523456 z rst
      (by decide +kernel) (J22ExteriorCRT125363.outside363 z hit) (by decide +kernel) (by decide +kernel)

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := by
  constructor
  · intro rst i hl ho
    exact rst i hl (fun z => ho (.inl z))
  · intro rst i hl ho
    by_cases h : Proposed i
    · obtain ⟨w,z,hw,rfl⟩ := h
      rcases hw with rfl|rfl
      · exact from125 z rst
      · exact from363 z rst
    · exact rst i hl (fun z => z.elim ho h)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨w,z,h,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(w+512*z)) = a (w+512*z) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(w+512*z))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨w,z,h,rfl⟩⟩

end J22Rest28Crossings
