import J22HistoricalGuardExact
import J22EarlyOddSource
import CollatzResidualBase0Rank0P53No1001_149

namespace J22Rest28RankedCore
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
def leafCore (a d b s : Nat) : Bool :=
  decide (AffineFlex b s) &&
  masks.all (fun p => decide (b%Nat.gcd s p.1 ≠ p.2%Nat.gcd s p.1)) &&
  decide (b%Nat.gcd s R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd s R107Adaptive.row.d) &&
  decide (b%Nat.gcd s 2048 ≠ 73%Nat.gcd s 2048) &&
  Avoid85 b s &&
  decide (b%Nat.gcd s 49152 ≠ 1107%Nat.gcd s 49152) &&
  decide (b%Nat.gcd s 219122084616339456 ≠ 88448257512461395%Nat.gcd s 219122084616339456) &&
  decide (b%Nat.gcd s 2048 ≠ 1107%Nat.gcd s 2048) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,s⟩


def leafOK (a d b s : Nat) : Bool :=
  PortV7WideMainChecks.baseOK b s &&
  decide (b%Nat.gcd s 2048 ≠ 73%Nat.gcd s 2048) &&
  Avoid85 b s &&
  decide (b%Nat.gcd s 49152 ≠ 1107%Nat.gcd s 49152) &&
  decide (b%Nat.gcd s 219122084616339456 ≠ 88448257512461395%Nat.gcd s 219122084616339456) &&
  decide (b%Nat.gcd s 2048 ≠ 1107%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 186773283746309210112 ≠ 34323005035654769661%Nat.gcd s 186773283746309210112) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,s⟩

def checks (w : Nat) :=
  leafOK (a w) da (b w) db &&
  decide (JointGate92V7Last22Guard.AvoidGate (b w) db) &&
  decide (JointGate92V7Last22Guard.Avoid42 (b w) db) &&
  late.all (fun p => decide ((b w)%Nat.gcd db p.1 ≠ p.2%Nat.gcd db p.1))

def Guard (w : Nat) := checks (w%512)=true
def Proposed (i : Nat) := ∃ w, Guard w ∧ i=a w
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
abbrev LateOK (b d : Nat) : Prop := late.all (fun r => decide (b%Nat.gcd d r.1 ≠ r.2%Nat.gcd d r.1))=true
private theorem noLate (b d t m r v : Nat) (ok : LateOK b d)
    (mem : (m,r) ∈ late) (lt : r<m) (eq : b+d*t=r+m*v) : False := by
  apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp ok (m,r) mem))
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt

theorem pay (a da b d t : Nat) (rst : RankedUnion.Lower Joint1001.Candidate (a+da*t))
    (h : leafCore a da b d=true) (hist : ¬Blind2.Removed (b+d*t))
    (hFull : JointGate92V7Last22Guard.Avoid42 b d) (hLate : LateOK b d) :
    Transfer (b+d*t) := by
  simp only [leafCore,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, h73, h85, h56, hN, hp, hRank⟩ := h
  have outside : ¬ Joint1001.Candidate (b+d*t) := by
    intro active
    rcases active with active|hUV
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
  apply localPay b d t (fun live => rst _ live outside (AutoRank.sound P53Balance.weights522 ⟨a,da,b,d⟩ hRank t)) hf hm hr h73 h85 h56 hN
  intro hc
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ hc)



theorem payOriginal (a da b d t : Nat) (rst : RankedUnion.Lower Joint1001.Candidate (a+da*t))
    (h : leafOK a da b d=true) (hFull : JointGate92V7Last22Guard.Avoid42 b d) (hLate : LateOK b d) :
    Transfer (b+d*t) := by
  simp only [leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, _, hRank⟩ := h
  apply pay a da b d t rst _ (PortV7ExteriorGuard.notRemoved b d t hOut) hFull hLate
  simp only [leafCore,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  exact ⟨hf,hm,hr,h73,h85,h56,hN,hp,hRank⟩

theorem fromRest (w : Nat) (h : Guard w)
    (lower : RankedUnion.Lower Joint1001.Candidate (a w)) : Transfer (a w) := by
  let r := w%512
  let t := w/512
  have eq : w=r+512*t := by dsimp [r,t]; omega
  have hc := h
  change checks r=true at hc
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl, _⟩, hfull⟩, hlate⟩ := hc
  have hA : a w = a r+da*t := by rw [eq]; unfold a da; omega
  rw [hA] at lower
  have hb := payOriginal (a r) da (b r) db t lower hl hfull hlate
  have hB : b w = b r+db*t := by rw [eq]; unfold b db; omega
  rw [←hB] at hb
  exact J22EarlyOddSource.route w hb

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨w,hw,rfl⟩ _ _ lower
  exact fromRest w hw lower

end J22Rest28RankedCore
