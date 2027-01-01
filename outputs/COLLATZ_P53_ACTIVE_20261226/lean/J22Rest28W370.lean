import J22HistoricalGuardExact
import J22EarlyOddSource
import CollatzResidualBase0Rank0P53No1001_149

namespace J22Rest28W370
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
  PortV7WideMainChecks.baseOK b s &&
  decide (b%Nat.gcd s 2048 ≠ 73%Nat.gcd s 2048) &&
  Avoid85 b s &&
  decide (b%Nat.gcd s 49152 ≠ 1107%Nat.gcd s 49152) &&
  decide (b%Nat.gcd s 219122084616339456 ≠ 88448257512461395%Nat.gcd s 219122084616339456) &&
  decide (b%Nat.gcd s 2048 ≠ 1107%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 186773283746309210112 ≠ 34323005035654769661%Nat.gcd s 186773283746309210112) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,s⟩


def w (z : Nat) := 370+512*z
def Proposed (i : Nat) := ∃ z, i=a (w z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

def originStep : Nat := 3060093480899530098475008
def sourceStep (r : Nat) : Nat :=
  if r=10 ∨ r=26 then 3794985346768570368 else 40479843698864750592
def sourceBase (r : Nat) : Nat :=
  if r=10 then 1271677670391104935 else
  if r=26 then 3169170343775390119 else b (w r)

def rowCheck (r : Nat) : Bool :=
  leafOK (a (w r)) originStep (sourceBase r) (sourceStep r) &&
  decide (JointGate92V7Last22Guard.Avoid42 (sourceBase r) (sourceStep r)) &&
  late.all (fun p => decide ((sourceBase r)%Nat.gcd (sourceStep r) p.1 ≠ p.2%Nat.gcd (sourceStep r) p.1))

theorem rowsPass : (List.range 32).all rowCheck = true := by decide +kernel

abbrev LateOK (b d : Nat) : Prop := late.all (fun r => decide (b%Nat.gcd d r.1 ≠ r.2%Nat.gcd d r.1))=true
private theorem noLate (b d t m r v : Nat) (ok : LateOK b d)
    (mem : (m,r) ∈ late) (lt : r<m) (eq : b+d*t=r+m*v) : False := by
  apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp ok (m,r) mem))
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt

private theorem pay (a da b d t : Nat) (rst : Rest Cut)
    (h : leafOK a da b d=true)
    (hFull : JointGate92V7Last22Guard.Avoid42 b d) (hLate : LateOK b d) :
    Transfer (b+d*t) := by
  simp only [leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, _⟩ := h
  have hist := PortV7ExteriorGuard.notRemoved b d t hOut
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
    · obtain ⟨v,e⟩ := recent
      apply ph
      rw [e]
      unfold J22EarlyOddSource.a w
      omega
  apply localPay b d t (fun live => rst _ live outside) hf hm hr h73 h85 h56 hN
  intro hc
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ hc)


open Phase85Unweighted

private theorem join10 (t : Nat)
    (ht : Transfer (1271677670391104935+3794985346768570368*t)) :
    Transfer (b (w (10+32*t))) := by
  have H := shift_meet (xp ⟨13564561817505119317,40479843698864750592⟩) 13
    (xp ⟨1271677670391104935,3794985346768570368⟩) 8 (by decide +kernel) t
  have G := shift_meet (yp ⟨1271677670391104935,3794985346768570368⟩) 10
    (yp ⟨13564561817505119317,40479843698864750592⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  rw [show b (w (10+32*t)) = 13564561817505119317+40479843698864750592*t by unfold b w; omega]
  exact fun hx => G (ht (H hx))

private theorem join26 (t : Nat)
    (ht : Transfer (3169170343775390119+3794985346768570368*t)) :
    Transfer (b (w (26+32*t))) := by
  have H := shift_meet (xp ⟨33804483666937494613,40479843698864750592⟩) 13
    (xp ⟨3169170343775390119,3794985346768570368⟩) 8 (by decide +kernel) t
  have G := shift_meet (yp ⟨3169170343775390119,3794985346768570368⟩) 10
    (yp ⟨33804483666937494613,40479843698864750592⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  rw [show b (w (26+32*t)) = 33804483666937494613+40479843698864750592*t by unfold b w; omega]
  exact fun hx => G (ht (H hx))

theorem fromRest (z : Nat) (rst : Rest Cut) : Transfer (a (w z)) := by
  let r := z%32
  let t := z/32
  have eq : z=r+32*t := by dsimp [r,t]; omega
  have mem : r∈List.range 32 := List.mem_range.mpr (by dsimp [r]; omega)
  have hc := List.all_eq_true.mp rowsPass _ mem
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hl, hfull⟩, hlate⟩ := hc
  have hb := pay (a (w r)) originStep (sourceBase r) (sourceStep r) t rst hl hfull hlate
  apply J22EarlyOddSource.route
  rw [eq]
  by_cases h10 : r=10
  · rw [h10]
    exact join10 t (by simpa only [h10, sourceBase, sourceStep, if_true, true_or] using hb)
  by_cases h26 : r=26
  · rw [h26]
    exact join26 t (by simpa only [h26, sourceBase, sourceStep, show (26:Nat)≠10 by decide, if_false, if_true, false_or] using hb)
  have he : b (w (r+32*t))=b (w r)+40479843698864750592*t := by unfold b w; omega
  rw [he]
  simpa only [sourceBase, sourceStep, h10,h26, if_false,or_self] using hb

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := by
  constructor
  · intro rst i hl ho
    exact rst i hl (fun z => ho (.inl z))
  · intro rst i hl ho
    by_cases h : Proposed i
    · obtain ⟨w, rfl⟩ := h
      exact fromRest w rst
    · exact rst i hl (fun z => z.elim ho h)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨z,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*w z) = a (w z) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*w z)
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨z,rfl⟩⟩

end J22Rest28W370
