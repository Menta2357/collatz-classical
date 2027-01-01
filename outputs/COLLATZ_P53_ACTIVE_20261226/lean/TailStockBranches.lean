import TailNeedScope
namespace Tail1365Outer
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem disjoint (p : Prog) (b d t u : Nat)
    (h : p.a%Nat.gcd p.d d ≠ b%Nat.gcd p.d d) : p.at t ≠ b+d*u := by
  intro eq
  apply h
  have g := congrArg (fun x : Nat => x % Nat.gcd p.d d) eq
  change (p.a+p.d*t)%Nat.gcd p.d d = (b+d*u)%Nat.gcd p.d d at g
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left p.d d) (Nat.dvd_mul_right p.d t)),
      Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right p.d d) (Nat.dvd_mul_right d u)),
      Nat.add_zero, Nat.mod_mod] at g
  exact g

private theorem paid (B : Nat) (p root : Prog) (t outer : Nat)
    (ok : TailExactPoint.checkLeaf p) (sep : Q19Exact.separate p) (point : TailExactPoint.PointFresh (p.at t))
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (pos : 1≤B) (ba : p.a≤B*root.a) (bd : p.d≤B*root.d)
    (slack : Slack B outer (root.at t)) (get : Get outer) : Transfer (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤B*root.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*root.at t+1)
    (show 1 ≤ AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [wt] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have small : 2*p.at t+1≤B*(2*root.at t+1) := by
    calc
      2*p.at t+1 ≤ 2*(B*root.at t)+1 := by omega
      _ = B*(2*root.at t)+1 := by ac_rfl
      _ ≤ B*(2*root.at t)+B := by omega
      _ = B*(2*root.at t+1) := by rw [Nat.mul_add,Nat.mul_one]
  have price : newRank (p.at t)≤B*newRank (root.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans small (Nat.mul_le_mul_left B lo))
  exact TailExactPoint.payExact (p:=p) (w:=t) ok sep point
    (TailBudget.payDetour B outer (root.at t) (p.at t) slack price)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get




private theorem visitFresh (p : Prog) (t : Nat)
    (old : (PortNightSeparation.oldRows.all fun z => decide
      (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2 ∨ z=(153729566244793,1688849860263936)))=true)
    (notPort : ¬∃ v, p.at t=153729566244793+1688849860263936*v)
    (guard : p.a%Nat.gcd p.d 17179869184 ≠ 11239179347%Nat.gcd p.d 17179869184)
    (adaptive : Phase1107AdaptiveDirect.rows.all (fun r => decide
      (p.a%Nat.gcd p.d r.d ≠ r.a%Nat.gcd p.d r.d))=true)
    (nine : p.a%Nat.gcd p.d 219122084616339456 ≠ 88448257512461395%Nat.gcd p.d 219122084616339456) :
    TailExactPoint.PointFresh (p.at t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hn
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ hn
    rcases of_decide_eq_true (List.all_eq_true.mp old z hz) with dis|e
    · exact disjoint p z.1 z.2 t u dis eq
    · apply notPort
      refine ⟨u,?_⟩
      rw [e] at eq
      exact eq
  · rintro ⟨u,eq,_⟩
    exact disjoint p 11239179347 17179869184 t u guard eq
  · rintro ⟨r,hr,u,eq,_⟩
    exact disjoint p r.a r.d t u (of_decide_eq_true (List.all_eq_true.mp adaptive r hr)) eq
  · rintro ⟨u,_,_,eq⟩
    apply disjoint p 88448257512461395 219122084616339456 t u nine
    unfold NineCRT.origin NineCRT.idx at eq
    omega

theorem restoreC (B t outer : Nat) (hb : 16≤B)
    (slack : Slack B outer (P53Block1365.c t)) (get : Get outer) :
    Transfer (P53Block1365.c t) := by
  let root : Prog := ⟨1365,2097152⟩
  have hs : Slack B outer (root.at t) := slack
  apply (P53Block1365.sourceEquiv t).mpr
  rw [show P53Block1365.d t=3+192*(4+6144*t) by unfold P53Block1365.d; omega]
  intro hx
  have p1 : Transfer (1543+2359296*t) :=
    paid B ⟨1543,2359296⟩ root t outer (by decide +kernel) (by decide +kernel)
      (visitFresh ⟨1543,2359296⟩ t (by decide +kernel) (by intro h; obtain ⟨v,e⟩ := h; change 1543+2359296*t=153729566244793+1688849860263936*v at e; omega) (by decide) (by decide +kernel) (by decide)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide : 1543≤16*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide : 2359296≤16*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have p2 : Transfer (12349+18874368*t) :=
    paid B ⟨12349,18874368⟩ root t outer (by decide +kernel) (by decide +kernel)
      (visitFresh ⟨12349,18874368⟩ t (by decide +kernel) (by intro h; obtain ⟨v,e⟩ := h; change 12349+18874368*t=153729566244793+1688849860263936*v at e; omega) (by decide) (by decide +kernel) (by decide)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide : 12349≤16*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide : 18874368≤16*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have x0 := (P53Three.meeting (P53M32.row3P00 (4+6144*t)) (P53M32.row3P01 (4+6144*t))).mp hx
  have y0 := p1 (by simpa only [show 7+384*(4+6144*t)=1543+2359296*t by omega] using x0)
  have x1 := (P53Three.meeting (P53M32.row3P02 (4+6144*t)) (P53M32.row3P03 (4+6144*t))).mp
    (by simpa only [show 7+384*(4+6144*t)=1543+2359296*t by omega] using y0)
  have y1 := p2 (by simpa only [show 61+3072*(4+6144*t)=12349+18874368*t by omega] using x1)
  exact (P53Three.meeting (P53M32.row3P04 (4+6144*t)) (P53M32.row3P05 (4+6144*t))).mp
    (by simpa only [show 61+3072*(4+6144*t)=12349+18874368*t by omega] using y1)

theorem restoreSibling (B t outer : Nat) (hb : 16≤B)
    (slack : Slack B outer (P53Block1365.sibling t)) (get : Get outer)
    (lower : ∀ j, NewDown (P53Block1365.sibling t) j → Transfer j) :
    Transfer (P53Block1365.sibling t) := by
  let root : Prog := ⟨3147093,4194304⟩
  have hs : Slack B outer (root.at t) := slack
  have pu : Transfer (210043+279936*t) :=
    paid B ⟨210043,279936⟩ root t outer (by decide +kernel) (by decide +kernel)
      (visitFresh ⟨210043,279936⟩ t (by decide +kernel) (by intro h; obtain ⟨v,e⟩ := h; change 210043+279936*t=153729566244793+1688849860263936*v at e; omega) (by decide) (by decide +kernel) (by decide)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide : 210043≤16*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide : 279936≤16*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have pw : Transfer (18882571+25165824*t) :=
    paid B ⟨18882571,25165824⟩ root t outer (by decide +kernel) (by decide +kernel)
      (visitFresh ⟨18882571,25165824⟩ t (by decide +kernel) (by intro h; obtain ⟨v,e⟩ := h; change 18882571+25165824*t=153729566244793+1688849860263936*v at e; omega) (by decide) (by decide +kernel) (by decide)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide : 18882571≤16*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide : 25165824≤16*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have pv : Transfer (3360697+4478976*t) := by
    by_cases hit : ∃ v, 3360697+4478976*t=153729566244793+1688849860263936*v
    · obtain ⟨v,eq⟩ := hit
      let k := v/729
      have tv : t=220992420517+274877906944*k ∧ v=586+729*k := by dsimp [k]; omega
      rw [eq]
      have h := Ports45.bridge (Ports45.Port.p33,v)
      change Transfer (1082131523751+11888133931008*v) → Transfer (153729566244793+1688849860263936*v) at h
      apply h
      apply lower
      obtain ⟨ht,hv⟩ := tv
      rw [ht,hv]
      have down := AutoRank.sound weights522 ⟨926909393347282261,1152921504606846976,6967528615094439,8666449635704832⟩ (by decide +kernel) k
      change NewDown (926909393347282261+1152921504606846976*k) (6967528615094439+8666449635704832*k) at down
      rw [show P53Block1365.sibling (220992420517+274877906944*k)=926909393347282261+1152921504606846976*k by unfold P53Block1365.sibling; omega,
          show 1082131523751+11888133931008*(586+729*k)=6967528615094439+8666449635704832*k by omega]
      exact down
    · exact paid B ⟨3360697,4478976⟩ root t outer (by decide +kernel) (by decide +kernel)
          (visitFresh ⟨3360697,4478976⟩ t (by decide +kernel) hit (by decide) (by decide +kernel) (by decide)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          (by omega) (Nat.le_trans (by decide : 3360697≤16*root.a) (Nat.mul_le_mul_right root.a hb))
          (Nat.le_trans (by decide : 4478976≤16*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  exact P53Block1365.threeSources t pu pv pw

theorem solve (B i outer : Nat) (hb : 16≤B) (block : P53Block1365.Block i)
    (slack : Slack B outer i) (get : Get outer)
    (lower : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have eq : i = P53Block1365.base (i/1048576) := by unfold P53Block1365.Block at block; unfold P53Block1365.base; omega
  rcases P53Block1365.coverage (i/1048576) with hc|hg|hs
  · rw [eq.trans hc] at slack ⊢
    exact restoreC B _ outer hb slack get
  · rw [eq.trans hg]
    exact P53Block1365.direct22 _
  · rw [eq.trans hs] at slack lower ⊢
    exact restoreSibling B _ outer hb slack get lower

#print axioms solve
end Tail1365Outer
namespace TailP28High
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A1563P28Chain119 (a c B history)
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

/-- Smaller failed-transfer argument bypasses the exponentially priced normalization. -/
theorem sourceDown (t : Nat) : NewDown (a t) (c t) :=
  AutoRank.sound weights522 ⟨256161307,268435456,1899633,1990656⟩ (by decide +kernel) t

theorem smallDown (t h d j : Nat) (hh : 31≤h) (hd : 0<d)
    (line : B t=2^h*d) (hj : j<171*(d+1)) : NewDown (a t) j := by
  have b : 2^17*B t≤2*a t+1 := by unfold B a; simp only [Nat.reducePow]; omega
  rw [line,←Nat.mul_assoc] at b
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  have hc : 2^17*2^31*d≤2*a t+1 := by
    exact Nat.le_trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2^17) hp) b
  have wj := Nat.mul_le_mul_right (2*j+1) (TailSlack512.weightBound j)
  have wo := Nat.mul_le_mul_right (2*a t+1)
    (AutoRank.baseBound (fun g => decide (a t%g.m=g.r)) weights522)
  change 1*(2*a t+1)≤AutoRank.wt weights522 (a t)*(2*a t+1) at wo
  rw [Nat.one_mul] at wo
  have jj : 2*j+1≤684*d := by omega
  have lhs := Nat.mul_le_mul_left (4096*2^36) jj
  have strict : 4096*2^36*684*d < 729*(2^17*2^31)*d :=
    Nat.mul_lt_mul_of_pos_right (by decide : 4096*2^36*684 < 729*(2^17*2^31)) hd
  unfold NewDown newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 wj)
    (Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using lhs)
      (Nat.lt_of_lt_of_le strict
        (Nat.le_trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 729 hc)
          (Nat.mul_le_mul_left 729 wo))))

theorem endsY (t h d : Nat) (hh : 31≤h) (line : B t=2^h*d)
    (lower : ∀ j, NewDown (a t) j → Transfer j) : Converges (Y (a t)) := by
  have hd : 0<d := by
    by_cases hz : d=0
    · rw [hz,Nat.mul_zero] at line
      have := (A1563P28Chain119.prices t).1
      omega
    · omega
  have cd : Converges d := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer d hd bad
    exact bj (lower j (smallDown t h d j hh hd line hj))
  obtain ⟨_,py,pc⟩ := history t h d hd line
  have hc := converges_shift (X (c t)) (13+h)
  rw [pc.1] at hc
  have cy := lower _ (sourceDown t) (hc.mp cd)
  have hy := converges_shift (Y (a t)) 15
  rw [py.1] at hy
  exact hy.mp cy

theorem transferFamily (t h d : Nat) (hh : 31≤h) (line : B t=2^h*d)
    (lower : ∀ j, NewDown (a t) j → Transfer j) : Transfer (a t) :=
  fun _ => endsY t h d hh line lower

#print axioms sourceDown
#print axioms smallDown
#print axioms endsY
#print axioms transferFamily
end TailP28High
