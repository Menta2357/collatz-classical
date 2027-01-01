import Job67RationalHeightBank
namespace RationalHeightOld
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
open RepairCore RepairBoth
open K16Q64 (A z)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega
private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

private theorem no_meeting {x clock : Nat}
    (hx : orbit x clock=1) (hy : orbit (3*x-2) clock=2) (k : Nat) :
    orbit x k ≠ orbit (3*x-2) k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun y => orbit y (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit (3*x-2) k) (clock-k) at h'
    rw [←orbit_add,←orbit_add,show k+(clock-k)=clock by omega,hx,hy] at h'
    contradiction
  · rw [show k=clock+(k-clock) by omega,orbit_add,orbit_add,hx,hy] at h
    exact cycles _ h

private theorem height_zero {w H B : Nat} (hp : m w%2=0)
    (e : m w=1+4^H*B) : H=0 := by
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

private theorem outside_productive {w K : Nat} (hp : m w%2=0)
    (norm : AnchorDecode.norm w 0=m w) (cap : m w-1<9*2^K)
    (table : (List.range (K-36)).all (fun n => AnchorDecode.reject w 0 (36+n)) = true) :
    ¬Productive.Guard w := by
  rintro ⟨r,l,f,k,ps,H,B,t,c,ht,d⟩
  have hh := height_zero hp d.1
  subst H
  have bound : k<K := by
    apply Nat.lt_of_not_ge
    intro hk
    have le := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have hc := (AnchorDecode.decode c ht d).2.2.1
    rw [norm] at hc
    exact (Nat.not_lt_of_ge le) (Nat.lt_of_le_of_lt hc cap)
  have low := (AnchorDecode.limits c).2.2.1
  have row := List.all_eq_true.mp table (k-36) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le low,AnchorDecode.necessary c ht d] at row
  contradiction

private theorem outside_previous {t : Nat}
    (parity : m (Q19Mask.w (Q19Second.u t))%8=2)
    (entry : m (Q19Mask.w (Q19Second.u t))%8388608=6195882)
    (direct : ∀ k, orbit (m (Q19Mask.w (Q19Second.u t))) k ≠
      orbit (3*m (Q19Mask.w (Q19Second.u t))-2) k)
    (prod : ¬Productive.Guard (Q19Mask.w (Q19Second.u t)))
    (point : ¬Q19Point.Guard (Q19Second.u t))
    (no2 : ¬Q19Second.Guard t) (noE : ¬Q19Even.Guard t) (noZ : ¬Q19Z1.Guard t) :
    ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have hp : m w%2=0 := by change m w%8=2 at parity; omega
  have ws (v : Nat) (eq : Q19Second.org t=a+ad*v) : v=w := by
    change a+ad*w=a+ad*v at eq
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  have params (v : Nat) (eq : Q19Second.org t=Q19Second.org v) : v=t := by
    have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  rintro ((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)
  · exact K16Rest28DirectEntryHUnion.outside_change w parity change
  · have hv := ws v eq
    subst v
    have hz := height_zero hp e
    subst H
    have rootEq : 1+3^0*B=m w := by simpa only [Nat.pow_zero,Nat.one_mul] using e.symm
    rw [rootEq] at path
    have rel : QAutomaton.Rel ShadowDirect.start (m w) (3*m w-2) := by
      change ((3*m w-2:Nat):Int)=3*(m w:Int)-2
      have lo : 0<m w := by unfold m; omega
      omega
    exact direct _ (QAutomaton.meet rel path ok)
  · have hv := ws v eq
    subst v
    have hz := height_zero hp e
    subst H
    change m w%8388608=6195882 at entry
    simp only [Nat.pow_zero,Nat.one_mul] at e rem
    omega
  · have hv := ws v eq
    subst v
    exact prod pr
  · have h := ws (Q19Mask.w u) eq
    have eu : u=Q19Second.u t := by dsimp only [w,Q19Mask.w] at h; omega
    exact point (eu ▸ pt)
  · have h := ws (Q19Mask.w (Q19Alt.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u,Q19Alt.u] at h
    omega
  · have h := congrArg (fun i : Nat => i%2048) eq
    have hp' := origin_phase w
    change (a+ad*w)%2048=K16PivotUnion.index v%2048 at h
    dsimp only [K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega
  · exact no2 ((params v eq) ▸ second)
  · exact noE ((params v eq) ▸ evenCut)
  · exact noZ ((params v eq) ▸ z1)


theorem testFresh : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org 3151424825324223508) := by
  refine outside_previous (by decide +kernel) (by decide +kernel)
    (no_meeting (clock:=1034) (by decide +kernel) (by decide +kernel))
    (outside_productive (K:=178) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 50422797205187576141 by unfold Q19Aff.Guard Q19Aff.allow;decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 50422797205187576141) by decide +kernel) point
  · rintro ⟨k,e,g⟩
    dsimp only [Q19Second.z,Prog.at] at e
    rcases g with ⟨q,hq,_⟩|⟨a,ha,_⟩ <;> omega
  all_goals
    rintro ⟨k,e,_⟩
    dsimp only [Q19Second.z,Prog.at] at e
    omega

theorem noDerives (s : Nat) (hs : s%128=126) : ¬∃ tag n, Q19Rec.Derives tag n s := by
  rintro ⟨tag,n,d⟩
  cases d with
  | base h =>
    cases h with
    | seven k g => rcases g with ⟨q,hq,_⟩|⟨a,ha,_⟩ <;> omega
    | three k g => omega
    | fortyNine k g => omega
  | step k h => omega
private theorem noPair {x y clock : Nat}
    (hx : orbit x clock=1) (hy : orbit y clock=2) (k : Nat) :
    orbit x k ≠ orbit y k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun z => orbit z (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit y k) (clock-k) at h'
    rw [←orbit_add,←orbit_add,show k+(clock-k)=clock by omega,hx,hy] at h'
    contradiction
  · rw [show k=clock+(k-clock) by omega,orbit_add,orbit_add,hx,hy] at h
    exact cycles _ h

private theorem notLow (h d : Nat) (bs : List Bool) :
    ¬Q19Low.Data 3151424825324223508 h d bs := by
  rintro ⟨hl,eq,odd,tracks,run⟩
  change 17252163496980853747482905376949804111496596054353260542=2^h*d at eq
  have H : h=1 := by rcases hl with rfl|rfl <;> omega
  subst h
  have D : d=8626081748490426873741452688474902055748298027176630271 := by omega
  subst d
  have neq := noPair (x:=8626081748490426873741452688474902055748298027176630271)
    (y:=Q19Low.high 1 8626081748490426873741452688474902055748298027176630271)
    (clock:=998) (by decide +kernel) (by decide +kernel)
  have rel : QAutomaton.Rel (Q19Low.start 1) 8626081748490426873741452688474902055748298027176630271
      (Q19Low.high 1 8626081748490426873741452688474902055748298027176630271) := by unfold QAutomaton.Rel Q19Low.start Q19Low.high; decide +kernel
  exact neq _ (QAutomaton.meet rel tracks run)

private theorem offEvenNet : ¬NexoR7Delta.Updated (Q19Second.org 3151424825324223508) := by
  have same (v : Nat) (e : Q19Second.org 3151424825324223508=Q19Second.org v) : v=3151424825324223508 := by
    dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at e; omega
  intro p
  rcases p with ((((((((((((((((((prev|⟨t,g1,e1⟩)|⟨t,g2,e2⟩)|⟨t,g3,e3⟩)|⟨t,g4,e4⟩)|⟨t,g5,e5⟩)|⟨t,g6,e6⟩)|⟨t,g7,e7⟩)|⟨t,g8,e8⟩)|⟨t,g9,e9⟩)|⟨t,g10,e10⟩)|⟨t,g11,e11⟩)|⟨t,g12,e12⟩)|⟨t,g13,e13⟩)|⟨t,g14,e14⟩)|⟨t,g15,e15⟩)|⟨t,g16,e16⟩)|⟨t,g17,e17⟩)|⟨t,g18,e18⟩)
  · rcases prev with ((old|⟨v,g,eq⟩)|⟨u,_,_,_,_,eq,_⟩)
    · exact testFresh old
    · have h := same _ eq
      subst v
      rcases g with ⟨w,n,d,et,_⟩|⟨i,n,g⟩
      · unfold Q19Pre.T at et;omega
      · exact noDerives _ (by decide) ⟨_,_,g⟩
    · have aux : Q19Second.org 3151424825324223508%2048=1021 := by decide +kernel
      rw [eq] at aux
      simp only [A,Prog.at] at aux
      omega
  · have H := same _ e1; subst t
    rcases g1 with ⟨w,n,d,bs,eq,_⟩|⟨⟨h,d,hh,e,g,lim⟩,_⟩|⟨h,d,bs,data,_⟩
    · unfold Q19Pre.T at eq;omega
    · change 17252163496980853747482905376949804111496596054353260542=2^h*d at e
      have hh1 : h=1 := by
        by_cases hn : h=1
        · exact hn
        · have h2 : 2≤h := by omega
          have dv : 4∣(17252163496980853747482905376949804111496596054353260542:Nat) := by
            rw [e]
            exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h2) (Nat.dvd_mul_right _ _)
          omega
      subst h
      have dd : d=8626081748490426873741452688474902055748298027176630271 := by omega
      subst d
      have c := lim (by decide +kernel)
      omega
    · exact notLow h d bs data
  · have H := same _ e2;subst t
    rcases g2 with old|⟨h,d,bs,data,_,_⟩
    · rcases old with ⟨v,e⟩|⟨v,e⟩|⟨v,e⟩ <;> omega
    · exact notLow h d bs data
  · have H := same _ e3;subst t
    obtain ⟨⟨v,e⟩,_⟩:=g3;omega
  · have H := same _ e4;subst t
    exact (show ¬Q19Select.Guard 3151424825324223508 by decide +kernel) g4
  · have H := same _ e5;subst t
    obtain ⟨w,n,d,ew,en,_,g⟩ := g5
    have W : w=1575712412662111754 := by omega
    subst w
    change 25878245245471280621224358065424706167244894081529890813=2^n*d at en
    have N : n=0 := by
      cases n with
      | zero => rfl
      | succ l => rw [Nat.pow_succ,Nat.mul_right_comm] at en;omega
    subst n
    simp only [Nat.pow_zero,Nat.one_mul] at en g
    omega
  · have H := same _ e6;subst t
    rcases g6 with ⟨w,n,d,ew,_,en,g⟩|⟨v,e⟩
    · have W : w=1575712412662111754 := by omega
      subst w
      change 25878245245471280621224358065424706167244894081529890813=2^n*d at en
      have N : n=0 := by
        cases n with
        | zero => rfl
        | succ l => rw [Nat.pow_succ,Nat.mul_right_comm] at en;omega
      subst n
      simp only [Nat.pow_zero,Nat.one_mul] at en g
      omega
    · unfold Q19Source497.T at e;omega
  · have H := same _ e7;subst t
    obtain ⟨h,d,hh,e,_,_⟩:=g7
    have dw : 8∣Q19Second.z.at 3151424825324223508 := by rw [e];exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hh) (Nat.dvd_mul_right _ _)
    change 8∣17252163496980853747482905376949804111496596054353260542 at dw
    omega
  · have H := same _ e8;subst t
    rcases g8 with ⟨n,e⟩|⟨n,e⟩|⟨n,e⟩ <;> unfold Q19PairHeight.T at e <;> omega
  · have H := same _ e9;subst t
    have h := g9.1;omega
  · have H := same _ e10;subst t
    obtain ⟨q,e⟩:=g10;omega
  · have H := same _ e11;subst t
    rcases g11 with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;> dsimp only [NexoQ19GapSixLiveH3.idx,NexoQ19GapSixLive.idx,NexoQ19GapSixLiveH5.idx] at e <;> omega
  · have H := same _ e12;subst t
    rcases g12 with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;> dsimp only [NexoQ19GapSixSmallH3.idx,NexoQ19GapSixSmallH4.idx,NexoQ19GapSixSmallH5.idx] at e <;> omega
  · have H := same _ e13;subst t
    rcases g13 with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;> dsimp only [NexoQ19GapSixNeighborH3.idx,NexoQ19GapSixNeighborH4.idx,NexoQ19GapSixNeighborH5.idx] at e <;> omega
  · have H := same _ e14;subst t
    rcases g14 with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;> dsimp only [NexoQ19Third29H3.idx,NexoQ19Third29H4.idx,NexoQ19Third29H5.idx] at e <;> omega
  · have H := same _ e15;subst t
    rcases g15 with (⟨q,e⟩|⟨q,e⟩|⟨q,e⟩)|(⟨q,e⟩|⟨q,e⟩|⟨q,e⟩) <;> dsimp only [NexoQ19ThreeRepairH3.idx,NexoQ19ThreeRepairH4.idx,NexoQ19ThreeRepairH5.idx,NexoQ19ThreeFullH3.idx,NexoQ19ThreeFullH4.idx,NexoQ19ThreeFullH5.idx] at e <;> omega
  · have H := same _ e16;subst t
    rcases g16 with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;> dsimp only [NexoQ19LastThreeH3.idx,NexoQ19LastThreeH4.idx,NexoQ19LastThreeH5.idx] at e <;> omega
  · have H := same _ e17;subst t
    obtain ⟨w,_,n,e⟩:=g17
    unfold LastEvenRows.idx Q19PairHeight.T at e;omega
  · have H := same _ e18;subst t
    obtain ⟨w,_,n,e⟩:=g18
    unfold NexoR7Rows.idx Q19PairHeight.T at e;omega

theorem offRepair : ¬RepairDelta.Updated (Q19Second.org 3151424825324223508) := by
  rintro (old|⟨v,g,eq⟩|⟨u,_,_,_,_,_,_,_,eq⟩)
  · exact offEvenNet old
  · have same : v=3151424825324223508 := by
      dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad] at eq
      omega
    subst v
    have H := (RepairBoth.reentry g).1
    exact (by decide : Q19Second.z.at 3151424825324223508%128≠113) H
  · have H := congrArg (fun x : Nat => x%2048) eq
    have p : Q19Second.org 3151424825324223508%2048=1021 := by decide
    have q : K16Q64.A.at u%2048=167 := by simp only [A,Prog.at];omega
    change Q19Second.org 3151424825324223508%2048=A.at u%2048 at H
    rw [p,q] at H
    contradiction
#print axioms testFresh
#print axioms offRepair
end RationalHeightOld

namespace RationalHeightFresh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
def t : Nat := 3151424825324223508
def i : Nat := Q19Second.org t
theorem phase : i%2048=1021 := by decide +kernel
theorem same (s : Nat) (E : i=Q19Second.org s) : t=s := by
  dsimp only [i,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad] at E
  omega
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  have P := phase
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offCompression : ¬CompressionDelta.Updated i := by
  rintro (old|⟨s,G,E⟩)
  · exact RationalHeightOld.offRepair old
  · have S := same s E
    subst s
    obtain ⟨H,k,l,d,n,_,hl,_,hH,_,_,eq,_⟩ := G
    change 128*(2^H*d)=9*17252163496980853747482905376949804111496596054353260542+7 at eq
    omega
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  have NP : i%2048≠1175 := by rw [phase]; decide
  exact offCompression (MinYRecCommonMiddleFresh.beforeMiddle i (.inr phase) ((MinYRecCommonLateFresh.beforeLate i NP).mp h))
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u 3151424825324223508))).1,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact offIndependent old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    have H := same _ E
    unfold t MinYRecShadow2Wide145Active.t at H
    omega
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    have H := same _ E
    unfold t MinYRec695Chain83Active.t at H
    omega
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact off167 _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact off167 _ E
theorem after38 : LiveNow i ∧ ¬Job38Positive2Delta.Updated i := by
  refine ⟨witness.1,?_⟩
  rintro (old|hit)
  · exact witness.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · have h := same _ E
      change 3151424825324223508=17358837+2^792*v at h
      omega
theorem after39 : LiveNow i ∧ ¬Job39HighShadowDelta.Updated i := by
  refine ⟨after38.1,?_⟩
  rintro (old|hit)
  · exact after38.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · have h := same _ E
      change 3151424825324223508=236943727+1073741824*v at h
      omega
theorem after40 : LiveNow i ∧ ¬Job40HighShadow13Delta.Updated i := by
  refine ⟨after39.1,?_⟩
  rintro (old|hit)
  · exact after39.2 old
  · obtain ⟨v,_,E⟩ := hit.1
    exact off167 _ E
theorem after51 : LiveNow i ∧ ¬Job51AllDelta.Updated i := by
  refine ⟨after40.1,?_⟩
  intro h
  rcases h with (((((((((((old|h41)|h42)|h43)|h44)|h45)|h46)|h47)|h48)|h49)|h50)|h51)
  · exact after40.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := h41
    have H := same _ E
    change 3151424825324223508=367+512*w at H
    omega
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h42
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h43
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h44
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h45
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h46
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h47
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h48
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h49
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h50
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h51
    exact off167 _ E
theorem after53 : LiveNow i ∧ ¬Job53T45Delta1021.Updated i := by
  refine ⟨after51.1,?_⟩
  rintro (old|hit)
  · exact after51.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := hit
    have H := same _ E
    change 3151424825324223508=45+512*w at H
    omega
theorem after54 : LiveNow i ∧ ¬Job54Offset17Delta1021.Updated i := by
  refine ⟨after53.1,?_⟩
  rintro (old|hit)
  · exact after53.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Offset17Bank1021.t r w) from E)
    rcases rr with rfl|rfl|rfl
    all_goals
      dsimp [t,Offset17Bank1021.t,Offset17Bank1021.row37,Offset17Bank1021.row133,Offset17Bank1021.row197] at H
      omega
theorem after55 : LiveNow i ∧ ¬Job55Gap54Delta1021.Updated i := by
  refine ⟨after54.1,?_⟩
  rintro (old|hit)
  · exact after54.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (Gap54Pay1021.t w) from E)
    dsimp [t,Gap54Pay1021.t,Gap54Normalize1021.t] at H
    omega
theorem after56 : LiveNow i ∧ ¬Job56Gap47Delta1021.Updated i := by
  refine ⟨after55.1,?_⟩
  rintro (old|hit)
  · exact after55.2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Gap47Bank1021.t (Gap47Table1021.row e c) w) from E)
    simp only [Gap47Table1021.bank,List.mem_cons,List.mem_nil_iff,false_or,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals
      dsimp [t,Gap47Bank1021.t,Gap47Bank1021.s,Gap54Normalize1021.t,Gap47Table1021.row,Gap47Refine1021.split,Gap47Table1021.E53,Gap47Table1021.E43,Gap47Table1021.E109,Gap47Table1021.E91,Gap47Bank1021.row53,Gap47Bank1021.row43,Gap47Bank1021.row109,Gap47Bank1021.row91] at H
      omega
theorem after57 : LiveNow i ∧ ¬Job57Gap14Delta1021.Updated i := by
  refine ⟨after56.1,?_⟩
  rintro (old|hit)
  · exact after56.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Gap14Bank1021.t r w) from E)
    rcases rr with rfl|rfl|rfl|rfl
    all_goals
      dsimp [t,Gap14Bank1021.t,Gap14Bank1021.s,Gap54Normalize1021.t,Gap14Bank1021.row89,Gap14Bank1021.row153,Gap14Bank1021.row261,Gap14Bank1021.row299] at H
      omega
theorem after58 : LiveNow i ∧ ¬Job58Gap8Delta1021.Updated i := by
  refine ⟨after57.1,?_⟩
  rintro (old|hit)
  · exact after57.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Gap8Bank1021.t r w) from E)
    rcases rr with rfl|rfl
    all_goals
      dsimp [t,Gap8Bank1021.t,Gap8Bank1021.s,Gap54Normalize1021.t,Gap8Bank1021.row417,Gap8Bank1021.row299] at H
      omega
theorem after59 : LiveNow i ∧ ¬Job59Run2Delta1021.Updated i := by
  refine ⟨after58.1,?_⟩
  rintro (old|hit)
  · exact after58.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Run2Bank1021.t r w) from E)
    rcases rr with rfl|rfl
    all_goals
      dsimp [t,Run2Bank1021.t,Run2Bank1021.s,Gap54Normalize1021.t,Run2Bank1021.row257,Run2Bank1021.row345] at H
      omega
theorem after60 : LiveNow i ∧ ¬Job60ExtraEvenDelta1021.Updated i := by
  refine ⟨after59.1,?_⟩
  rintro (old|hit)
  · exact after59.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    subst r
    have H := same _ (show i=Q19Second.org (ExtraEvenBank1021.t ExtraEvenBank1021.row9501 w) from E)
    dsimp [t,ExtraEvenBank1021.t,ExtraEvenBank1021.s,Gap54Normalize1021.t,ExtraEvenBank1021.row9501] at H
    omega
theorem after61 : LiveNow i ∧ ¬Job61RedV41Delta1021.Updated i := by
  refine ⟨after60.1,?_⟩
  rintro (old|hit)
  · exact after60.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (RedV41Bank1021.t r w) from E)
    rcases rr with rfl|rfl <;> dsimp [t,RedV41Bank1021.t] at H <;> omega

theorem after62 : LiveNow i ∧ ¬Job62ThreeEvenDelta1021.Updated i := by
  refine ⟨after61.1,?_⟩
  rintro (old|hit)
  · exact after61.2 old
  · obtain ⟨⟨w,⟨r,u,H,G⟩,E⟩,_,_⟩:=hit
    have Ht := same _ (show i=Q19Second.org (ThreeEvenAdaptive1021.t w) from E)
    dsimp [t,ThreeEvenAdaptive1021.t,ThreeEvenAdaptive1021.s,Gap54Normalize1021.t] at Ht
    have W : w=192347706623792 := by omega
    subst w
    have R : r≤1 := by
      by_cases hr : r≤1
      · exact hr
      · exfalso
        have hd : 16384∣(ThreeEvenAdaptive1021.v 192347706623792-2) := by
          rw [H,show 2+2^(10+2*r)*u-2=2^(10+2*r)*u by omega]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 14≤10+2*r by omega)) (Nat.dvd_mul_right _ _)
        exact (by decide +kernel : ¬16384∣(ThreeEvenAdaptive1021.v 192347706623792-2)) hd
    have V : ThreeEvenAdaptive1021.v 192347706623792=18423086703074769114133356474311143355392116977964150786 := by decide +kernel
    rw [V] at H
    have rr : r=0 ∨ r=1 := by omega
    rcases rr with rfl|rfl
    · change 18423086703074769114133356474311143355392116977964150786=2+1024*u at H
      have Q : u=17991295608471454213020855931944475933000114236293116 := by omega
      subst u
      exact (by decide +kernel : ¬(729*3^0*17991295608471454213020855931944475933000114236293116+1)%8=4) G
    · change 18423086703074769114133356474311143355392116977964150786=2+4096*u at H
      have Q : u=4497823902117863553255213982986118983250028559073279 := by omega
      subst u
      exact (by decide +kernel : ¬(729*3^1*4497823902117863553255213982986118983250028559073279+1)%8=4) G
theorem after63 : LiveNow i ∧ ¬Job63ThreeEvenOddDelta1021.Updated i := by
  refine ⟨after62.1,?_⟩
  rintro (old|hit)
  · exact after62.2 old
  · obtain ⟨⟨w,⟨r,u,H,G⟩,E⟩,_,_⟩:=hit
    have Ht := same _ (show i=Q19Second.org (ThreeEvenAdaptive1021.t w) from E)
    dsimp [t,ThreeEvenAdaptive1021.t,ThreeEvenAdaptive1021.s,Gap54Normalize1021.t] at Ht
    have W : w=192347706623792 := by omega
    subst w
    have R : r≤1 := by
      by_cases hr : r≤1
      · exact hr
      · exfalso
        have hd : 8192∣(ThreeEvenAdaptive1021.v 192347706623792-2) := by
          rw [H,show 2+2^(9+2*r)*u-2=2^(9+2*r)*u by omega]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 13≤9+2*r by omega)) (Nat.dvd_mul_right _ _)
        exact (by decide +kernel : ¬8192∣(ThreeEvenAdaptive1021.v 192347706623792-2)) hd
    have V : ThreeEvenAdaptive1021.v 192347706623792=18423086703074769114133356474311143355392116977964150786 := by decide +kernel
    rw [V] at H
    have rr : r=0 ∨ r=1 := by omega
    rcases rr with rfl|rfl
    · change 18423086703074769114133356474311143355392116977964150786=2+512*u at H
      have Q : u=35982591216942908426041711863888951866000228472586232 := by omega
      subst u
      exact (by decide +kernel : ¬(243*3^0*35982591216942908426041711863888951866000228472586232+1)%128=50) G
    · change 18423086703074769114133356474311143355392116977964150786=2+2048*u at H
      have Q : u=8995647804235727106510427965972237966500057118146558 := by omega
      subst u
      exact (by decide +kernel : ¬(243*3^1*8995647804235727106510427965972237966500057118146558+1)%128=50) G
theorem after64 : LiveNow i ∧ ¬Job64RedV43Delta1021.Updated i := by
  refine ⟨after63.1,?_⟩
  rintro (old|hit)
  · exact after63.2 old
  · obtain ⟨⟨row,_,w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV41Bank1021.t row.a w) from E)
    dsimp [t,RedV41Bank1021.t] at H
    omega
#print axioms after64

theorem after65 : LiveNow i ∧ ¬Job65H9RationalDelta.Updated i := by
  refine ⟨after64.1,?_⟩
  rintro (old|hit)
  · exact after64.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (H9Rational1985.t w) from E)
    dsimp [t,H9Rational1985.t,H9Rational1985.s,Gap54Normalize1021.t] at H
    omega
theorem after66 : LiveNow i ∧ ¬Job66RedV44Delta1021.Updated i := by
  refine ⟨after65.1,?_⟩
  rintro (old|hit)
  · exact after65.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV44Adaptive.t w) from E)
    dsimp [t,RedV44Adaptive.t,RedV44Adaptive.s] at H
    omega
#print axioms after66
end RationalHeightFresh
