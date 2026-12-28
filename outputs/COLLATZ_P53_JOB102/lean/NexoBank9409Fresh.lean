import Job88Early75MaxDelta1021
namespace NexoBank9409
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

private theorem height_zero {w H B : Nat} (hm : m w%8=4) (e : m w=1+4^H*B) :
    H=0 := by
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

private theorem outside_normalized {w H B : Nat}
    (hm : m w%8=4) (e : m w=1+4^H*B) (norm : 3^H*B%8=7) : False := by
  have hz := height_zero hm e
  subst H
  simp only [Nat.pow_zero,Nat.one_mul] at e norm
  omega

private theorem outside_anchor {w H B s : Nat}
    (hm : m w%8=4) (e : m w=1+4^H*B) (norm : 3^H*B=8*s-1) : False := by
  have hz := height_zero hm e
  subst H
  simp only [Nat.pow_zero,Nat.one_mul] at e norm
  omega

private theorem outside_sister {w H B t : Nat}
    (hm : m w%8=4) (e : m w=1+4^H*B) (d : 1+3^H*B=ShadowSister.y.at t) : False := by
  apply outside_normalized hm e
  dsimp only [ShadowSister.y, Prog.at] at d
  omega

theorem outside_change (w : Nat) (hm : m w%8=4) :
    ¬K16Rest28ChangeUnion.Candidate (a+ad*w) := by
  have base := (K16Rest28Union.tripleFresh w).2
  have hp : (a+ad*w)%2048=1021 := by unfold a ad; omega
  have same (v : Nat) (e : a+ad*w=a+ad*v) : w=v :=
    Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
  rintro (((((((((((((((old|k|triple)|recursive)|varCut)|oddCut)|mixedCut)|mergeCut)|autoCut)|shadow)|heightCut)|sisterCut)|oddQ)|evenQ)|low)|val3)|changeCut)
  · exact base old
  · have hk := k16_phase k
    omega
  · obtain ⟨v,⟨J,D,e,c⟩,eq⟩ := triple
    have hv := same v eq
    subst v
    exact outside_normalized hm e (by omega)
  · obtain ⟨v,⟨J,n,D,t,_,e,c,_⟩,eq⟩ := recursive
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,ls,D,t,_,e,c,_⟩,eq⟩ := varCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,l,h,ls,D,t,e,c,_⟩,eq⟩ := oddCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,b,ys,D,t,_,e,c,_⟩,eq⟩ := mixedCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,ys,D,t,e,c,_⟩,eq⟩ := mergeCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,bs,D,t,e,c,_⟩,eq⟩ := autoCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨u,eq⟩ := shadow
    have e := same _ eq
    have h := ShadowPort.corridor u
    rw [← e] at h
    omega
  · obtain ⟨v,⟨J,K,D,hJ,_,e,_⟩,eq⟩ := heightCut
    have hv := same v eq
    subst v
    exact (Nat.ne_of_gt hJ) (height_zero hm e)
  · obtain ⟨v,⟨J,D,t,e,d,_⟩,eq⟩ := sisterCut
    have hv := same v eq
    subst v
    exact outside_sister hm e d
  · obtain ⟨v,⟨J,D,t,e,d,_⟩,eq⟩ := oddQ
    have hv := same v eq
    subst v
    exact outside_sister hm e d
  · obtain ⟨v,⟨J,D,t,e,d,_⟩,eq⟩ := evenQ
    have hv := same v eq
    subst v
    exact outside_sister hm e d
  · obtain ⟨v,⟨J,D,t,d,_⟩,eq⟩ := low
    have hv := same v eq
    subst v
    apply outside_normalized hm d.1
    have h := ShadowLow.four d
    omega
  · obtain ⟨v,⟨J,D,t,d,_⟩,eq⟩ := val3
    have hv := same v eq
    subst v
    apply outside_normalized hm d.1
    have h := ShadowVal3.three d
    omega
  · obtain ⟨v,⟨J,D,t,e,d⟩,eq⟩ := changeCut
    have hv := same v eq
    subst v
    apply outside_normalized hm e
    dsimp only [ShadowChange.y, Prog.at] at d
    omega


theorem fresh9409 : ¬K16Rest28ChangeUnion.Candidate (a+ad*9409) :=
  outside_change 9409 (by decide)
#print axioms fresh9409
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

private theorem height_zero_even {w H B : Nat} (hp : m w%2=0)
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
  have hh := height_zero_even hp d.1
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


theorem outsideQ19 : ¬K16Rest28Q19Z1Union.Candidate (a+ad*9409) := by
  let w := 9409
  have hp : m w%2=0 := by decide
  have direct : ∀ k, orbit (m w) k ≠ orbit (3*m w-2) k :=
    no_meeting (clock:=500) (by decide +kernel) (by decide +kernel)
  have ws (v : Nat) (eq : a+ad*w=a+ad*v) : v=w := by
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  change ¬K16Rest28Q19Z1Union.Candidate (a+ad*w)
  rintro ((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)
  · exact fresh9409 change
  · have hv := ws v eq
    subst v
    have hz := height_zero_even hp e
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
    have hz := height_zero_even hp e
    subst H
    have entry : m w%8388608=4451668 := by decide
    simp only [Nat.pow_zero,Nat.one_mul] at e rem
    omega
  · have hv := ws v eq
    subst v
    exact outside_productive (K:=102) hp (by decide +kernel) (by decide +kernel) (by decide +kernel) pr
  · have h := ws (Q19Mask.w u) eq
    dsimp only [w,Q19Mask.w] at h
    omega
  · have h := ws (Q19Mask.w (Q19Alt.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Alt.u] at h
    omega
  · have h := congrArg (fun i : Nat => i%2048) eq
    have hp' : (a+ad*w)%2048=1021 := by unfold a ad; omega
    change (a+ad*w)%2048=K16PivotUnion.index v%2048 at h
    dsimp only [K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega
  · have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  · have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  · have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
#print axioms outsideQ19


def i : Nat := a+ad*9409
theorem phase : i%2048=1021 := by decide
theorem same (t : Nat) (E : i=Q19Second.org t) : False := by
  dsimp only [i,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at E
  omega
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  have P := phase
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offRepair : ¬RepairDelta.Updated i := by
  intro h
  rcases h with (old|⟨t,g,eq⟩|⟨u,_,_,_,_,_,_,_,eq⟩)
  · rcases RepairNet.later old with ((prev|⟨t,g,eq⟩)|⟨u,_,_,_,_,eq,_⟩)|⟨t,eq,_⟩
    · exact outsideQ19 prev
    · exact same t eq
    · exact off167 u eq
    · exact same t eq
  · exact same t eq
  · exact off167 u eq
theorem offCompression : ¬CompressionDelta.Updated i := by
  rintro (old|⟨s,G,E⟩)
  · exact offRepair old
  · exact same s E
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  have NP : i%2048≠1175 := by rw [phase]; decide
  exact offCompression (MinYRecCommonMiddleFresh.beforeMiddle i (.inr phase) ((MinYRecCommonLateFresh.beforeLate i NP).mp h))
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨(Rest28Mixed.fresh 9409).1,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact offIndependent old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    exact same _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    exact same _ E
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
    · exact same _ E
theorem after39 : LiveNow i ∧ ¬Job39HighShadowDelta.Updated i := by
  refine ⟨after38.1,?_⟩
  rintro (old|hit)
  · exact after38.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · exact same _ E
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
    exact same _ E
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
    exact same _ E
theorem after54 : LiveNow i ∧ ¬Job54Offset17Delta1021.Updated i := by
  refine ⟨after53.1,?_⟩
  rintro (old|hit)
  · exact after53.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after55 : LiveNow i ∧ ¬Job55Gap54Delta1021.Updated i := by
  refine ⟨after54.1,?_⟩
  rintro (old|hit)
  · exact after54.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after56 : LiveNow i ∧ ¬Job56Gap47Delta1021.Updated i := by
  refine ⟨after55.1,?_⟩
  rintro (old|hit)
  · exact after55.2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after57 : LiveNow i ∧ ¬Job57Gap14Delta1021.Updated i := by
  refine ⟨after56.1,?_⟩
  rintro (old|hit)
  · exact after56.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after58 : LiveNow i ∧ ¬Job58Gap8Delta1021.Updated i := by
  refine ⟨after57.1,?_⟩
  rintro (old|hit)
  · exact after57.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after59 : LiveNow i ∧ ¬Job59Run2Delta1021.Updated i := by
  refine ⟨after58.1,?_⟩
  rintro (old|hit)
  · exact after58.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after60 : LiveNow i ∧ ¬Job60ExtraEvenDelta1021.Updated i := by
  refine ⟨after59.1,?_⟩
  rintro (old|hit)
  · exact after59.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after61 : LiveNow i ∧ ¬Job61RedV41Delta1021.Updated i := by
  refine ⟨after60.1,?_⟩
  rintro (old|hit)
  · exact after60.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after62 : LiveNow i ∧ ¬Job62ThreeEvenDelta1021.Updated i := by
  refine ⟨after61.1,?_⟩
  rintro (old|hit)
  · exact after61.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after63 : LiveNow i ∧ ¬Job63ThreeEvenOddDelta1021.Updated i := by
  refine ⟨after62.1,?_⟩
  rintro (old|hit)
  · exact after62.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after64 : LiveNow i ∧ ¬Job64RedV43Delta1021.Updated i := by
  refine ⟨after63.1,?_⟩
  rintro (old|hit)
  · exact after63.2 old
  · obtain ⟨⟨row,mem,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after65 : LiveNow i ∧ ¬Job65H9RationalDelta.Updated i := by
  refine ⟨after64.1,?_⟩
  rintro (old|hit)
  · exact after64.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after66 : LiveNow i ∧ ¬Job66RedV44Delta1021.Updated i := by
  refine ⟨after65.1,?_⟩
  rintro (old|hit)
  · exact after65.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after67 : LiveNow i ∧ ¬Job67RationalHeightDelta.Updated i := by
  refine ⟨after66.1,?_⟩
  rintro (old|hit)
  · exact after66.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after68 : LiveNow i ∧ ¬Job68RedV45Delta1021.Updated i := by
  refine ⟨after67.1,?_⟩
  rintro (old|hit)
  · exact after67.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after69 : LiveNow i ∧ ¬Job69RedRecutDelta1021.Updated i := by
  refine ⟨after68.1,?_⟩
  rintro (old|hit)
  · exact after68.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after70 : LiveNow i ∧ ¬Job70RedV47Delta1021.Updated i := by
  refine ⟨after69.1,?_⟩
  rintro (old|hit)
  · exact after69.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after71 : LiveNow i ∧ ¬Job71RedV47JointDelta1021.Updated i := by
  refine ⟨after70.1,?_⟩
  rintro (old|hit)
  · exact after70.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after72 : LiveNow i ∧ ¬Job72RedV48Delta1021.Updated i := by
  refine ⟨after71.1,?_⟩
  rintro (old|hit)
  · exact after71.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after73 : LiveNow i ∧ ¬Job73RedV49Delta1021.Updated i := by
  refine ⟨after72.1,?_⟩
  rintro (old|hit)
  · exact after72.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after74 : LiveNow i ∧ ¬Job74RedV50Delta1021.Updated i := by
  refine ⟨after73.1,?_⟩
  rintro (old|hit)
  · exact after73.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after75 : LiveNow i ∧ ¬Job75RedV51Delta1021.Updated i := by
  refine ⟨after74.1,?_⟩
  rintro (old|hit)
  · exact after74.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after76 : LiveNow i ∧ ¬Job76RedV52Delta1021.Updated i := by
  refine ⟨after75.1,?_⟩
  rintro (old|hit)
  · exact after75.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after77 : LiveNow i ∧ ¬Job77V73DirectDelta1021.Updated i := by
  refine ⟨after76.1,?_⟩
  rintro (old|hit)
  · exact after76.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after78 : LiveNow i ∧ ¬Job78V75DirectDelta1021.Updated i := by
  refine ⟨after77.1,?_⟩
  rintro (old|hit)
  · exact after77.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after79 : LiveNow i ∧ ¬Job79V76WideDelta1021.Updated i := by
  refine ⟨after78.1,?_⟩
  rintro (old|hit)
  · exact after78.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after80 : LiveNow i ∧ ¬Job80V77UnionDelta1021.Updated i := by
  refine ⟨after79.1,?_⟩
  rintro (old|hit)
  · exact after79.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after81 : LiveNow i ∧ ¬Job81V78GapTwoDelta1021.Updated i := by
  refine ⟨after80.1,?_⟩
  rintro (old|hit)
  · exact after80.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after82 : LiveNow i ∧ ¬Job82V79HeightDelta1021.Updated i := by
  refine ⟨after81.1,?_⟩
  rintro (old|hit)
  · exact after81.2 old
  · obtain ⟨⟨w,⟨h,u,hp,hu,G,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after83 : LiveNow i ∧ ¬Job83V80MinusDelta1021.Updated i := by
  refine ⟨after82.1,?_⟩
  rintro (old|hit)
  · exact after82.2 old
  · obtain ⟨⟨w,⟨G,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after84 : LiveNow i ∧ ¬Job84V81ReverseDelta1021.Updated i := by
  refine ⟨after83.1,?_⟩
  rintro (old|hit)
  · exact after83.2 old
  · obtain ⟨⟨w,⟨G,_,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after85 : LiveNow i ∧ ¬Job85V82SevenDelta1021.Updated i := by
  refine ⟨after84.1,?_⟩
  rintro (old|hit)
  · exact after84.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after86 : LiveNow i ∧ ¬Job86V83FiveDelta1021.Updated i := by
  refine ⟨after85.1,?_⟩
  rintro (old|hit)
  · exact after85.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after87 : LiveNow i ∧ ¬Job87EarlyAnchor75Delta1021.Updated i := by
  refine ⟨after86.1,?_⟩
  rintro (old|hit)
  · exact after86.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob86EarlyAnchor75.O.at v at E
    rw [NexoJob86EarlyAnchor75.origin] at E
    exact same _ E
#print axioms after87

theorem after88 : LiveNow i ∧ ¬Job88Early75MaxDelta1021.Updated i := by
  refine ⟨after87.1,?_⟩
  rintro (old|hit)
  · exact after87.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob87Early75Max.O.at v at E
    rw [NexoJob87Early75Max.origin] at E
    dsimp only [i,a,ad] at E
    omega
#print axioms after88
end NexoBank9409
