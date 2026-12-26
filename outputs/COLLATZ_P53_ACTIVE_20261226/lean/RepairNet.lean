import RepairBoth
import NexoR7Delta
namespace RepairNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
open RepairCore RepairBoth
open K16Q64 (A z)
set_option maxHeartbeats 950000
set_option maxRecDepth 32768

private theorem phase (u : Nat) : A.at u%2048=167 := by dsimp only [A,Prog.at]; omega
private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

-- Project the tail of the catalog onto its actual 1021 origins.
private theorem guard_even_pre {t h d : Nat} (hh : 1≤h) (e : Q19Second.z.at t=2^h*d) :
    Q19Second.z.at t%2=0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [e]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hh) (Nat.dvd_mul_right _ _)

private theorem even1 {t : Nat} (g : K16Rest28Q19C1AllLowUnion.Guard t) : Q19Second.z.at t%2=0 := by
  rcases g with ⟨w,n,d,bs,rfl,_⟩|⟨⟨h,d,hh,e,_⟩,_⟩|⟨h,d,bs,⟨hh,e,_,_⟩,_⟩
  · dsimp only [Q19Second.z,Prog.at,Q19Pre.T]; omega
  · exact guard_even_pre hh e
  · exact guard_even_pre (by rcases hh with rfl|rfl <;> decide) e

private theorem even_pow {t h d : Nat} (hh : 1≤h) (e : Q19Second.z.at t=2^h*d) :
    Q19Second.z.at t%2=0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [e]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hh) (Nat.dvd_mul_right _ _)

private theorem even2 {t : Nat} (g : K16Rest28Q19LastC3Union.Guard t) : Q19Second.z.at t%2=0 := by
  rcases g with last|⟨h,d,bs,⟨hh,e,_,_⟩,_⟩
  · rcases last with ⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩ <;>
      dsimp only [Q19Second.z,Prog.at] <;> omega
  · exact even_pow (by rcases hh with rfl|rfl <;> decide) e

private theorem even3 {t : Nat} (g : K16Rest28Q19LastTrimUnion.Guard t) : Q19Second.z.at t%2=0 := by
  obtain ⟨⟨v,rfl⟩,_⟩ := g
  dsimp only [Q19Second.z,Prog.at]
  omega

private theorem even11 {t : Nat} (g : K16Rest28Q19GapSixUnion.Guard t) : t%2=0 := by
  rcases g with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩ <;> dsimp only [NexoQ19GapSixLiveH3.idx,NexoQ19GapSixLive.idx,NexoQ19GapSixLiveH5.idx] <;> omega
private theorem even12 {t : Nat} (g : K16Rest28Q19GapSixSmallUnion.Guard t) : t%2=0 := by
  rcases g with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩ <;> dsimp only [NexoQ19GapSixSmallH3.idx,NexoQ19GapSixSmallH4.idx,NexoQ19GapSixSmallH5.idx] <;> omega
private theorem even13 {t : Nat} (g : K16Rest28Q19GapSixNeighborUnion.Guard t) : t%2=0 := by
  rcases g with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩ <;> dsimp only [NexoQ19GapSixNeighborH3.idx,NexoQ19GapSixNeighborH4.idx,NexoQ19GapSixNeighborH5.idx] <;> omega
private theorem even14 {t : Nat} (g : K16Rest28Q19Third29Union.Guard t) : t%2=0 := by
  rcases g with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩ <;> dsimp only [NexoQ19Third29H3.idx,NexoQ19Third29H4.idx,NexoQ19Third29H5.idx] <;> omega
private theorem even15 {t : Nat} (g : K16Rest28Q19ThreeRepairUnion.Guard t) : t%2=0 := by
  rcases g with (⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩)|(⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩) <;> dsimp only [NexoQ19ThreeRepairH3.idx,NexoQ19ThreeRepairH4.idx,NexoQ19ThreeRepairH5.idx,NexoQ19ThreeFullH3.idx,NexoQ19ThreeFullH4.idx,NexoQ19ThreeFullH5.idx] <;> omega
private theorem even16 {t : Nat} (g : K16Rest28Q19LastThreeOneUnion.Guard t) : t%2=0 := by
  rcases g with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩ <;> dsimp only [NexoQ19LastThreeH3.idx,NexoQ19LastThreeH4.idx,NexoQ19LastThreeH5.idx] <;> omega

private theorem parity {t : Nat} (h : Q19Second.z.at t%2=0) : t%2=0 := by
  dsimp only [Q19Second.z,Prog.at] at h
  rw [Nat.add_mod, Nat.mul_mod] at h
  change (0+(1*(t%2))%2)%2=0 at h
  simpa only [Nat.one_mul,Nat.zero_add,Nat.mod_mod] using h

private theorem t_even (v : Nat) : Q19PairHeight.T v%2=0 := by
  unfold Q19PairHeight.T; omega

theorem later {i : Nat} (h : NexoR7Delta.Updated i) :
    K16Q19RecUnion.Candidate i ∨ ∃ t, i=Q19Second.org t ∧ t%2=0 := by
  rcases h with ((((((((((((((((((prev|⟨t,g1,eq⟩)|⟨t,g2,eq⟩)|⟨t,g3,eq⟩)|⟨t,g4,eq⟩)|⟨t,g5,eq⟩)|⟨t,g6,eq⟩)|⟨t,g7,eq⟩)|⟨t,g8,eq⟩)|⟨t,g9,eq⟩)|⟨t,g10,eq⟩)|⟨t,g11,eq⟩)|⟨t,g12,eq⟩)|⟨t,g13,eq⟩)|⟨t,g14,eq⟩)|⟨t,g15,eq⟩)|⟨t,g16,eq⟩)|⟨t,g17,eq⟩)|⟨t,g18,eq⟩)
  · exact .inl prev
  · refine .inr ⟨t,eq,?_⟩
    have e := even1 g1
    exact parity e
  · refine .inr ⟨t,eq,?_⟩
    have e := even2 g2
    exact parity e
  · refine .inr ⟨t,eq,?_⟩
    have e := even3 g3
    exact parity e
  · refine .inr ⟨t,eq,?_⟩
    rcases g4 with h|h|h <;> exact h.1
  · refine .inr ⟨t,eq,?_⟩
    obtain ⟨w,n,d,rfl,_⟩ := g5; exact Nat.mod_eq_zero_of_dvd ⟨w,rfl⟩
  · refine .inr ⟨t,eq,?_⟩
    rcases g6 with ⟨w,n,d,rfl,_⟩|⟨v,rfl⟩
    · exact Nat.mod_eq_zero_of_dvd ⟨w,rfl⟩
    · unfold Q19Source497.T; omega
  · refine .inr ⟨t,eq,?_⟩
    obtain ⟨h,d,hh,e,_⟩ := g7
    have he := even_pow (by omega : 1≤h) e
    exact parity he
  · refine .inr ⟨t,eq,?_⟩
    rcases g8 with ⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩ <;> exact t_even _
  · refine .inr ⟨t,eq,?_⟩
    have h := g9.1; omega
  · refine .inr ⟨t,eq,?_⟩
    obtain ⟨q,rfl⟩ := g10; omega
  · refine .inr ⟨t,eq,?_⟩
    exact even11 g11
  · refine .inr ⟨t,eq,?_⟩
    exact even12 g12
  · refine .inr ⟨t,eq,?_⟩
    exact even13 g13
  · refine .inr ⟨t,eq,?_⟩
    exact even14 g14
  · refine .inr ⟨t,eq,?_⟩
    exact even15 g15
  · refine .inr ⟨t,eq,?_⟩
    exact even16 g16
  · refine .inr ⟨t,eq,?_⟩
    obtain ⟨w,_,n,rfl⟩ := g17
    exact t_even _
  · refine .inr ⟨t,eq,?_⟩
    obtain ⟨w,_,n,rfl⟩ := g18
    exact t_even _
private theorem odd_right {x y : Nat} (h : x*y%2=1) : y%2=1 := by
  by_cases hn : y%2=1
  · exact hn
  have e : y%2=0 := by omega
  rw [Nat.mul_mod,e,Nat.mul_zero,Nat.zero_mod] at h
  contradiction

private theorem first_odd {h a b t : Nat} (e : 3^(h+2)*b=1+2^(5+2*a)*t) :
    b%2=1 := by
  apply odd_right (x := 3^(h+2))
  rw [e, show 5+2*a=(4+2*a)+1 by omega, Nat.pow_succ]
  rw [show 1+2^(4+2*a)*2*t = 1+2*(2^(4+2*a)*t) by congr 1; ac_rfl]
  omega

private theorem third_mod8 {l c : Nat} (g : ThirdK16.Branch l c) : c%8=1 := by
  obtain ⟨hl,d,rfl,_⟩ := g
  have dv : 8 ∣ 2*4^l*d := by
    have e : 4^l=4^2*4^(l-2) := by rw [←Nat.pow_add]; congr 1; omega
    rw [e]
    exact ⟨4*(4^(l-2)*d),by simp only [← Nat.mul_assoc]⟩
  have zero := Nat.mod_eq_zero_of_dvd dv
  omega

private theorem older_cases (i : Nat) :
    K16Rest28Q19PreRecUnion.Candidate i →
      K17FirstTwo.Candidate i ∨ K16Rest28Union.K16 i ∨ K16PivotUnion.Extra i ∨ i%2048=1021 := by
  rintro ((((((((((((((((((((((((old|kk|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨u,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|(⟨w,_,rfl⟩|⟨w,_,rfl⟩))|⟨w,_,rfl⟩)|⟨u,_,rfl⟩)|⟨t,_,rfl⟩)|pivot)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩) <;>
    first
    | exact .inl old
    | exact .inr (.inl kk)
    | exact .inr (.inr (.inl pivot))
    | exact .inr (.inr (.inr (show (a+ad*_)%2048=1021 by unfold a ad; omega)))


theorem unique_c {u h a b t s h' a' b' t' : Nat}
    (f : Frame u h a b t s)
    (e : 243*z.at u+86=2^(5+2*h')*b')
    (g : 3^(h'+2)*b'=1+2^(5+2*a')*t') (odd : (3^a'*t')%2=1) :
    3^a'*t'=3^a*t := by
  obtain ⟨_,u1,u2,u3⟩ := f
  have hh := Base0K1L15.uniqueOddPow _ _ _ _ (first_odd u2) (first_odd g) (u1.symm.trans e)
  have he : h=h' := by omega
  subst h'
  have be : b=b' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (u1.symm.trans e)
  subst b'
  have ta : t%2=1 := odd_right (x:=3^a) (by omega)
  have ae := Base0K1L15.uniqueOddPow (5+2*a) (5+2*a') t t' ta (odd_right odd)
    (Nat.add_left_cancel (u2.symm.trans g))
  have az : a=a' := by omega
  subst a'
  have te : t=t' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel (u2.symm.trans g))
  rw [te]

private theorem pin {s c : Nat} (e : 1+3*c=8*s) (shape : s%128=113) :
    c%1024=301 := by
  have E : 3*c=903+1024*(s/128) := by omega
  have h : c+2048*c=301+1024*(602+683*(s/128)) := by omega
  omega

theorem fresh167 {u h a b t s : Nat}
    (f : Frame u h a b t s) (shape : s%128=113)
    (fail : ¬∃ tag n, Q19Rec.Derives tag n s) (pivot : u%32768≠9062) :
    LiveNow (A.at u) ∧ ¬NexoR7Delta.Updated (A.at u) := by
  have same (v : Nat) (e : A.at u=A.at v) : v=u := by dsimp only [A,Prog.at] at e;omega
  have ph := phase u
  have ce := f.2.2.2
  have c10 := pin ce shape
  have c8 : (3^a*t)%8=5 := by rw [←Nat.mod_mod_of_dvd _ (show 8∣1024 by decide),c10]
  have ex (v : Nat) (e : A.at u=Q19Second.org v) : False := by
    have pe : Q19Second.org v%2048=1021 := origin_phase _
    rw [←e] at pe; omega
  refine ⟨(K16ExpandedFresh.fresh u).1,fun p => ?_⟩
  rcases later p with (pre|⟨v,H,B,D,T,eq,_,e,g,seed⟩)|⟨v,eq,_⟩
  · rcases older_cases _ pre with old|kk|⟨j,eq⟩|other
    · exact (K16ExpandedFresh.fresh u).2 old
    · rcases kk with ((⟨v,H,B,D,T,eq,_,e,g,mask⟩|⟨v,H,B,D,T,l,eq,_,_,e,g,mask⟩)|⟨v,H,B,D,T,eq,_,e,g,mask⟩)
      · have : v=u := same v eq
        subst v
        have r : (3^B*T)%8=1 := by rcases mask with m|m|m <;> omega
        have odd : (3^B*T)%2=1 := by rw [←Nat.mod_mod_of_dvd _ (show 2∣8 by decide),r]
        rw [unique_c f e g odd,c8] at r
        contradiction
      · have : v=u := same v eq
        subst v
        have r := third_mod8 mask
        have odd : (3^B*T)%2=1 := by rw [←Nat.mod_mod_of_dvd _ (show 2∣8 by decide),r]
        rw [unique_c f e g odd,c8] at r
        contradiction
      · have : v=u := same v eq
        subst v
        have odd : (3^B*T)%2=1 := by rcases mask with m|m <;> omega
        have sc := unique_c f e g odd
        rw [←sc, ← Nat.mod_mod_of_dvd _ (show 1024∣16384 by decide)] at c10
        rcases mask with m|m <;> rw [m] at c10 <;> contradiction
    · have hq := same (K16PivotUnion.parameter j) eq
      apply pivot
      rw [←hq]
      unfold K16PivotUnion.parameter;omega
    · omega
  · have : v=u := same v eq
    subst v
    obtain ⟨tag,n,S,cs,path⟩ := seed
    have sc := unique_c f e g (by omega)
    have : S=s := by omega
    subst S
    exact fail ⟨_,_,path⟩
  · exact ex v eq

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


theorem fresh1021 {t : Nat} (odd : t%2=1)
    (fail : ¬∃ tag n, Q19Rec.Derives tag n (Q19Second.z.at t))
    (old : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org t)) :
    ¬NexoR7Delta.Updated (Q19Second.org t) := by
  have same (v : Nat) (e : Q19Second.org t=Q19Second.org v) : v=t := by
    dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at e; omega
  intro p
  rcases later p with ((prev|⟨v,g,eq⟩)|⟨u,_,_,_,_,eq,_⟩)|⟨v,eq,mv⟩
  · exact old prev
  · have : v=t := same _ eq
    subst v
    rcases g with ⟨w,n,d,et,_⟩|⟨i,n,g⟩
    · unfold Q19Pre.T at et;omega
    · exact fail ⟨_,_,g⟩
  · have aux : Q19Second.org t%2048=1021 := origin_phase _
    rw [eq,phase] at aux; contradiction
  · have := same _ eq;omega

theorem test668405 : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org 668405) := by
  refine outside_previous (by decide +kernel) (by decide +kernel)
    (no_meeting (clock:=1068) (by decide +kernel) (by decide +kernel))
    (outside_productive (K:=136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 10694493 by unfold Q19Aff.Guard Q19Aff.allow;decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 10694493) by decide +kernel) point
  all_goals
    rintro ⟨k,e,_⟩
    dsimp only [Q19Second.z,Prog.at] at e
    omega

theorem test17358837 : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org 17358837) := by
  refine outside_previous (by decide +kernel) (by decide +kernel)
    (no_meeting (clock:=827) (by decide +kernel) (by decide +kernel))
    (outside_productive (K:=140) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 277741405 by unfold Q19Aff.Guard Q19Aff.allow;decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 277741405) by decide +kernel) point
  all_goals
    rintro ⟨k,e,_⟩
    dsimp only [Q19Second.z,Prog.at] at e
    omega

end RepairNet
