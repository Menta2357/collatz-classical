import Q19Alt
namespace Q19Good
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 600000
set_option maxRecDepth 16384


open JointGate92V7Last22Guard (AvoidGate gateRows)
open Rest28Triple (Get)
open Rest28Shadow34 (ad)
open Q19Exact (off separate checkLeaf)

open PortNightSeparation (oldRows)

open Q19Point (pt clearRows congested)

open Q19Alt (j x u org price sub subAt topX highRows weightBound)
def Guard (t : Nat) := ∃ h b : Nat, 1≤h ∧ x.at t+1=2^h*b ∧
  (3^h*b)%16=9 ∧ ReverseQ64.GoodQ ((3^h*b-1)/4)

theorem exactGuard (t : Nat) : Guard t ↔ ∃ h b s n d : Nat,
    1≤h ∧ x.at t+1=2^h*b ∧ 3^h*b=9+16*s ∧ 1+3*s=4^n*d ∧ ReverseQ64.Terminal (3^n*d) := by
  constructor
  · rintro ⟨h,b,hh,e,z,s,n,d,a,bn,term⟩
    exact ⟨h,b,s,n,d,hh,e,by omega,bn,term⟩
  · rintro ⟨h,b,s,n,d,hh,e,z,bn,term⟩
    exact ⟨h,b,hh,e,by omega,s,n,d,by omega,bn,term⟩

private theorem notHigher {h k b c : Nat} (e : 2^h*b=2^k*c) (odd : (3^h*b)%4≠0)
    (odd2 : (3^h*b)%4≠2) : k≤h := by
  apply Nat.le_of_not_gt
  intro lt
  have dv : 2^(h+1) ∣ 2^h*b := by
    rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) (Nat.dvd_mul_right _ _)
  obtain ⟨l,hl⟩ := dv
  rw [Nat.pow_succ,Nat.mul_assoc] at hl
  have be := Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by decide : 0<2) : 0<2^h) hl
  have even : 2 ∣ 3^h*b := ⟨3^h*l,by rw [be];ac_rfl⟩
  omega

theorem disjoint (t : Nat) (g : Guard t) : ¬Q19Alt.Guard t := by
  obtain ⟨h,b,_,e,z,_⟩ := g
  rintro ⟨k,c,_,f,z'⟩
  have eq := e.symm.trans f
  have kh := notHigher eq (by omega) (by omega)
  have hk := notHigher eq.symm (by omega) (by omega)
  have : k=h := by omega
  subst k
  have bc := Nat.eq_of_mul_eq_mul_left (show 0<2^h from Nat.pow_pos (by decide)) eq
  subst c
  omega

private theorem limits (n b : Nat) (hn : 1≤n) (z : (3^n*b)%16=9) :
    (2^n*b)%8≠2 ∧ (2^n*b)%64≠20 ∧ (2^n*b)%512≠480 := by
  by_cases h6 : 6≤n
  · have h64 : 64 ∣ 2^n*b := Nat.dvd_trans (Nat.pow_dvd_pow 2 h6) (Nat.dvd_mul_right _ _)
    generalize 2^n*b = a at *
    clear hn h6 z
    omega
  · have en : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases en with rfl|rfl|rfl|rfl|rfl <;> omega

theorem veto (t : Nat) (h : Guard t) :
    t%4≠3 ∧ t%32≠22 ∧ t%17592186044416≠8582403672600 := by
  obtain ⟨n,b,hn,e,z,_⟩ := h
  have lim := limits n b hn z
  rw [← e] at lim
  obtain ⟨odd,lo,hi⟩ := lim
  clear e z hn
  have red (m : Nat) : (x.at t+1)%m = (7527301504275724580572470416735993936%m+
      10948802178840438764154311867139503526%m*(t%m)%m)%m := by
    rw [show x.at t+1=7527301504275724580572470416735993936+10948802178840438764154311867139503526*t by dsimp [x,Prog.at];omega]
    rw [Nat.add_mod, Nat.mul_mod]

  rw [red] at odd lo hi
  refine ⟨?_,?_,?_⟩
  · intro ht
    apply odd
    have r : t%8=3 ∨ t%8=7 := by omega
    rcases r with r|r <;> rw [r]
  · intro ht
    apply lo
    have r : t%64=22 ∨ t%64=54 := by omega
    rcases r with r|r <;> rw [r]
  · intro ht
    apply hi
    rw [show t%512=24 by rw [← Nat.mod_mod_of_dvd t (by decide : 512 ∣ 17592186044416),ht]]

theorem safe (t : Nat) (h : Guard t) : Q19Point.GoodPoint (j.at t) ∧ AutoRank.wt weights522 (j.at t) ≤ 283 := by
  obtain ⟨h1,h2,h3⟩ := veto t h
  have e1 : (j.at t)%256 ≠ 199%256 := Q19Point.exclude 2973748742429915883682951275747553159 4325452712628321487073308391956347072 199 256 64 4 3 3 107 t (by decide +kernel) h1
  have e2 : (j.at t)%2048 ≠ 7%2048 := Q19Point.exclude 2973748742429915883682951275747553159 4325452712628321487073308391956347072 7 2048 64 32 22 11 1331 t (by decide +kernel) h2
  have e3 : (j.at t)%10133099161583616 ≠ 922377397469575%10133099161583616 := Q19Point.exclude 2973748742429915883682951275747553159 4325452712628321487073308391956347072 922377397469575 10133099161583616 576 17592186044416 8582403672600 6448191260707 8746366470621323 t (by decide +kernel) h3

  have wt : AutoRank.wt weights522 (j.at t) ≤ 283 := by
    apply weightBound
    rw [show highRows j weights522 = [(199,256),(7,2048)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact ⟨e1,e2⟩
  refine ⟨(Q19Point.decoder j t).mpr ⟨by dsimp [j,Prog.at];omega,?_,by omega⟩,wt⟩
  rw [show congested j = [(199,256),(7,2048),(922377397469575,10133099161583616),
      (922377397469575,10133099161583616)] by decide +kernel]
  simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
  exact ⟨e1,e2,e3,e3⟩

theorem paid (t : Nat) (h : Guard t) (get : Get (org t)) :
    Transfer (Q19Mask.firstP.at (u t)) ∧ Transfer (Q19Mask.mid.at (u t)) ∧ Transfer (j.at t) := by
  refine ⟨?_,?_,?_⟩
  · exact ShadowHeights.pay (p:=Q19Mask.firstP) (w:=u t) (by decide +kernel)
      (Q19Mask.price (p:=Q19Mask.firstP) (by decide +kernel) _) (by dsimp [Q19Mask.firstP,Prog.at];omega) (by decide +kernel) get
  · exact Q19Route.payExact (p:=Q19Mask.mid) (w:=u t) (by decide +kernel) (Q19Mask.apart _)
      (Q19Mask.price (p:=Q19Mask.mid) (by decide +kernel) _) (by dsimp [Q19Mask.mid,Prog.at];omega) (by decide +kernel) get

  · obtain ⟨⟨leaf,sep,gate,_⟩,wt⟩ := safe t h
    have ne := Q19Exact.notPhase (p:=pt (j.at t)) (n:=167) 0 leaf.2.2.2.1.2.2.2.1
    have tri : (j.at t)%27=13 := by dsimp [j,Prog.at];omega
    have eq : (pt (j.at t)).at 0 = j.at t := by simp [pt,Prog.at]
    have pr := price t wt
    rw [← eq] at tri pr ⊢
    exact Q19Aff.payExact leaf sep pr ⟨ne,by omega⟩ gate get


open Q19Mask (entry goal firstP mid lower upper nine q lastP)
theorem link (t : Nat) (h : Guard t) (get : Get (org t)) :
    Converges (Rest28Shadow34.m (Q19Mask.w (u t))) →
    Converges (3*Rest28Shadow34.m (Q19Mask.w (u t))-2) := by
  obtain ⟨p1,p2,p3⟩ := paid t h get
  obtain ⟨height,b,_,eq,z,term⟩ := h
  have bridge := ReverseAdaptiveQ64.adaptive height (x.at t) b eq (.inr ⟨(3^height*b-1)/4,by omega,term⟩)
  have b1 := shift_meet (xp (sub lastP)) 4 (xp j) 5 (by decide +kernel) t
  have b2 := shift_meet (yp j) 5 topX 0 (by decide +kernel) t
  have b3 := shift_meet x 0 (sub lower) 14 (by decide +kernel) t
  rw [xp_at,xp_at,subAt] at b1
  rw [yp_at,show topX.at t=3*x.at t+2 by dsimp [topX,x,Prog.at];omega] at b2
  rw [subAt] at b3
  have e1 := shift_meet entry 1 (xp firstP) 0 (by decide +kernel) (u t)
  have e2 := shift_meet (yp firstP) 14 nine 0 (by decide +kernel) (u t)
  have e3 := shift_meet nine 5 upper 0 (by decide +kernel) (u t)
  have e4 := shift_meet upper 0 (xp mid) 2 (by decide +kernel) (u t)
  have e5 := shift_meet (yp mid) 12 (xp lastP) 0 (by decide +kernel) (u t)
  have e7 := shift_meet lower 0 q 5 (by decide +kernel) (u t)
  have e8 := shift_meet q 0 goal 15 (by decide +kernel) (u t)
  rw [xp_at] at e1 e4
  rw [yp_at] at e2
  rw [yp_at,xp_at] at e5
  rw [show Rest28Shadow34.m (Q19Mask.w (u t))=entry.at (u t) by dsimp [Rest28Shadow34.m,Q19Mask.w,entry,Prog.at];omega,
      show 3*entry.at (u t)-2=goal.at (u t) by dsimp [entry,goal,Prog.at];omega]
  intro start
  apply e8
  apply e7
  apply b3
  apply bridge
  apply b2
  apply p3
  apply b1
  exact e5 (p2 (e4 (e3 (e2 (p1 (e1 start))))))

theorem transfer (t : Nat) (h : Guard t) (get : Get (org t)) : Transfer (org t) :=
  Rest28Triple.route _ (link t h get) get

theorem result (t : Nat) (h : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t h⟩

theorem combined (t : Nat) (h : Q19Alt.Guard t ∨ Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  h.elim (Q19Alt.result t) (result t)
end Q19Good
