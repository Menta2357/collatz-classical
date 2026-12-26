import Q19Point
namespace Q19Alt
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
def j : Prog := ⟨2973748742429915883682951275747553159,4325452712628321487073308391956347072⟩
def x : Prog := ⟨7527301504275724580572470416735993935,10948802178840438764154311867139503526⟩
def u (t : Nat) := 11+16*t
def org (t : Nat) := Q19Mask.org (u t)
def Guard (t : Nat) := ∃ h b : Nat, 2≤h ∧ x.at t+1=2^h*b ∧ (3^h*b)%4=3

private theorem limits (n b : Nat) (hn : 2≤n) (z : (3^n*b)%4=3) :
    (2^n*b)%4=0 ∧ (2^n*b)%16≠4 ∧ (2^n*b)%128≠96 := by
  by_cases h6 : 6≤n
  · have h64 : 64 ∣ 2^n*b := Nat.dvd_trans (Nat.pow_dvd_pow 2 h6) (Nat.dvd_mul_right _ _)
    generalize 2^n*b = a at *
    clear hn h6 z
    omega
  · have en : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases en with rfl|rfl|rfl|rfl <;> omega
theorem veto (t : Nat) (h : Guard t) :
    t%4≠3 ∧ t%32≠22 ∧ t%17592186044416≠8582403672600 := by
  obtain ⟨n,b,hn,e,z⟩ := h
  have lim := limits n b hn z
  rw [← e] at lim
  obtain ⟨div4,lo,hi⟩ := lim
  clear e z hn
  have red (m : Nat) : (x.at t+1)%m = (7527301504275724580572470416735993936%m+
      10948802178840438764154311867139503526%m*(t%m)%m)%m := by
    rw [show x.at t+1=7527301504275724580572470416735993936+10948802178840438764154311867139503526*t by dsimp [x,Prog.at];omega]
    rw [Nat.add_mod, Nat.mul_mod]
  rw [red] at lo hi div4
  constructor
  · intro ht
    rw [ht] at div4
    exact (by decide : (7527301504275724580572470416735993936%4+
      10948802178840438764154311867139503526%4*3%4)%4≠0) div4
  constructor
  · intro ht
    apply lo
    rw [show t%16=6 by rw [← Nat.mod_mod_of_dvd t (by decide : 16 ∣ 32),ht]]
  · intro ht
    apply hi
    rw [show t%128=24 by rw [← Nat.mod_mod_of_dvd t (by decide : 128 ∣ 17592186044416),ht]]

def highRows (p : Prog) (ss : List AutoRank.Sector) :=
  (ss.filter (fun g => decide (283 < g.w ∧ p.a%Nat.gcd p.d g.m = g.r%Nat.gcd p.d g.m))).map (fun g => (g.r,g.m))

theorem weightBound (p : Prog) (t : Nat) (ss : List AutoRank.Sector)
    (h : clearRows (highRows p ss) (p.at t)) : AutoRank.wt ss (p.at t) ≤ 283 := by
  have ok : ∀ g ∈ ss, (p.at t)%g.m=g.r → g.w≤283 := by
    intro g mem eq
    apply Decidable.byContradiction
    intro ng
    have same : p.a%Nat.gcd p.d g.m = g.r%Nat.gcd p.d g.m := by
      apply Decidable.byContradiction
      intro n
      exact P53Three.affineAvoid (t:=t) n eq
    have hm : (g.r,g.m) ∈ highRows p ss :=
      List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mem,decide_eq_true (And.intro (by omega) same)⟩,rfl⟩
    have ne : (p.at t)%g.m≠g.r%g.m := of_decide_eq_true (List.all_eq_true.mp h _ hm)
    exact ne (by rw [← eq,Nat.mod_mod])
  clear h
  induction ss with
  | nil => exact Nat.le_succ_of_le (by decide : 1≤282)
  | cons g gs ih =>
    have tail := ih (fun s mem => ok s (List.mem_cons_of_mem _ mem))
    have head := ok g (by simp)
    unfold AutoRank.wt at tail ⊢
    rw [AutoRank.bound]
    apply Nat.max_le.mpr
    refine ⟨?_,tail⟩
    by_cases hit : (p.at t)%g.m=g.r
    · simp [hit,head hit]
    · simp [hit]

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

theorem price (u : Nat) (h : AutoRank.wt weights522 (j.at u) ≤ 283) :
    NewDown (Q19Mask.org (11+16*u)) (j.at u) := by
  have low := Nat.mul_le_mul_right (2*Q19Mask.org (11+16*u)+1)
    (show 1 ≤ AutoRank.wt weights522 (Q19Mask.org (11+16*u)) from AutoRank.baseBound _ _)
  have hi := Nat.mul_le_mul_right (2*j.at u+1) h
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi h
  dsimp [Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,ad,j,Prog.at]
  omega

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


def sub (p : Prog) : Prog := ⟨p.at 11,p.d*16⟩
theorem subAt (p : Prog) (t : Nat) : (sub p).at t=p.at (u t) := by
  dsimp [sub,Prog.at,u]
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
def topX : Prog := ⟨3*x.a+2,3*x.d⟩

open Q19Mask (entry goal firstP mid lower upper nine q lastP)
theorem link (t : Nat) (h : Guard t) (get : Get (org t)) :
    Converges (Rest28Shadow34.m (Q19Mask.w (u t))) →
    Converges (3*Rest28Shadow34.m (Q19Mask.w (u t))-2) := by
  obtain ⟨p1,p2,p3⟩ := paid t h get
  obtain ⟨height,b,_,eq,term⟩ := h
  have bridge := ReverseAdaptiveQ64.adaptive height (x.at t) b eq (.inl term)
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
end Q19Alt
