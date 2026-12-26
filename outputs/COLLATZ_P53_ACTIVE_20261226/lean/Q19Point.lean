import Q19Aff
namespace Q19Point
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384


open JointGate92V7Last22Guard (AvoidGate gateRows)
open Rest28Triple (Get)
open Rest28Shadow34 (ad)
open Q19Exact (off separate checkLeaf)

open PortNightSeparation (oldRows)
abbrev Row := Nat × Nat
def pt (x : Nat) : Prog := ⟨x,0⟩
def GoodPoint (x : Nat) : Prop :=
  checkLeaf (pt x) ∧ separate (pt x) ∧ AvoidGate x 0 ∧ AutoRank.wt weights522 x ≤ 567
instance (x : Nat) : Decidable (GoodPoint x) := by unfold GoodPoint; infer_instance

def flexRows : List Row := [(0, 2), (2, 3), (8191, 8192), (15, 32), (1585, 2048), (45, 196608), (103, 128), (9, 54), (205, 256), (343, 512), (443, 2048), (797, 2048), (1387, 2048), (1431, 2048), (1563, 2048), (1917, 2048), (683, 2048), (1365, 2048), (771, 1179648)]
def phaseRows : List Row := [(73,2048),(85,2048),(1107,2048),(167,2048),(1793,2048),(149,2048)]
def catalog : List Row := flexRows ++ masks.map (fun z => (z.2,z.1)) ++
  [(R107Adaptive.row.a,R107Adaptive.row.d)] ++ phaseRows ++ oldRows ++
  [special] ++ Q19Exact.rows ++ gateRows
def clearRows (xs : List Row) (x : Nat) := xs.all (fun z => decide (x%z.2 ≠ z.1%z.2)) = true
def congested (p : Prog) := catalog.filter (fun z =>
  decide (p.a%Nat.gcd p.d z.2 = z.1%Nat.gcd p.d z.2))

theorem cleanIff (x : Nat) (hs : x%special.2 ≠ special.1%special.2) :
    clean (pt x) = true ↔ clearRows oldRows x := by
  simp only [clean,pt,Nat.gcd_zero_left,clearRows,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h z hz
    rcases h z hz with hh|rfl
    · exact hh
    · exact hs
  · exact fun h z hz => Or.inl (h z hz)

theorem catalogIff (x : Nat) :
    GoodPoint x ↔ 0<x ∧ clearRows catalog x ∧ AutoRank.wt weights522 x ≤ 567 := by
  by_cases hs : x%special.2 ≠ special.1%special.2
  · have cl := cleanIff x hs
    unfold GoodPoint checkLeaf
    rw [cl]
    simp only [pt,AffineFlex,off,Q19Exact.neq,separate,AvoidGate,Nat.gcd_zero_left,
      clearRows,catalog,flexRows,phaseRows,List.all_append,List.all_map,Function.comp_def,
      List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    simp only [and_assoc] <;> try rfl
  · simp only [GoodPoint,checkLeaf,pt,Nat.gcd_zero_left,clearRows,catalog,
      List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,hs,
      and_false,false_and]

theorem reduceRows (p : Prog) (v : Nat) :
    clearRows catalog (p.at v) ↔ clearRows (congested p) (p.at v) := by
  simp only [clearRows,List.all_eq_true,congested,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact fun h z hz => h z hz.1
  · intro h z hz
    by_cases e : p.a%Nat.gcd p.d z.2 = z.1%Nat.gcd p.d z.2
    · exact h z ⟨hz,e⟩
    · simpa only [Q19Aff.point,Nat.gcd_zero_left] using Q19Aff.inheritMod (p:=p) (x:=z.1) (y:=z.2) v e

theorem decoder (p : Prog) (v : Nat) :
    GoodPoint (p.at v) ↔ 0<p.at v ∧ clearRows (congested p) (p.at v) ∧
      AutoRank.wt weights522 (p.at v) ≤ 567 := by
  rw [catalogIff,reduceRows]

theorem price (u : Nat) (h : AutoRank.wt weights522 (Q19Mask.lastP.at u) ≤ 567) :
    NewDown (Q19Mask.org u) (Q19Mask.lastP.at u) := by
  have low := Nat.mul_le_mul_right (2*Q19Mask.org u+1)
    (show 1 ≤ AutoRank.wt weights522 (Q19Mask.org u) from AutoRank.baseBound _ _)
  have hi := Nat.mul_le_mul_right (2*Q19Mask.lastP.at u+1) h
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi h
  dsimp [Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,ad,Q19Mask.lastP,Prog.at]
  omega

theorem paid (u : Nat) (h : GoodPoint (Q19Mask.lastP.at u)) (get : Get (Q19Mask.org u)) :
    Transfer (Q19Mask.firstP.at u) ∧ Transfer (Q19Mask.mid.at u) ∧ Transfer (Q19Mask.lastP.at u) := by
  refine ⟨?_,?_,?_⟩
  · exact ShadowHeights.pay (p:=Q19Mask.firstP) (w:=u) (by decide +kernel)
      (Q19Mask.price (p:=Q19Mask.firstP) (by decide +kernel) _) (by dsimp [Q19Mask.firstP,Prog.at];omega) (by decide +kernel) get
  · exact Q19Route.payExact (p:=Q19Mask.mid) (w:=u) (by decide +kernel) (Q19Mask.apart _)
      (Q19Mask.price (p:=Q19Mask.mid) (by decide +kernel) _) (by dsimp [Q19Mask.mid,Prog.at];omega) (by decide +kernel) get

  · obtain ⟨leaf,sep,gate,wt⟩ := h
    have ne := Q19Exact.notPhase (p:=pt (Q19Mask.lastP.at u)) (n:=167) 0 leaf.2.2.2.1.2.2.2.1
    have tri : (Q19Mask.lastP.at u)%27=6 := by dsimp [Q19Mask.lastP,Prog.at];omega
    have eq : (pt (Q19Mask.lastP.at u)).at 0 = Q19Mask.lastP.at u := by simp [pt,Prog.at]
    have pr := price u wt
    rw [← eq] at tri pr ⊢
    exact Q19Aff.payExact leaf sep pr ⟨ne,by omega⟩ gate get

def Guard (u : Nat) := Q19Aff.Guard u ∨ GoodPoint (Q19Mask.lastP.at u)
theorem transfer (u : Nat) (h : Guard u) (get : Get (Q19Mask.org u)) : Transfer (Q19Mask.org u) := by
  rcases h with old|new
  · exact Q19Aff.transfer u old get
  · exact Rest28Triple.route _ (Q19Mask.link _ (paid u new get)) get
theorem result (u : Nat) (hu : Guard u) :
    LiveNow (Q19Mask.org u) ∧ ¬K17FirstTwo.Candidate (Q19Mask.org u) ∧
    (Get (Q19Mask.org u) → Transfer (Q19Mask.org u)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w u)).1,(Rest28Mixed.fresh (Q19Mask.w u)).2,transfer u hu⟩

theorem exclude (a d b m g period bad l offset v : Nat)
    (cert : 0<g ∧ m=g*period ∧ (offset+l*a)%m=0 ∧ (l*d)%m=g ∧ (offset+l*b)%m=g*bad)
    (h : v%period ≠ bad) : (a+d*v)%m ≠ b%m := by
  intro eq
  obtain ⟨pos,hm,h0,hd,hb⟩ := cert
  have he := congrArg (fun z => (offset+l*z)%m) eq
  dsimp only at he
  rw [← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod, ← Nat.add_mod_mod offset (l*(b%m)), Nat.mul_mod_mod, Nat.add_mod_mod] at he
  apply h
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    g*(v%period) = (g*v)%m := by rw [hm,Nat.mul_mod_mul_left]
    _ = (offset+l*(a+d*v))%m := by
      rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc l d,← Nat.mod_add_mod,h0,Nat.zero_add,← Nat.mod_mul_mod (l*d),hd]
    _ = (offset+l*b)%m := by simpa only [Nat.add_mod_mod] using he
    _ = g*bad := hb

def Controls (c v : Nat) : Prop :=
  (c=42 ∧ v%16≠7) ∨
  (c=57 ∧ v%4≠0 ∧ v%16≠5) ∨
  (c=19 ∧ v%2199023255552≠992222141843) ∨
  (c=23 ∧ v%134217728≠126510926) ∨
  (c=63 ∧ v%128≠112 ∧ v%256≠16) ∨
  (c=52 ∧ v%16≠1 ∧ v%512≠27 ∧ v%64≠11)

theorem controls (c v : Nat) (h : Controls c v) : GoodPoint ((Q19Mask.row c).at v) := by
  rcases h with ⟨rfl,h0⟩|⟨rfl,h0,h1⟩|⟨rfl,h0⟩|⟨rfl,h0⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1,h2⟩
  · apply (decoder (Q19Mask.row 42) v).mpr
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,Nat.le_trans (AutoRank.upper weights522 (Q19Mask.row 42).a (Q19Mask.row 42).d v) (by decide +kernel)⟩
    rw [show congested (Q19Mask.row 42) = [(829, 2048)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact exclude 5677156686573644382443743142581487805 8650905425256642974146616783912694144 829 2048 128 16 7 11 2017 v (by decide +kernel) h0
  · apply (decoder (Q19Mask.row 57) v).mpr
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,Nat.le_trans (AutoRank.upper weights522 (Q19Mask.row 57).a (Q19Mask.row 57).d v) (by decide +kernel)⟩
    rw [show congested (Q19Mask.row 57) = [(343, 512), (1239, 2048)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact ⟨exclude 7704712645618170079509356451311025495 8650905425256642974146616783912694144 343 512 128 4 0 3 507 v (by decide +kernel) h0,
      exclude 7704712645618170079509356451311025495 8650905425256642974146616783912694144 1239 2048 128 16 5 11 1347 v (by decide +kernel) h1⟩
  · apply (decoder (Q19Mask.row 19) v).mpr
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,Nat.le_trans (AutoRank.upper weights522 (Q19Mask.row 19).a (Q19Mask.row 19).d v) (by decide +kernel)⟩
    rw [show congested (Q19Mask.row 19) = [(691783048102515, 7599824371187712)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact exclude 2568237549372038313609802735862863347 8650905425256642974146616783912694144 691783048102515 7599824371187712 3456 2199023255552 992222141843 1752387737705 1360049529108309 v (by decide +kernel) h0
  · apply (decoder (Q19Mask.row 23) v).mpr
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,Nat.le_trans (AutoRank.upper weights522 (Q19Mask.row 23).a (Q19Mask.row 23).d v) (by decide +kernel)⟩
    rw [show congested (Q19Mask.row 23) = [(2571, 463856467968)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact exclude 3108919138450578499493966284857406731 8650905425256642974146616783912694144 2571 463856467968 3456 134217728 126510926 41080937 331602671229 v (by decide +kernel) h0
  · apply (decoder (Q19Mask.row 63) v).mpr
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,Nat.le_trans (AutoRank.upper weights522 (Q19Mask.row 63).a (Q19Mask.row 63).d v) (by decide +kernel)⟩
    rw [show congested (Q19Mask.row 63) = [(54267, 147456), (17403, 294912)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact ⟨exclude 8515735029235980358335601774802840571 8650905425256642974146616783912694144 54267 147456 1152 128 112 35 146607 v (by decide +kernel) h0,
      exclude 8515735029235980358335601774802840571 8650905425256642974146616783912694144 17403 294912 1152 256 16 35 294063 v (by decide +kernel) h1⟩
  · apply (decoder (Q19Mask.row 52) v).mpr
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,Nat.le_trans (AutoRank.upper weights522 (Q19Mask.row 52).a (Q19Mask.row 52).d v) (by decide +kernel)⟩
    rw [show congested (Q19Mask.row 52) = [(2041, 2048), (69369, 589824), (14073, 221184)] by decide +kernel]
    simp only [clearRows,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
    exact ⟨exclude 7028860659269994847154152015067846265 8650905425256642974146616783912694144 2041 2048 128 16 1 11 205 v (by decide +kernel) h0,
      exclude 7028860659269994847154152015067846265 8650905425256642974146616783912694144 69369 589824 1152 512 27 35 552309 v (by decide +kernel) h1,
      exclude 7028860659269994847154152015067846265 8650905425256642974146616783912694144 14073 221184 3456 64 11 41 124575 v (by decide +kernel) h2⟩

theorem guarded (c v : Nat) (h : Controls c v) : Guard (c+64*v) := by
  right
  rw [show Q19Mask.lastP.at (c+64*v)=(Q19Mask.row c).at v by dsimp [Q19Mask.row,Prog.at,Q19Mask.lastP];omega]
  exact controls c v h
end Q19Point
