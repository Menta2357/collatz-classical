import Entrada545875Between
import Salida545875
import Phase85UnweightedChains
namespace Entrada545875CrossCRT
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

structure FlexSafe (i : Nat) : Prop where
  pos : 0<i
  odd : i%2≠0
  three : i%3≠2
  dyadic : i%8192≠8191
  no15 : i%32≠15
  no58 : i%2048≠1585
  no45 : i%196608≠45
  no103 : i%128≠103
  no54 : i%54≠9
  no205 : i%256≠205
  no343 : i%512≠343
  no443 : i%2048≠443
  no797 : i%2048≠797
  no1387 : i%2048≠1387
  no1431 : i%2048≠1431
  no1563 : i%2048≠1563
  no1917 : i%2048≠1917
  noA : i%2048≠683
  noG : i%2048≠1365
  noD : i%1179648≠771

theorem eligible {i : Nat} (h : FlexSafe i)
    (ng : ¬Fusion701Pruned.NeighborGuard i) : Eligible0 i := by
  refine ⟨?_,?_,ng⟩
  · intro div
    have eq : (i+1)%3=0 := Nat.mod_eq_zero_of_dvd div
    exact h.three (by omega)
  · intro div
    have eq : (i+1)%8192=0 := Nat.mod_eq_zero_of_dvd div
    exact h.dyadic (by omega)

theorem stock {i : Nat} (h : FlexSafe i)
    (ng : ¬Fusion701Pruned.NeighborGuard i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) :
    P53Weighted.Stock i := by
  have odd : i%2=1 := by have ho := h.odd; omega
  have el := eligible h ng
  have no58 : ¬Base0Corte58Q12.Removed58 i :=
    fun hit => h.no58 (P53Three.removed58Exact hit)
  have prior := A7971387.priorNo54 i odd el h.no15 nd h.no45 h.no103 h.no54 no58
  have nj : ¬JointHit i := by
    rintro (h1431 | h1917 | h1387)
    · exact h.no1431 (CollatzResidualBase0Rank0A111431.support h1431)
    · exact h.no1917 h1917
    · exact h.no1387 h1387
  have no797 : ¬Phase797 i := fun e => h.no797 e
  have n38 : ¬A1563R38.Hit i := fun hit => h.no1563 (A1563R38.support hit)
  refine ⟨⟨prior,nf,h.no443,h.no205,h.no343,n38⟩,?_⟩
  rintro ((((core | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49) | (p28 | q37))
  · exact core.elim nj no797
  · exact h.no1563 (A1563Clock.support hit)
  · exact h.no1563 (A1563Cut47.support row)
  · exact h.no1563 (A1563H4.support h4)
  · exact h.no1563 (A1563Cut36.support h36)
  · exact h.no1563 (A1563Cut34.support p34)
  · exact h.no1563 (A1563P53J33Adapter.support j33)
  · exact h.no1563 (A1563J49.support j49)
  · obtain ⟨t,hh,d0,rfl,_,_,_⟩ := p28
    exact h.no1563 (A1563P28Chain119.support t)
  · exact h.no1563 (A1563Q37.support q37)

theorem uOfFlex {i : Nat} (h : FlexSafe i)
    (ng : ¬Fusion701Pruned.NeighborGuard i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) : U i := by
  have st := stock h ng nd nf
  have noBlock : ¬P53Block1365.Block i := by
    intro hit
    have phase : i%2048=1365 := by
      calc
        i%2048=(i%1048576)%2048 := (Nat.mod_mod_of_dvd i (by decide)).symm
        _=1365 := by rw [hit]
    exact h.noG phase
  refine ⟨⟨st,noBlock⟩,?_⟩
  rintro (ha|hg|hd)
  · exact h.noA ha
  · exact h.noG hg
  · exact h.noD hd

def AffineFlex (b s : Nat) : Prop :=
  0<b ∧
  b%Nat.gcd s 2≠0%Nat.gcd s 2 ∧
  b%Nat.gcd s 3≠2%Nat.gcd s 3 ∧
  b%Nat.gcd s 8192≠8191%Nat.gcd s 8192 ∧
  b%Nat.gcd s 32≠15%Nat.gcd s 32 ∧
  b%Nat.gcd s 2048≠1585%Nat.gcd s 2048 ∧
  b%Nat.gcd s 196608≠45%Nat.gcd s 196608 ∧
  b%Nat.gcd s 128≠103%Nat.gcd s 128 ∧
  b%Nat.gcd s 54≠9%Nat.gcd s 54 ∧
  b%Nat.gcd s 256≠205%Nat.gcd s 256 ∧
  b%Nat.gcd s 512≠343%Nat.gcd s 512 ∧
  b%Nat.gcd s 2048≠443%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠797%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1387%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1431%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1563%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1917%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠683%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1365%Nat.gcd s 2048 ∧
  b%Nat.gcd s 1179648≠771%Nat.gcd s 1179648

instance (b s : Nat) : Decidable (AffineFlex b s) := by
  unfold AffineFlex
  infer_instance

theorem affineFlex (b s t : Nat) (h : AffineFlex b s) : FlexSafe (b+s*t) := by
  rcases h with ⟨hb,odd,three,dyadic,no15,no58,no45,no103,no54,no205,no343,no443,no797,no1387,no1431,no1563,no1917,noA,noG,noD⟩
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P53Three.affineAvoid (t:=t) odd
  · exact P53Three.affineAvoid (t:=t) three
  · exact P53Three.affineAvoid (t:=t) dyadic
  · exact P53Three.affineAvoid (t:=t) no15
  · exact P53Three.affineAvoid (t:=t) no58
  · exact P53Three.affineAvoid (t:=t) no45
  · exact P53Three.affineAvoid (t:=t) no103
  · exact P53Three.affineAvoid (t:=t) no54
  · exact P53Three.affineAvoid (t:=t) no205
  · exact P53Three.affineAvoid (t:=t) no343
  · exact P53Three.affineAvoid (t:=t) no443
  · exact P53Three.affineAvoid (t:=t) no797
  · exact P53Three.affineAvoid (t:=t) no1387
  · exact P53Three.affineAvoid (t:=t) no1431
  · exact P53Three.affineAvoid (t:=t) no1563
  · exact P53Three.affineAvoid (t:=t) no1917
  · exact P53Three.affineAvoid (t:=t) noA
  · exact P53Three.affineAvoid (t:=t) noG
  · exact P53Three.affineAvoid (t:=t) noD

def good (a d b e : Nat) : Bool :=
  decide (AffineFlex b e) &&
  GapSeven205Compose.masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) &&
  decide (b%Nat.gcd e R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd e R107Adaptive.row.d) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,e⟩ &&
  decide (b%Nat.gcd e 2048 ≠ 73%Nat.gcd e 2048) &&
  decide (b%Nat.gcd e 2048 ≠ 85%Nat.gcd e 2048) &&
  decide (b%Nat.gcd e 16384 ≠ 1107%Nat.gcd e 16384)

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

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

private theorem paid (a d b e t : Nat) (ih : Salida545875.Restricted (a+d*t))
    (ok : good a d b e=true)
    (h73 : ∀ u, (b+e*u)%2048≠73) (h85 : ∀ u, (b+e*u)%2048≠85)
    (h11 : ∀ u, (b+e*u)%2048≠1107) (hnew : ∀ u, (b+e*u)%2048≠1107) :
    Transfer (b+e*t) := by
  unfold good at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hf,hm⟩,hr⟩,hp⟩,_⟩,_⟩,_⟩ := ok
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t hr)
  intro hl ha h51 h1569 h829
  have pn : ¬ NewlyRemoved (b+e*t) := fun h =>
    h.elim (h73 t) (fun v => v.elim (fun p => h11 t (Phase1107GuardedCandidate.cut_phase _ p)) (not85 (h85 t)))
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*t) := fun h => hnew t (Phase1107AfterTriple.on1107 h)
  exact ih _ ⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩ (AutoRank.sound _ ⟨a,d,b,e⟩ hp t)



theorem middle (t : Nat)
    (hj : Transfer (68853825907477+137260754729766*t)) :
    Converges (125344564852012586+249875578388054016*t) → Converges (1547463763605095+3084883683803136*t) := by
  have l := shift_meet ⟨125344564852012586,249875578388054016⟩ 14 (xp ⟨68853825907477,137260754729766⟩) 0 (by decide +kernel) t
  rw [xp_at] at l
  change Converges (125344564852012586+249875578388054016*t) → _ at l
  have r := shift_meet (yp ⟨68853825907477,137260754729766⟩) 0 ⟨1547463763605095,3084883683803136⟩ 14 (by decide +kernel) t
  rw [yp_at] at r
  change _ → Converges (1547463763605095+3084883683803136*t) at r
  intro hc
  exact r (hj (l hc))
#print axioms middle

theorem close3 (p d t : Nat)
    (ok : good (879342031674561619+15776790092376440832*p) (15776790092376440832*d) (68853825907477+1235346792567894*p) (1235346792567894*d)=true)
    (h73 : ∀ u, (68853825907477+1235346792567894*(p+d*u))%2048≠73)
    (h85 : ∀ u, (68853825907477+1235346792567894*(p+d*u))%2048≠85)
    (h11 : ∀ u, (68853825907477+1235346792567894*(p+d*u))%2048≠1107)
    (ih : Salida545875.Restricted (879342031674561619+15776790092376440832*(p+d*t))) :
    Transfer (879342031674561619+15776790092376440832*(p+d*t)) := by
  have ha (u : Nat) : (879342031674561619+15776790092376440832*p)+(15776790092376440832*d)*u=879342031674561619+15776790092376440832*(p+d*u) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hb (u : Nat) : (68853825907477+1235346792567894*p)+(1235346792567894*d)*u=68853825907477+1235346792567894*(p+d*u) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hi := ih
  rw [←ha] at hi
  have hj := paid (879342031674561619+15776790092376440832*p) (15776790092376440832*d) (68853825907477+1235346792567894*p) (1235346792567894*d) t hi ok
    (by intro u; rw [hb]; exact h73 u) (by intro u; rw [hb]; exact h85 u)
    (by intro u; rw [hb]; exact h11 u) (by intro u; rw [hb]; exact h11 u)
  rw [hb] at hj
  let k : Nat := 0+9*(p+d*t)
  have heJ : 68853825907477+137260754729766*k=68853825907477+1235346792567894*(p+d*t) := by unfold k; omega
  rw [←heJ] at hj
  have mid := middle k hj
  let v : Nat := 1826 + 32768*(p+d*t)
  have he : 178863074726995+481469424205824*v=879342031674561619+15776790092376440832*(p+d*t) := by unfold v; omega
  rw [←he] at ih ⊢
  apply Entrada545875Between.reduce3 v _ ih
  have hL : 25495783736228+68630377364883*v=125344564852012586+249875578388054016*k := by unfold v k; omega
  have hR : 314762762177+847288609443*v=1547463763605095+3084883683803136*k := by unfold v k; omega
  rwa [hL,hR]
#print axioms close3

theorem close60 (p d t : Nat)
    (ok : good (74504362462764618835+141991110831387967488*p) (141991110831387967488*d) (5833805524557649+11118121133111046*p) (11118121133111046*d)=true)
    (h73 : ∀ u, (5833805524557649+11118121133111046*(p+d*u))%2048≠73)
    (h85 : ∀ u, (5833805524557649+11118121133111046*(p+d*u))%2048≠85)
    (h11 : ∀ u, (5833805524557649+11118121133111046*(p+d*u))%2048≠1107)
    (ih : Salida545875.Restricted (74504362462764618835+141991110831387967488*(p+d*t))) :
    Transfer (74504362462764618835+141991110831387967488*(p+d*t)) := by
  have ha (u : Nat) : (74504362462764618835+141991110831387967488*p)+(141991110831387967488*d)*u=74504362462764618835+141991110831387967488*(p+d*u) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hb (u : Nat) : (5833805524557649+11118121133111046*p)+(11118121133111046*d)*u=5833805524557649+11118121133111046*(p+d*u) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hi := ih
  rw [←ha] at hi
  have hj := paid (74504362462764618835+141991110831387967488*p) (141991110831387967488*d) (5833805524557649+11118121133111046*p) (11118121133111046*d) t hi ok
    (by intro u; rw [hb]; exact h73 u) (by intro u; rw [hb]; exact h85 u)
    (by intro u; rw [hb]; exact h11 u) (by intro u; rw [hb]; exact h11 u)
  rw [hb] at hj
  let k : Nat := 42+81*(p+d*t)
  have heJ : 68853825907477+137260754729766*k=5833805524557649+11118121133111046*(p+d*t) := by unfold k; omega
  rw [←heJ] at hj
  have mid := middle k hj
  let v : Nat := 17193 + 32768*(p+d*t)
  have he : 3228169428030547+4333224817852416*v=74504362462764618835+141991110831387967488*(p+d*t) := by unfold v; omega
  rw [←he] at ih ⊢
  apply Entrada545875Between.reduce60 v _ ih
  have hL : 460154840380487+617673396283947*v=125344564852012586+249875578388054016*k := by unfold v k; omega
  have hR : 5680923955316+7625597484987*v=1547463763605095+3084883683803136*k := by unfold v k; omega
  rwa [hL,hR]
#print axioms close60
end Entrada545875CrossCRT
