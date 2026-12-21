import Salida545875
import Phase85UnweightedChains
namespace Entrada545875Between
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

private theorem paidPeriod (a d b e t : Nat) (ih : Salida545875.Restricted (a+d*t))
    (ok : (List.range 27).all (fun r => good (a+d*r) (d*27) (b+e*r) (e*27))=true)
    (h73 : ∀ u, (b+e*u)%2048≠73) (h85 : ∀ u, (b+e*u)%2048≠85)
    (h11 : ∀ u, (b+e*u)%2048≠1107) :
    Transfer (b+e*t) := by
  let r := t%27
  let v := t/27
  have ht : r+27*v=t := Nat.mod_add_div t 27
  have hA : (a+d*r)+(d*27)*v=a+d*t := by
    calc
      _ = a+d*(r+27*v) := by simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      _ = _ := by rw [ht]
  have hB : ∀ w, (b+e*r)+(e*27)*w=b+e*(r+27*w) := by
    intro w
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hr : r ∈ List.range 27 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hgood := List.all_eq_true.mp ok r hr
  rw [← hA] at ih
  have q := paid (a+d*r) (d*27) (b+e*r) (e*27) v ih hgood
    (fun w => by rw [hB]; exact h73 _)
    (fun w => by rw [hB]; exact h85 _)
    (fun w => by rw [hB]; exact h11 _)
    (fun w => by rw [hB]; exact h11 _)
  rw [hB,ht] at q
  exact q

theorem reduce3 (t : Nat)
    (middle : Converges (25495783736228+68630377364883*t) → Converges (314762762177+847288609443*t))
    (ih : Salida545875.Restricted (178863074726995+481469424205824*t)) : Transfer (178863074726995+481469424205824*t) := by
  let v : Nat := 28429520+76527504*t
  have ea : Salida545875.a v = 178863074726995+481469424205824*t := by unfold Salida545875.a v; omega
  have eb : X (Salida545875.b v) = (xp ⟨1572038742717,4231664861184⟩).at t := by
    rw [xp_at]
    change X (Salida545875.b v) = X (1572038742717+4231664861184*t)
    congr 1
    unfold Salida545875.b v
    omega
  have hj := paidPeriod 178863074726995 481469424205824 22056955457535 59373627899904 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have hk := paidPeriod 178863074726995 481469424205824 2757119432191 7421703487488 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  rw [←ea] at ih ⊢
  apply Salida545875.viaExit v ih
  intro hx
  rw [ea] at hx
  rw [eb]
  have h0 := shift_meet (xp ⟨178863074726995,481469424205824⟩) 0 (xp ⟨22056955457535,59373627899904⟩) 16 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨22056955457535,59373627899904⟩) 41 ⟨25495783736228,68630377364883⟩ 0 (by decide +kernel) t
  rw [yp_at] at h1
  change _ → Converges (25495783736228+68630377364883*t) at h1
  have h2 := shift_meet ⟨314762762177,847288609443⟩ 0 (xp ⟨2757119432191,7421703487488⟩) 38 (by decide +kernel) t
  rw [xp_at] at h2
  change Converges (314762762177+847288609443*t) → _ at h2
  have h3 := shift_meet (yp ⟨2757119432191,7421703487488⟩) 37 (xp ⟨1572038742717,4231664861184⟩) 14 (by decide +kernel) t
  rw [yp_at] at h3
  exact h3 (hk (h2 (middle (h1 (hj (h0 hx))))))
#print axioms reduce3

theorem reduce26 (t : Nat)
    (middle : Converges (200884525890929+205891132094649*t) → Converges (2480055875198+2541865828329*t))
    (ih : Salida545875.Restricted (1409284936586323+1444408272617472*t)) : Transfer (1409284936586323+1444408272617472*t) := by
  let v : Nat := 223999808+229582512*t
  have ea : Salida545875.a v = 1409284936586323+1444408272617472*t := by unfold Salida545875.a v; omega
  have eb : X (Salida545875.b v) = (xp ⟨12386293387965,12694994583552⟩).at t := by
    rw [xp_at]
    change X (Salida545875.b v) = X (12386293387965+12694994583552*t)
    congr 1
    unfold Salida545875.b v
    omega
  have hj := paidPeriod 1409284936586323 1444408272617472 173789560090623 178120883699712 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have hk := paidPeriod 1409284936586323 1444408272617472 21723695011327 22265110462464 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  rw [←ea] at ih ⊢
  apply Salida545875.viaExit v ih
  intro hx
  rw [ea] at hx
  rw [eb]
  have h0 := shift_meet (xp ⟨1409284936586323,1444408272617472⟩) 0 (xp ⟨173789560090623,178120883699712⟩) 16 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨173789560090623,178120883699712⟩) 41 ⟨200884525890929,205891132094649⟩ 0 (by decide +kernel) t
  rw [yp_at] at h1
  change _ → Converges (200884525890929+205891132094649*t) at h1
  have h2 := shift_meet ⟨2480055875198,2541865828329⟩ 0 (xp ⟨21723695011327,22265110462464⟩) 38 (by decide +kernel) t
  rw [xp_at] at h2
  change Converges (2480055875198+2541865828329*t) → _ at h2
  have h3 := shift_meet (yp ⟨21723695011327,22265110462464⟩) 37 (xp ⟨12386293387965,12694994583552⟩) 14 (by decide +kernel) t
  rw [yp_at] at h3
  exact h3 (hk (h2 (middle (h1 (hj (h0 hx))))))
#print axioms reduce26

theorem reduce60 (t : Nat)
    (middle : Converges (460154840380487+617673396283947*t) → Converges (5680923955316+7625597484987*t))
    (ih : Salida545875.Restricted (3228169428030547+4333224817852416*t)) : Transfer (3228169428030547+4333224817852416*t) := by
  let v : Nat := 513103712+688747536*t
  have ea : Salida545875.a v = 3228169428030547+4333224817852416*t := by unfold Salida545875.a v; omega
  have eb : X (Salida545875.b v) = (xp ⟨28372582863549,38084983750656⟩).at t := by
    rw [xp_at]
    change X (Salida545875.b v) = X (28372582863549+38084983750656*t)
    congr 1
    unfold Salida545875.b v
    omega
  have hj := paidPeriod 3228169428030547 4333224817852416 398089932156927 534362651099136 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have hk := paidPeriod 3228169428030547 4333224817852416 49761241519615 66795331387392 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  rw [←ea] at ih ⊢
  apply Salida545875.viaExit v ih
  intro hx
  rw [ea] at hx
  rw [eb]
  have h0 := shift_meet (xp ⟨3228169428030547,4333224817852416⟩) 0 (xp ⟨398089932156927,534362651099136⟩) 16 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨398089932156927,534362651099136⟩) 41 ⟨460154840380487,617673396283947⟩ 0 (by decide +kernel) t
  rw [yp_at] at h1
  change _ → Converges (460154840380487+617673396283947*t) at h1
  have h2 := shift_meet ⟨5680923955316,7625597484987⟩ 0 (xp ⟨49761241519615,66795331387392⟩) 38 (by decide +kernel) t
  rw [xp_at] at h2
  change Converges (5680923955316+7625597484987*t) → _ at h2
  have h3 := shift_meet (yp ⟨49761241519615,66795331387392⟩) 37 (xp ⟨28372582863549,38084983750656⟩) 14 (by decide +kernel) t
  rw [yp_at] at h3
  exact h3 (hk (h2 (middle (h1 (hj (h0 hx))))))
#print axioms reduce60

end Entrada545875Between
