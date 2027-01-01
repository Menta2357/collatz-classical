import ExponentPortfolioCheck
namespace ExponentPortfolioBridge
open ExponentPortfolioCheck Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def U (r : Row) (t : Nat) := r.a + d*t
def L (r : Row) : Prog := ⟨3*r.a-1,3*d⟩
def R (r : Row) : Prog := ⟨27*r.a-1,27*d⟩
def bound (r : Row) (p : Prog) : Prop := p.a≤1830*r.a ∧ p.d≤1830*d
instance (r : Row) (p : Prog) : Decidable (bound r p) := by unfold bound; infer_instance

def oldOK (r : Row) : Prop :=
  bound r (J2 r) ∧
  meet (yp (J1 r)) 13 (xp (J2 r)) 16=true ∧
  meet (yp (J2 r)) 7 (R r) 0=true
instance (r : Row) : Decidable (oldOK r) := by unfold oldOK; infer_instance
def newOK (r : Row) : Prop :=
  bound r (K r) ∧ bound r (JP r) ∧
  meet (yp (J1 r)) 13 (xp (K r)) 18=true ∧
  meet (yp (K r)) 36 (xp (JP r)) 41=true ∧
  meet (yp (JP r)) 14 (R r) 0=true
instance (r : Row) : Decidable (newOK r) := by unfold newOK; infer_instance

def physical (r : Row) : Prop :=
  0<r.a ∧ bound r (J1 r) ∧ meet (L r) 7 (xp (J1 r)) 11=true ∧
  (if r.fresh then newOK r else oldOK r)
instance (r : Row) : Decidable (physical r) := by unfold physical; infer_instance

private theorem price (r : Row) (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (b : bound r p) (pos : 0<r.a) (budget : 11000*U r t≤org) : NewDown org (p.at t) := by
  obtain ⟨ba,bd⟩ := b
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have small : 4096*(2*p.at t+1)<729*(2*org+1) := by
    unfold Prog.at U at *
    rw [←Nat.mul_add] at b0
    omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

private theorem paid (r : Row) (p : Prog) (t org : Nat) (ok : leaf p=true)
    (b : bound r p) (pos : 0<r.a) (budget : 11000*U r t≤org) (get : Get org) : Transfer (p.at t) := by
  have h : Q19Exact.checkLeaf p ∧ Q19Exact.separate p ∧ Q19Exact.neq p 167 ∧
      Q19Exact.neq p 1021 ∧ AvoidGate p.a p.d ∧ AutoRank.high weights522 p.a p.d=1 :=
    of_decide_eq_true ok
  obtain ⟨a,sep,no167,no1021,gate,wt⟩ := h
  exact Q19Exact.payExact (p:=p) (w:=t) a sep (price r p t org wt b pos budget)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get

private theorem core (r : Row) (t org : Nat) (ok : valid r=true) (phys : physical r)
    (budget : 11000*U r t≤org) (get : Get org) :
    Converges (3*U r t-1) → Converges (27*U r t-1) := by
  obtain ⟨pos,bd,mt,rest⟩ := phys
  have hl : (L r).at t=3*U r t-1 := by
    dsimp [L,Prog.at,U]
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  have hr : (R r).at t=27*U r t-1 := by
    dsimp [R,Prog.at,U]
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [←hl,←hr]
  simp only [valid,Bool.and_eq_true] at ok
  have h := ok
  have p1 := paid r (J1 r) t org h.1 bd pos budget get
  have first := shift_meet (L r) 7 (xp (J1 r)) 11 mt t
  rw [xp_at] at first
  cases hcase : r.fresh with
  | false =>
    have h2 : leaf (J2 r)=true := by simpa [hcase] using h.2
    have old : oldOK r := by simpa [hcase] using rest
    obtain ⟨bd2,m2,m3⟩ := old
    have p2 := paid r (J2 r) t org h2 bd2 pos budget get
    have second := shift_meet (yp (J1 r)) 13 (xp (J2 r)) 16 m2 t
    have last := shift_meet (yp (J2 r)) 7 (R r) 0 m3 t
    rw [yp_at,xp_at] at second
    rw [yp_at] at last
    exact fun h => last (p2 (second (p1 (first h))))
  | true =>
    have h2 : (leaf (K r) && leaf (JP r))=true := by simpa [hcase] using h.2
    have ne : newOK r := by simpa [hcase] using rest
    obtain ⟨bd2,bd3,m2,m3,m4⟩ := ne
    simp only [Bool.and_eq_true] at h2
    have hh := h2
    have p2 := paid r (K r) t org hh.1 bd2 pos budget get
    have p3 := paid r (JP r) t org hh.2 bd3 pos budget get
    have second := shift_meet (yp (J1 r)) 13 (xp (K r)) 18 m2 t
    have third := shift_meet (yp (K r)) 36 (xp (JP r)) 41 m3 t
    have last := shift_meet (yp (JP r)) 14 (R r) 0 m4 t
    rw [yp_at,xp_at] at second third
    rw [yp_at] at last
    exact fun h => last (p3 (third (p2 (second (p1 (first h))))))

theorem phys0 : rows0.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys1 : rows1.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys2 : rows2.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys3 : rows3.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys4 : rows4.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys5 : rows5.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys6 : rows6.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys7 : rows7.all (fun r => decide (physical r)) = true := by decide +kernel
theorem phys8 : rows8.all (fun r => decide (physical r)) = true := by decide +kernel
theorem physically_valid : rows.all (fun r => decide (physical r))=true := by
  simp only [rows,List.all_append,phys0,phys1,phys2,phys3,phys4,phys5,phys6,phys7,phys8,Bool.and_true]

theorem bridge (r : Row) (mem : r∈rows) (t org : Nat)
    (budget : 11000*U r t≤org) (get : Get org) :
    Converges (3*U r t-1) → Converges (27*U r t-1) :=
  core r t org (List.all_eq_true.mp rows_ok r mem)
    (of_decide_eq_true (List.all_eq_true.mp physically_valid r mem)) budget get
#print axioms physically_valid
#print axioms bridge
end ExponentPortfolioBridge
