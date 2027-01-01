import R370RationalTailPath
namespace R370AffineCertificate
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RationalTailPath
open TerrasClock (orbit)
open K2Delayed (affine slope)

structure A where
  base : Nat
  step : Nat
  deriving DecidableEq, Repr

def eval (a : A) (v : Nat) : Nat := a.base+a.step*v
def ax (a : A) : A := ⟨3*a.base+2,3*a.step⟩
def ay (a : A) : A := ⟨27*a.base+20,27*a.step⟩

theorem eval_ax (a : A) (v : Nat) : eval (ax a) v=X (eval a v) := by
  unfold eval ax X
  ring

theorem eval_ay (a : A) (v : Nat) : eval (ay a) v=Y (eval a v) := by
  unfold eval ay Y
  ring

inductive Cert where
  | physical (a b : A) (s t : Nat)
  | lowerXY (k : A)
  | lowerYX (k : A)
  deriving Repr

def src : Cert → A
  | .physical a _ _ _ => a
  | .lowerXY k => ax k
  | .lowerYX k => ay k

def dst : Cert → A
  | .physical _ b _ _ => b
  | .lowerXY k => ay k
  | .lowerYX k => ax k

def goodEdge (i : A) : Cert → Prop
  | .physical a b s t =>
      a.step%2^s=0 ∧ b.step%2^t=0 ∧
      orbit a.base s=orbit b.base t ∧ slope a.base a.step s=slope b.base b.step t
  | .lowerXY k => k.base<i.base ∧ k.step≤i.step
  | .lowerYX k => k.base<i.base ∧ k.step≤i.step

instance goodEdgeDecidable (i : A) (e : Cert) : Decidable (goodEdge i e) := by
  cases e <;> unfold goodEdge <;> infer_instance

theorem eval_lower (i k : A) (v : Nat) (h : k.base<i.base ∧ k.step≤i.step) :
    eval k v<eval i v := by
  unfold eval
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right v h.2)

theorem edge_sound (i : A) (e : Cert) (v : Nat) (h : goodEdge i e) :
    Edge (eval i v) (eval (src e) v) (eval (dst e) v) := by
  cases e with
  | physical a b s t =>
    change Edge (eval i v) (eval a v) (eval b v)
    rcases h with ⟨ha,hb,he,hs⟩
    apply Edge.physical
    refine ⟨s,t,?_⟩
    unfold eval
    rw [affine _ _ _ _ ha,affine _ _ _ _ hb,he,hs]
  | lowerXY k =>
    change Edge (eval i v) (eval (ax k) v) (eval (ay k) v)
    rw [eval_ax,eval_ay]
    exact .lowerXY (eval_lower i k v h)
  | lowerYX k =>
    change Edge (eval i v) (eval (ay k) v) (eval (ax k) v)
    rw [eval_ax,eval_ay]
    exact .lowerYX (eval_lower i k v h)

def goodWalk (i a b : A) : List Cert → Prop
  | [] => a=b
  | e::es => a=src e ∧ goodEdge i e ∧ goodWalk i (dst e) b es

instance goodWalkDecidable (i a b : A) (es : List Cert) : Decidable (goodWalk i a b es) := by
  induction es generalizing a with
  | nil => unfold goodWalk; infer_instance
  | cons e es ih =>
    unfold goodWalk
    letI := ih (dst e)
    infer_instance

theorem walk_sound (i a b : A) (es : List Cert) (v : Nat) (h : goodWalk i a b es) :
    Walk (eval i v) (eval a v) (eval b v) := by
  induction es generalizing a with
  | nil =>
    change a=b at h
    subst a
    exact .nil _
  | cons e es ih =>
    rcases h with ⟨ha,he,hw⟩
    rw [ha]
    exact .cons (edge_sound i e v he) (ih (dst e) hw)

structure Row where
  idx : A
  edges : List Cert
  deriving Repr

def goodRow (r : Row) : Prop := goodWalk r.idx (ax r.idx) (ay r.idx) r.edges
instance goodRowDecidable (r : Row) : Decidable (goodRow r) := by
  unfold goodRow
  infer_instance

theorem row_excludes (r : Row) (v : Nat) (h : goodRow r) (ih : ∀ j<eval r.idx v,¬Hard j) :
    ¬Hard (eval r.idx v) := by
  apply walk_excludes_least _ ih
  have hw := walk_sound r.idx (ax r.idx) (ay r.idx) r.edges v h
  rw [eval_ax,eval_ay] at hw
  exact hw

def goodBank : List Row → Prop
  | [] => True
  | r::rs => goodRow r ∧ goodBank rs
instance goodBankDecidable (rs : List Row) : Decidable (goodBank rs) := by
  induction rs with
  | nil => unfold goodBank; infer_instance
  | cons r rs ih =>
    unfold goodBank
    letI := ih
    infer_instance

theorem row_of_bank (r : Row) (rs : List Row) (mem : r∈rs) (h : goodBank rs) : goodRow r := by
  induction rs with
  | nil => simp at mem
  | cons a rs ih =>
    rcases h with ⟨ha,hs⟩
    rcases List.mem_cons.mp mem with e|m
    · subst r
      exact ha
    · exact ih m hs

theorem bank_excludes (r : Row) (rs : List Row) (mem : r∈rs) (h : goodBank rs)
    (v : Nat) (ih : ∀ j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) :=
  row_excludes r v (row_of_bank r rs mem h) ih

end R370AffineCertificate
