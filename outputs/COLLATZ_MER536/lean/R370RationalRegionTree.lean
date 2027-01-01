import R370AffineCertificate
namespace R370RationalRegionTree
open R370AffineCertificate R370RationalTailPath R370GlobalLeastHard
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 1500000

def nAff (d r p : Nat) : A := ⟨d-1+d*r,d*p⟩
def price (a b : Nat) (n : A) : A := ⟨(a*(n.base+1)+(b-1))/b,a*n.step/b⟩
theorem eval_price_le (a b : Nat) (hbpos : 0<b) (n : A) (v i : Nat)
    (bound : a*(eval n v+1)≤b*i) : eval (price a b n) v≤i := by
  have hb := Nat.mul_div_le (a*(n.base+1)+(b-1)) b
  have hs := Nat.mul_div_le (a*n.step) b
  have hm := Nat.mul_le_mul_right v hs
  have ee : b*eval (price a b n) v≤a*(eval n v+1)+(b-1) := by
    unfold eval price
    calc
      _ = b*((a*(n.base+1)+(b-1))/b)+(b*(a*n.step/b))*v := by ring
      _ ≤ (a*(n.base+1)+(b-1))+(a*n.step)*v := Nat.add_le_add hb hm
      _ = _ := by ring
  have hl : b*eval (price a b n) v<b*(i+1) := by
    calc
      _ ≤ a*(eval n v+1)+(b-1) := ee
      _ ≤ b*i+(b-1) := Nat.add_le_add_right bound _
      _ < b*(i+1) := by rw [Nat.mul_add];omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hl)
structure HRow where
  w : A
  edges : List Cert
  deriving Repr

def goodRow (A B D r p : Nat) (a : HRow) : Prop :=
  0<a.w.base ∧ a.w.base<(nAff D r p).base ∧ a.w.step≤(nAff D r p).step ∧
  goodWalk (price A B (nAff D r p)) (nAff D r p) a.w a.edges

instance goodRowDecidable (A B D r p : Nat) (a : HRow) : Decidable (goodRow A B D r p a) := by
  unfold goodRow
  infer_instance

theorem row_paid (A B D r p v i : Nat) (hbpos : 0<B) (a : HRow) (h : goodRow A B D r p a)
  (ih : ∀j<i,¬Hard j) (bound : A*(eval (nAff D r p) v+1)≤B*i)
  (small : ∀m<eval (nAff D r p) v,0<m→Converges m) :
  Converges (eval (nAff D r p) v) := by
  rcases h with ⟨hp,hb,hs,hw⟩
  have pq : ∀j<eval (price A B (nAff D r p)) v,¬Hard j := by
    intro j hj
    exact ih _ (lt_of_lt_of_le hj (eval_price_le A B hbpos _ _ _ bound))
  have joined := walk_joined pq (walk_sound _ _ _ a.edges v hw)
  have sw : eval a.w v<eval (nAff D r p) v := eval_lower _ _ v ⟨hb,hs⟩
  have wp : 0<eval a.w v := by unfold eval;omega
  obtain ⟨s,t,e⟩ := joined
  apply (converges_shift _ s).mp
  rw [e]
  exact (converges_shift _ t).mpr (small _ sw wp)

inductive Tree where
  | leaf (a : HRow)
  | binary (a b : Tree)
  | ternary (a b c : Tree)
  deriving Repr

def good (A B D r p : Nat) : Tree→Prop
  | .leaf a => goodRow A B D r p a
  | .binary a b => good A B D r (2*p) a ∧ good A B D (r+p) (2*p) b
  | .ternary a b c => good A B D r (3*p) a ∧ good A B D (r+p) (3*p) b ∧ good A B D (r+2*p) (3*p) c

def goodDec (A B D r p : Nat) (t : Tree) : Decidable (good A B D r p t) :=
  match t with
  | .leaf a => goodRowDecidable A B D r p a
  | .binary a b =>
    letI := goodDec A B D r (2*p) a
    letI := goodDec A B D (r+p) (2*p) b
    inferInstanceAs (Decidable (good A B D r (2*p) a ∧ good A B D (r+p) (2*p) b))
  | .ternary a b c =>
    letI := goodDec A B D r (3*p) a
    letI := goodDec A B D (r+p) (3*p) b
    letI := goodDec A B D (r+2*p) (3*p) c
    inferInstanceAs (Decidable (good A B D r (3*p) a ∧ good A B D (r+p) (3*p) b ∧ good A B D (r+2*p) (3*p) c))

instance goodDecidable (A B D r p : Nat) (t : Tree) : Decidable (good A B D r p t) := goodDec A B D r p t

theorem n_eval (D r p v : Nat) : eval (nAff D r p) v=D-1+D*(r+p*v) := by
  unfold eval nAff
  ring

theorem tree_paid (A B D : Nat) (hbpos : 0<B) (t : Tree) (r p v i : Nat) (h : good A B D r p t)
  (ih : ∀j<i,¬Hard j) (bound : A*(D-1+D*(r+p*v)+1)≤B*i)
  (small : ∀m<D-1+D*(r+p*v),0<m→Converges m) :
  Converges (D-1+D*(r+p*v)) := by
  induction t generalizing r p v with
  | leaf a =>
    rw [←n_eval] at bound small ⊢
    exact row_paid A B D r p v i hbpos a h ih bound small
  | binary a b ia ib =>
    rcases h with ⟨ha,hb⟩
    have vd : v=v%2+2*(v/2) := (Nat.mod_add_div v 2).symm
    by_cases hz : v%2=0
    · have eq : r+p*v=r+2*p*(v/2) := by
        conv_lhs => rw [vd,hz]
        ring
      rw [eq] at bound small ⊢
      exact ia r (2*p) (v/2) ha bound small
    · have ho : v%2=1 := by omega
      have eq : r+p*v=r+p+2*p*(v/2) := by
        conv_lhs => rw [vd,ho]
        ring
      rw [eq] at bound small ⊢
      exact ib (r+p) (2*p) (v/2) hb bound small
  | ternary a b c ia ib ic =>
    rcases h with ⟨ha,hb,hc⟩
    have vd : v=v%3+3*(v/3) := (Nat.mod_add_div v 3).symm
    by_cases hz : v%3=0
    · have eq : r+p*v=r+3*p*(v/3) := by
        conv_lhs => rw [vd,hz]
        ring
      rw [eq] at bound small ⊢
      exact ia r (3*p) (v/3) ha bound small
    · by_cases ho : v%3=1
      · have eq : r+p*v=r+p+3*p*(v/3) := by
          conv_lhs => rw [vd,ho]
          ring
        rw [eq] at bound small ⊢
        exact ib (r+p) (3*p) (v/3) hb bound small
      · have ht : v%3=2 := by omega
        have eq : r+p*v=r+2*p+3*p*(v/3) := by
          conv_lhs => rw [vd,ht]
          ring
        rw [eq] at bound small ⊢
        exact ic (r+2*p) (3*p) (v/3) hc bound small
#print axioms tree_paid
end R370RationalRegionTree
