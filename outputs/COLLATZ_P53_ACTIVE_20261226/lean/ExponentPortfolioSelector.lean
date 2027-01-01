import ExponentPortfolioBridge
namespace ExponentPortfolioSelector
open ExponentPortfolioCheck ExponentPortfolioBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def residual : List Nat := [7,10,16,21,25,34,43,48,52,61,70,75,79]
def Good (k : Nat) : Prop := k%81 ∉ residual
instance (k : Nat) : Decidable (Good k) := by unfold Good; infer_instance

private theorem coverage : ∀ k : Fin 81,
    rows.any (fun r => decide (r.k=k.val)) = decide (k.val ∉ residual) := by decide +kernel

theorem rowLookup (k : Nat) (h : Good k) :
    ∃ r ∈ rows, r.k=k%81 := by
  let v : Fin 81 := ⟨k%81,Nat.mod_lt _ (by decide)⟩
  have q := coverage v
  have b : rows.any (fun r => decide (r.k=v.val)) = true := by
    rw [q]
    exact decide_eq_true h
  obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp b
  exact ⟨r,mem,of_decide_eq_true eq⟩

def shape (r : Row) : Prop :=
  r.a%2^27=0 ∧ r.a<d ∧
  ∀ v : Fin 243, ((2^27*v.val)*4^r.k)%243=206 → v.val=r.a/2^27
instance (r : Row) : Decidable (shape r) := by unfold shape; infer_instance

theorem shape0 : rows0.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape1 : rows1.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape2 : rows2.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape3 : rows3.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape4 : rows4.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape5 : rows5.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape6 : rows6.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape7 : rows7.all (fun r => decide (shape r))=true := by decide +kernel
theorem shape8 : rows8.all (fun r => decide (shape r))=true := by decide +kernel
theorem shapes : rows.all (fun r => decide (shape r))=true := by
  simp only [rows,List.all_append,shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,Bool.and_true]

private theorem period (k : Nat) : 4^k%243=4^(k%81)%243 := by
  have h : (4^81)^(k/81)%243=1 := by
    rw [Nat.pow_mod,show 4^81%243=1 by decide,Nat.one_pow]
  calc
    4^k%243 = (4^(k%81)*(4^81)^(k/81))%243 := by
      rw [←Nat.pow_mul,←Nat.pow_add,Nat.mod_add_div]
    _ = 4^(k%81)%243 := by rw [Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod]

theorem realize {k u : Nat} (good : Good k) (dy : 2^27∣u)
    (cong : (u*4^k)%243=206) : ∃ r ∈ rows, ∃ t : Nat, u=U r t := by
  obtain ⟨r,mem,rk⟩ := rowLookup k good
  have hs : shape r := of_decide_eq_true (List.all_eq_true.mp shapes r mem)
  obtain ⟨ha,_,uniq⟩ := hs
  obtain ⟨n,un⟩ := dy
  have hk : 4^r.k%243=4^k%243 := by rw [rk,period k]
  have hn : (2^27*(n%243))%243=(2^27*n)%243 := by
    rw [Nat.mul_mod (2^27) (n%243) 243,Nat.mod_mod,←Nat.mul_mod]
  have red : ((2^27*(n%243))*4^r.k)%243=206 := by
    calc
      _ = ((2^27*(n%243))%243*(4^r.k%243))%243 := Nat.mul_mod _ _ _
      _ = ((u%243)*(4^k%243))%243 := by rw [hn,hk,←un]
      _ = (u*4^k)%243 := (Nat.mul_mod _ _ _).symm
      _ = 206 := cong
  let v : Fin 243 := ⟨n%243,Nat.mod_lt _ (by decide)⟩
  have hv : n%243=r.a/2^27 := uniq v red
  refine ⟨r,mem,n/243,?_⟩
  have h1 := Nat.mod_add_div r.a (2^27)
  have h2 := Nat.mod_add_div n 243
  unfold U d
  omega

theorem selector (k u org : Nat) (good : Good k) (dy : 2^27∣u)
    (cong : (u*4^k)%243=206) (budget : 11000*u≤org) (get : Get org) :
    Converges (3*u-1) → Converges (27*u-1) := by
  obtain ⟨r,mem,t,e⟩ := realize good dy cong
  rw [e] at budget ⊢
  exact bridge r mem t org budget get

#print axioms coverage
#print axioms shapes
#print axioms realize
#print axioms selector
end ExponentPortfolioSelector
