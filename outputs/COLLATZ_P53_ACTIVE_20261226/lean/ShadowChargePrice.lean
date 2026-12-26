import ShadowChargeChain

namespace ShadowChargePrice
open P53Balance TerrasClock CollatzCharacterBridge.CoberturaInverted ShadowChargeChain
set_option maxHeartbeats 1500000

def cost (G : Nat) (v : Int) : List Packet → Nat
  | [] => 0
  | p::ps => 4096*AutoRank.wt weights522 p.i*chainSlope G 0 v p+cost G (v+p.charge) ps

theorem slopeMul (G N : Nat) (v : Int) (p : Packet) :
    chainSlope G N v p=chainSlope G 0 v p*3^N := by
  unfold chainSlope
  rw [Nat.add_zero,Nat.pow_add,Nat.mul_assoc]

inductive PricedChain (org rootSlope y dy : Nat) : Nat → Nat → List Nat → Prop where
  | finish {x dx} (join : Link x dx y dy) : PricedChain org rootSlope y dy x dx []
  | step {x dx j e rest} (pos : 0<e) (base : NewDown org j)
      (price : 4096*AutoRank.wt weights522 j*e < 729*AutoRank.wt weights522 org*rootSlope)
      (first : Link x dx (X j) (3*e))
      (tail : PricedChain org rootSlope y dy (Y j) (27*e) rest) :
      PricedChain org rootSlope y dy x dx (j::rest)

theorem chainAuxPriced (org rootSlope G N : Nat) (v : Int) (ps : List Packet)
    (ok : Good G v ps)
    (basePrice : ∀ p ∈ ps, NewDown org p.i)
    (budget : cost G v ps * 3^N < 729*AutoRank.wt weights522 org*rootSlope)
    (x k a b y l c d : Nat)
    (hx : orbit x k=1) (hy : orbit y l=1)
    (start : (a:Int)+2*b-score x k=(G:Int)+2*N+v)
    (finish : (c:Int)+2*d-score y l=(G:Int)+2*N+v+total ps) :
    PricedChain org rootSlope y (2^c*3^d) x (2^a*3^b) (ps.map Packet.i) := by
  induction ps generalizing v x k a b with
  | nil =>
    apply PricedChain.finish
    apply linkScore hx hy
    simp [total] at finish
    omega
  | cons p ps ih =>
    have H := leafGradeEq ok.1
    let e := leafGrade G v p
    have H0 : (e:Int)=(G:Int)+v+p.sx-2 := H
    have G1 : (e%2:Int)+2*(e/2+N+1)-p.sx=(G:Int)+2*N+v := by omega
    have G2 : (e%2:Int)+2*(e/2+N+3)-p.sy=(G:Int)+2*N+(v+p.charge) := by
      unfold Packet.charge
      omega
    have E1 : 3*chainSlope G N v p = 2^(e%2)*3^(e/2+N+1) := by
      unfold chainSlope e
      rw [Nat.pow_succ]
      ac_rfl
    have E2 : 27*chainSlope G N v p = 2^(e%2)*3^(e/2+N+3) := by
      unfold chainSlope e
      simp only [Nat.pow_add]
      rw [show (3:Nat)^3=27 by decide]
      ac_rfl
    have pos : 0<chainSlope G N v p := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have Hcost := budget
    simp only [cost, Nat.add_mul] at Hcost
    have head : 4096*AutoRank.wt weights522 p.i*chainSlope G N v p < 729*AutoRank.wt weights522 org*rootSlope := by
      rw [slopeMul, ← Nat.mul_assoc]
      omega
    have tail : cost G (v+p.charge) ps*3^N < 729*AutoRank.wt weights522 org*rootSlope := by omega
    apply PricedChain.step (e:=chainSlope G N v p) pos (basePrice p (by simp)) head
    · rw [E1]
      apply linkScore hx p.xHit
      unfold Packet.sx at G1
      omega
    · rw [E2]
      apply ih (v:=v+p.charge) ok.2 (fun p hp => basePrice p (List.mem_cons_of_mem _ hp)) tail (hx:=p.yHit)
      · exact G2
      · simp only [total] at finish
        omega


def PricedRoute (a : Nat) (js : List Nat) : Prop :=
  ∃ D, 0<D ∧ PricedChain a D (Y a) (27*D) (X a) (3*D) js

/-- Sufficient balance also gives all sources strict rank at the base and
    strict relative slope, under explicit paid-source base hypotheses. -/
theorem pricedRoute (p : Packet) (ps : List Packet) (balanced : total ps=p.charge)
    (base : ∀ j ∈ ps, NewDown p.i j.i) : PricedRoute p.i (ps.map Packet.i) := by
  obtain ⟨G,ok⟩ := enough (2-p.sx) ps
  have P : 0<729*AutoRank.wt weights522 p.i*2^G :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by have h : 1 ≤ AutoRank.wt weights522 p.i := AutoRank.baseBound _ _; omega)) (Nat.pow_pos (by decide))
  obtain ⟨N,B⟩ := ShadowChargeAlgebra.arbitrarilySmall (cost G (2-p.sx) ps) _ P
  let rootSlope := 2^(G+2*N)
  have ex : rootSlope=2^G*4^N := by
    unfold rootSlope
    rw [Nat.pow_add,Nat.pow_mul]
  have budget : cost G (2-p.sx) ps*3^N<729*AutoRank.wt weights522 p.i*rootSlope := by
    rw [ex,← Nat.mul_assoc]
    exact B
  refine ⟨rootSlope,Nat.pow_pos (by decide),?_⟩
  have h := chainAuxPriced p.i rootSlope G N (2-p.sx) ps ok base budget
            (X p.i) p.k (G+2*N) 1 (Y p.i) p.l (G+2*N) 3 p.xHit p.yHit
            (by unfold Packet.sx; omega)
            (by rw [balanced]; unfold Packet.charge Packet.sx Packet.sy; omega)
  simp only [Nat.pow_one] at h
  change PricedChain p.i rootSlope (Y p.i) (27*2^(G+2*N)) (X p.i) (3*2^(G+2*N)) (ps.map Packet.i)
  have eq : (3:Nat)^3=27 := by decide
  rw [← eq, Nat.mul_comm (3^3) (2^(G+2*N)),Nat.mul_comm 3 (2^(G+2*N))]
  exact h
end ShadowChargePrice
