import ShadowChargeAlgebra

namespace ShadowChargeChain
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

structure Packet where
  i : Nat
  k : Nat
  l : Nat
  xHit : orbit (X i) k=1
  yHit : orbit (Y i) l=1

def Packet.sx (p : Packet) : Int := score (X p.i) p.k
def Packet.sy (p : Packet) : Int := score (Y p.i) p.l
def Packet.charge (p : Packet) : Int := p.sx-p.sy+4

def total : List Packet → Int
  | [] => 0
  | p::ps => p.charge+total ps

/-- Required base valuation for each source at a common root grade G,
    tracking v=val(arm slope)-score(arm)-G-2N. -/
def Good (G : Nat) (v : Int) : List Packet → Prop
  | [] => True
  | p::ps => 0≤(G:Int)+v+p.sx-2 ∧ Good G (v+p.charge) ps

theorem goodMono {G H : Nat} (h : G≤H) (v : Int) (ps : List Packet)
    (ok : Good G v ps) : Good H v ps := by
  induction ps generalizing v with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨by have := ok.1; omega, ih _ ok.2⟩

theorem enough (v : Int) (ps : List Packet) : ∃ G : Nat, Good G v ps := by
  induction ps generalizing v with
  | nil => exact ⟨0,True.intro⟩
  | cons p ps ih =>
    obtain ⟨G,ok⟩ := ih (v+p.charge)
    let H := G+(2-v-p.sx).toNat
    refine ⟨H,?_,?_⟩
    · have h : (0:Int)≤(H:Int)+v+p.sx-2 := by dsimp [H]; omega
      exact h
    · exact goodMono (by dsimp [H]; omega) _ _ ok

/-- The fixed grade relation is sufficient for a physical affine-coefficient
    Link, with no bound on clocks. -/
theorem linkScore {x y k l a b c d : Nat}
    (hx : orbit x k=1) (hy : orbit y l=1)
    (h : (a:Int)+2*b-score x k=(c:Int)+2*d-score y l) :
    Link x (2^a*3^b) y (2^c*3^d) := by
  have g : l+a+2*(oddCount x k+b)=k+c+2*(oddCount y l+d) := by
    unfold score at h
    omega
  simpa using ShadowChargeAlgebra.linkFromGrade (f:=1) hx hy g

def leafGrade (G : Nat) (v : Int) (p : Packet) : Nat :=
  ((G:Int)+v+p.sx-2).toNat

theorem leafGradeEq {G : Nat} {v : Int} {p : Packet}
    (h : 0≤(G:Int)+v+p.sx-2) :
    (leafGrade G v p : Int)=(G:Int)+v+p.sx-2 := by
  unfold leafGrade
  omega

/-- Constant offsets determine all leaf grades; increasing N by one
    multiplies root by 4 and each leaf by 3. -/
def chainSlope (G N : Nat) (v : Int) (p : Packet) : Nat :=
  2^(leafGrade G v p%2)*3^(leafGrade G v p/2+N)

theorem chainAux (G N : Nat) (v : Int) (ps : List Packet)
    (ok : Good G v ps) (x k a b y l c d : Nat)
    (hx : orbit x k=1) (hy : orbit y l=1)
    (start : (a:Int)+2*b-score x k=(G:Int)+2*N+v)
    (finish : (c:Int)+2*d-score y l=(G:Int)+2*N+v+total ps) :
    Chain y (2^c*3^d) x (2^a*3^b) (ps.map Packet.i) := by
  induction ps generalizing v x k a b with
  | nil =>
    apply Chain.finish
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
    apply Chain.step (e:=chainSlope G N v p) pos
    · rw [E1]
      apply linkScore hx p.xHit
      unfold Packet.sx at G1
      omega
    · rw [E2]
      apply ih (v:=v+p.charge) ok.2 (hx:=p.yHit)
      · exact G2
      · simp only [total] at finish
        omega

/-- Charge equality alone yields an arbitrary-length base route
    through physically convergent given points. No range/admission conclusion. -/
theorem route (p : Packet) (ps : List Packet) (balanced : total ps=p.charge) :
    Route p.i (ps.map Packet.i) := by
  obtain ⟨G,ok⟩ := enough (2-p.sx) ps
  let N := 0
  refine ⟨2^(G+2*N),Nat.pow_pos (by decide),?_⟩
  have h := chainAux G N (2-p.sx) ps ok (X p.i) p.k (G+2*N) 1
              (Y p.i) p.l (G+2*N) 3 p.xHit p.yHit (by unfold Packet.sx; omega)
              (by rw [balanced]; unfold Packet.charge Packet.sx Packet.sy; omega)
  simp only [Nat.pow_one] at h
  change Chain (Y p.i) (27*2^(G+2*N)) (X p.i) (3*2^(G+2*N)) (ps.map Packet.i)
  have ex : (3:Nat)^3=27 := by decide
  rw [← ex, Nat.mul_comm (3^3) (2^(G+2*N)),Nat.mul_comm 3 (2^(G+2*N))]
  exact h
end ShadowChargeChain
