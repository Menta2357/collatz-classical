import K16Rest28Q19GapSixSmallUnion
import GapSixNeighborSuffix
namespace GapSixNeighborLocal
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open NexoGapSixNeighbor (Trail DP)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem iterEq (k n : Nat) : NexoGapSixNeighbor.iter k n = orbit n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [NexoGapSixNeighbor.iter,ih,show k+1=1+k by omega,orbit_add]
    apply congrArg (fun x => orbit x k)
    change NexoGapSixNeighbor.F n = shortcut n
    unfold NexoGapSixNeighbor.F shortcut
    split <;> (try split) <;> omega

theorem cv (n : Nat) : NexoGapSixNeighbor.C n ↔ Converges n := by
  unfold NexoGapSixNeighbor.C Converges
  simp only [iterEq]

theorem adapt (j : Nat) (p : Transfer j) : NexoGapSixNeighbor.P j :=
  fun h => (cv _).mpr (p ((cv _).mp h))

def Guard (s : Nat) := ∃ a b c e d : Nat,
    Trail s a ∧ s%27=26 ∧ d%8=0 ∧
    32*b=27*a+49 ∧ 32*c=27*b+76 ∧ 32*e=27*c+76 ∧ 32*(48*d+2)=27*e+49 ∧
    a%32=29 ∧ b%32=28 ∧ c%32=28 ∧ e%32=29

def j : Prog := ⟨4335737869,97844723712⟩
def u : Prog := ⟨1284663061,28991029248⟩

private theorem price (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (small : 4096*(2*p.at t+1)<729*(2*org+1)) : NewDown org (p.at t) := by
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bound := AutoRank.upper weights522 p.a p.d t
  rw [w] at bound
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bound
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi)
    (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

theorem bridge (s org : Nat) (g : Guard s) (ho : 174*s ≤ org) (get : Get org) :
    Converges (s-6) → Converges s := by
  obtain ⟨a,b,c,e,d,tr,hs,hd,h1,h2,h3,h4,ra,rb,rc,re⟩ := g
  obtain ⟨t,dt,_,_,lift⟩ := NexoGapSixNeighbor.arbitrary_prefix s a b c e d org
    tr hs hd h1 h2 h3 h4 ra rb rc re ho
  have hb : 15000*DP t ≤ org := by
    have h := NexoGapSixNeighbor.suffix_budget a d
      (by rw [dt];exact NexoGapSixNeighbor.dp_pos t) (NexoGapSixNeighbor.suffix_eq a b c e d h1 h2 h3 h4)
    rw [←dt]
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left 174 (NexoGapSixNeighbor.trail_le tr)) ho)
  clear h1 h2 h3 h4 ra rb rc re tr hs hd dt ho
  unfold DP at hb
  have hj := Q19Exact.payExact (p:=j) (w:=t) (by decide +kernel) (by decide +kernel)
    (price j t org (by decide +kernel) (by dsimp [j,Prog.at];omega))
    (by dsimp [j,Prog.at];omega) (by decide +kernel) get
  have hk := Q19Exact.payExact (p:=u) (w:=t) (by decide +kernel) (by decide +kernel)
    (price u t org (by decide +kernel) (by dsimp [u,Prog.at];omega))
    (by dsimp [u,Prog.at];omega) (by decide +kernel) get
  exact fun h => (cv _).mp (lift (adapt _ hj) (adapt _ hk) ((cv _).mpr h))


#print axioms bridge
end GapSixNeighborLocal
