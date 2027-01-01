import P28N19
import P28N21
import CollatzResidualBase0Rank0P53SevenE199

namespace P28Joint
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P28N19 (Allowed IH Cut)
open CollatzResidualBase0Rank0P53SevenE199 (Remaining0 sources)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def origin (k : Nat) := P28N19.j (P28N19.param k)
def first (k : Nat) := P28N19.v (P28N19.param k)

/-- Both recursive requests are charged to the original 19-source.
    The later 21-source is a proved intermediate, never a recursive request. -/
def frozen : Four.Row := ⟨125725136747920421460999702454947064454061,
  125725136747920421460999702454947161309184,
  8621666959624149980193489071536380487453,
  8621666959624149980193489071536387129344⟩

def rows := P28N19.row :: frozen :: RankSeven.rows

theorem size : rows.length = 219 := by simp only [rows,List.length_cons,RankSeven.count]

theorem checked : rows.all (AutoRank.check RankSeven.weights) = true := by
  simp only [rows,List.all_cons,P28N19.valid,RankSeven.checked]
  decide +kernel

theorem wellFounded : WellFounded (AutoRank.Edge rows) :=
  AutoRank.wellFounded checked

theorem noCycle (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i

theorem firstEdge (k : Nat) : AutoRank.Edge rows (first k) (origin k) :=
  ⟨P28N19.row,by simp [rows],P28N19.param k,rfl,rfl⟩

theorem secondEdge (k : Nat) (hk : 0 < k) :
    AutoRank.Edge rows (P28N21.v k) (origin k) := by
  have e := (P28N19.original k hk).1
  refine ⟨frozen,by simp [rows],k-1,?_,?_⟩
  · change P28N21.v k = 8621666959624149980193489071536380487453 +
      8621666959624149980193489071536387129344*(k-1)
    unfold P28N21.v
    omega
  · unfold origin
    rw [e]
    simp only [frozen,Nat.reducePow,Nat.reduceMul]
    omega

theorem bothDown (k : Nat) (hk : 0 < k) :
    4096 * RankSeven.rank (first k) < 729 * RankSeven.rank (origin k) ∧
    4096 * RankSeven.rank (P28N21.v k) < 729 * RankSeven.rank (origin k) :=
  ⟨AutoRank.contraction checked (firstEdge k),AutoRank.contraction checked (secondEdge k hk)⟩

theorem join (k : Nat) (hk : 0 < k) : Y (origin k) = X (P28N21.j k) := by
  unfold origin
  rw [(P28N19.original k hk).1]
  unfold Y X P28N21.j
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem phases (k : Nat) (hk : 0 < k) :
    origin k % 2048 = 941 ∧ P28N21.j k % 2048 = 283 ∧
    first k % 2048 = 49 ∧ P28N21.v k % 2048 = 1821 := by
  have p := P28N19.phases (P28N19.param k)
  exact ⟨p.1,P28N21.jphase k hk,p.2.1,P28N21.phase k hk⟩

theorem paySecond (k : Nat) (hk : 0 < k) (ih : IH (origin k)) :
    Transfer (P28N21.v k) := by
  by_cases direct : Base0Direct27.Direct (P28N21.v k)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (P28N21.v k)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu := P53Three.uOfSafe (P28N21.safe k hk) direct fav
  have ph := P28N21.phase k hk
  apply ih _ _ (bothDown k hk).2
  exact ⟨hu, by unfold PhaseSeven.Off; omega, by omega, by omega⟩

theorem chain (k : Nat) (hk : 0 < k) (ih : IH (origin k)) :
    Converges (X (origin k)) → Converges (Y (P28N21.j k)) := by
  intro hx
  have hy : Converges (Y (origin k)) := P28N19.fromIH _ ih hx
  rw [join k hk] at hy
  exact P28N21.transport k hk (paySecond k hk ih) hy

theorem block (k : Nat) (hk : 0 < k) (ih : IH (origin k)) :
    Converges (3^19*P28N19.d k-1) → Converges (3^22*P28N19.d k-1) := by
  have left := P53Three.pathConv (P28N19.in19 (P28N19.param k))
  rw [(P28N19.original k hk).2.2,← Nat.mul_assoc] at left
  intro hx
  exact (P53Three.pathConv (P28N21.rightBook k hk)).mpr
    (chain k hk ih (left.mp hx))

theorem fromCut (ext : Cut) (k : Nat) (hk : 0 < k) :
    Converges (3^19*P28N19.d k-1) → Converges (3^22*P28N19.d k-1) :=
  block k hk (fun i hi _ => ext i hi)

/-- An application only. No restoration or use of the convergence equivalence. -/
theorem fromResidual (rem : Remaining0) (k : Nat) (hk : 0 < k) :
    Converges (3^19*P28N19.d k-1) → Converges (3^22*P28N19.d k-1) :=
  fromCut (P28N19.restrict (sources rem)) k hk

end P28Joint
