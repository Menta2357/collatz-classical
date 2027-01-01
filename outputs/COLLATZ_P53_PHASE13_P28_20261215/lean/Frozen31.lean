import Phase13
import P28BlockBooks

namespace Frozen31
open CollatzCharacterBridge.CoberturaInverted
open P28BlockBooks (v23 v27)
open P28Joint (origin first)
open Phase13 (rank rows IH)

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem originEq (k : Nat) (hk : 0 < k) :
    origin k = 125725136747920421460999702454947064454061 +
      125725136747920421460999702454947161309184 * (k-1) := by
  unfold origin
  rw [(P28N19.original k hk).1]
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem edges (k : Nat) (hk : 0 < k) :
    AutoRank.Edge rows (first k) (origin k) ∧
    AutoRank.Edge rows (P28N21.v k) (origin k) ∧
    AutoRank.Edge rows (v23 k) (origin k) ∧
    AutoRank.Edge rows (v27 k) (origin k) := by
  refine ⟨Phase13.priorEdge (P28Joint.firstEdge k),
    Phase13.priorEdge (P28Joint.secondEdge k hk),?_,?_⟩
  · rw [originEq k hk]
    exact Phase13.longEdge (r:=Phase13.longRows[0])
      (List.mem_of_getElem? (i:=0) rfl) (k-1)
  · rw [originEq k hk]
    exact Phase13.longEdge (r:=Phase13.longRows[1])
      (List.mem_of_getElem? (i:=1) rfl) (k-1)

theorem fourDown (k : Nat) (hk : 0 < k) :
    4096 * rank (first k) < 729 * rank (origin k) ∧
    4096 * rank (P28N21.v k) < 729 * rank (origin k) ∧
    4096 * rank (v23 k) < 729 * rank (origin k) ∧
    4096 * rank (v27 k) < 729 * rank (origin k) := by
  obtain ⟨a,b,c,d⟩ := edges k hk
  exact ⟨Phase13.contraction a,Phase13.contraction b,Phase13.contraction c,Phase13.contraction d⟩

theorem useSource {i a : Nat} (ih : IH a) (hs : P53Three.Safe i)
    (ph : i%2048=49 ∨ i%2048=1821 ∨ i%2048=159 ∨ i%2048=43)
    (e : AutoRank.Edge rows i a) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu := P53Three.uOfSafe hs direct fav
  exact ih i ⟨⟨hu, by unfold PhaseSeven.Off; omega, by omega, by omega⟩,
    by omega⟩ (Phase13.contraction e)

theorem fourSources (k : Nat) (hk : 0 < k) (ih : IH (origin k)) :
    Transfer (first k) ∧ Transfer (P28N21.v k) ∧
    Transfer (v23 k) ∧ Transfer (v27 k) := by
  obtain ⟨e19,e21,e23,e27⟩ := edges k hk
  refine ⟨useSource ih (P28N19.safe (P28N19.param k))
      (Or.inl (P28N19.phases (P28N19.param k)).2.1) e19,
    useSource ih (P28N21.safe k hk) (Or.inr (Or.inl (P28N21.phase k hk))) e21,?_,?_⟩
  · apply useSource ih _ _ e23
    · exact P53Three.affineSafe 48442178143512370807781249982185205043359
        48442178143512370807781249982185242361856 (k-1) (by unfold P53Three.AffineSafe; decide)
    · unfold v23
      omega
  · apply useSource ih _ _ e27
    · exact P53Three.affineSafe 5040368888782875344934003960956932374571
        5040368888782875344934003960956936257536 (k-1) (by unfold P53Three.AffineSafe; decide)
    · unfold v27
      omega

end Frozen31
