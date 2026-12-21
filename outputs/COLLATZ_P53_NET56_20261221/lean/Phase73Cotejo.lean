import Phase73Extreme
namespace Phase73Cotejo
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live NewDown weights522)
open Phase73Extreme
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def masks : List (Nat × Nat) := [(32,3),(256,199),(2048,7),(2048,13),(2048,21),(2048,25),(2048,1),(2048,27),(2048,31),(2048,33),(2048,37),(2048,39),(2048,677),(2048,29),(2048,217),(2048,1557),(2048,43),(2048,49),(2048,55),(2048,57),(2048,69),(2048,1137),(2048,51),(2048,1569),(2048,2041),(2048,555),(2048,1239),(2048,405),(2048,829),(2048,73),(2048,341),(2048,1075)]
def MaskOK (b s : Nat) : Bool :=
  masks.all (fun p => decide (b%Nat.gcd s p.1 ≠ p.2%Nat.gcd s p.1))
private theorem avoid {b s t m r : Nat} (ok : MaskOK b s = true)
    (mem : (m,r) ∈ masks) : (b+s*t)%m ≠ r := by
  have hh := List.all_eq_true.mp ok (m,r) mem
  exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)

private theorem give (rest : Exterior) {j : Nat} (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : Live j := by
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
  refine rest j live (fun h => n 2048 1137 (by decide) (Dual51.addedPhase h))
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_ (n 2048 73 (by decide))
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h

private theorem leaf (rest : Exterior) (b s t : Nat)
    (f : P53Flex.AffineFlex b s) (h : MaskOK b s = true) : Transfer (b+s*t) :=
  give rest (P53Flex.affineFlex b s t f) (fun _ _ mem => avoid h mem)

private theorem block0 (rest : Exterior) (t : Nat) : Transfer (73+16384*t) :=
  route_0 t
    (leaf rest 1777 393216 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 14221 3145728 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 95997 21233664 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 42631 9437184 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 10653 2359296 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1771 393216 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 21261 4718592 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 21255 4718592 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))

private theorem block1 (rest : Exterior) (t : Nat) : Transfer (2121+4096*t) :=
  route_1 t
    (leaf rest 114661 221184 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 14331 27648 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 203749 393216 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 5371 10368 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 85945 165888 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 3259435 6291456 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 4889145 9437184 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1222267 2359296 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 407419 786432 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1629625 3145728 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 2749881 5308416 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 4124821 7962624 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 458311 884736 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))

private theorem block2 (rest : Exterior) (t : Nat) : Transfer (4169+8192*t) :=
  route_2 t
    (leaf rest 781 1536 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 2702041 5308416 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 12159187 23887872 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1139923 2239488 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1200903 2359296 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))

private theorem block3 (rest : Exterior) (t : Nat) : Transfer (8265+16384*t) :=
  route_3 t
    (leaf rest 198385 393216 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1587085 3145728 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 14283771 28311552 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 3174169 6291456 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 4761223 9437184 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1190301 2359296 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 1587067 3145728 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 148785 294912 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 7141713 14155776 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 16068855 31850496 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))
    (leaf rest 892711 1769472 t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel))

theorem phase73_all (rest : Exterior) (a : Nat) (ha : a%2048=73) : Transfer a := by
  let s := a/2048
  by_cases h0 : s%8=0
  · have eq : a=73+16384*(s/8) := by dsimp [s] at *; omega
    rw [eq]
    exact block0 rest (s/8)
  by_cases h1 : s%2=1
  · have eq : a=2121+4096*(s/2) := by dsimp [s] at *; omega
    rw [eq]
    exact block1 rest (s/2)
  by_cases h2 : s%4=2
  · have eq : a=4169+8192*(s/4) := by dsimp [s] at *; omega
    rw [eq]
    exact block2 rest (s/4)
  have eq : a=8265+16384*(s/8) := by dsimp [s] at *; omega
  rw [eq]
  exact block3 rest (s/8)

theorem historical_call_full_domain (rest : Exterior) (t : Nat) : Transfer (73+196608*t) := by
  rw [historicDomain]
  exact block0 rest (12*t)

theorem equivalent : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro old j h1 h2 h3 h4 h5 _
    exact old j h1 h2 h3 h4 h5
  · intro rest j h1 h2 h3 h4 h5
    by_cases hj : j%2048=73
    · exact phase73_all rest j hj
    · exact rest j h1 h2 h3 h4 h5 hj

theorem collatz_iff_exterior : (∀ n : Nat, 0<n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans equivalent

end Phase73Cotejo

