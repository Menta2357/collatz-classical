import P53Rank376

namespace P53Local376
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def Live (i : Nat) := P53Local29.Live i ∧ ¬P53Local29.Target i
def Exterior : Prop := ∀ j, Live j → ¬Target j → Transfer j
def IH (a : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * rank j < 729 * rank a → Transfer j
def Use (a j : Nat) : Prop :=
  AutoRank.Edge rows j a ∧ ¬P53Local29.Target j ∧ (P53Repair677.Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j := by
  obtain ⟨edge,no29,⟨allowed,n39,n677⟩|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    have old : ¬Prior j := fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)
    exact ih j ⟨⟨need,fun h => h.elim old (fun q => q.elim n39 n677)⟩,no29⟩
      (noReentry edge) (contraction edge)
  · exact done

/-- Each constructor keeps a and the clock limit fixed. Only the current
    left endpoint changes. The final right endpoint is the original Y. -/
inductive Route (a lim : Nat) : Nat → Nat → Prop where
  | finish {x} (last : Meet lim x (Y a)) : Route a lim x 0
  | step {x j n} (cross : Meet lim x (X j)) (ok : Use a j)
      (rest : Route a lim (Y j) n) : Route a lim x (n+1)

theorem runRoute {a lim x n : Nat} (ih : IH a) (route : Route a lim x n) :
    Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur => exact fun hx => recur (pay ih ok ((move cross).mp hx))


theorem source (a p t b d : Nat) (ok : P53N17.Allowed b d)
    (n1075 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (n199 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (n7 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (n941 : b%Nat.gcd d 2048 ≠ 941%Nat.gcd d 2048)
    (n283 : b%Nat.gcd d 2048 ≠ 283%Nat.gcd d 2048)
    (n13 : b%Nat.gcd d 2048 ≠ 13%Nat.gcd d 2048)
    (n21 : b%Nat.gcd d 2048 ≠ 21%Nat.gcd d 2048)
    (n25 : b%Nat.gcd d 2048 ≠ 25%Nat.gcd d 2048)
    (n1 : b%Nat.gcd d 2048 ≠ 1%Nat.gcd d 2048)
    (n27 : b%Nat.gcd d 2048 ≠ 27%Nat.gcd d 2048)
    (n31 : b%Nat.gcd d 2048 ≠ 31%Nat.gcd d 2048)
    (n33 : b%Nat.gcd d 2048 ≠ 33%Nat.gcd d 2048)
    (n37 : b%Nat.gcd d 2048 ≠ 37%Nat.gcd d 2048)
    (n39 : b%Nat.gcd d 2048 ≠ 39%Nat.gcd d 2048)
    (n677 : b%Nat.gcd d 2048 ≠ 677%Nat.gcd d 2048)
    (n29 : b%Nat.gcd d 2048 ≠ 29%Nat.gcd d 2048)
    (mem : (⟨a,p,b,d⟩ : Four.Row) ∈ rows) :
    Use (a+p*t) (b+d*t) := by
  refine ⟨⟨⟨a,p,b,d⟩,mem,t,rfl,rfl⟩,P53Three.affineAvoid n29,?_⟩
  rcases ok with ⟨safe,n3,n341⟩
  let j := b+d*t
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact Or.inr (P53Flex.neighborTransfer ng)
  by_cases direct : Base0Direct27.Direct j
  · exact Or.inr (Base0Direct27.transfer _ direct)
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact Or.inr (CollatzResidualBase0Rank0A11Favorable.transferRemoved fav)
  have hu := P53Flex.uOfFlex (P53Flex.affineFlex b d t safe) ng direct fav
  have off : PhaseSeven.Off j :=
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
  have old : P53Phase25.Allowed j :=
    ⟨⟨⟨hu,off,P53Three.affineAvoid n941,P53Three.affineAvoid n283⟩,
      P53Three.affineAvoid n13⟩,P53Three.affineAvoid n21,P53Three.affineAvoid n25⟩
  have un : ¬P53Local322.Target j :=
    fun h => h.elim (P53Three.affineAvoid n1)
      (fun r => r.elim (P53Three.affineAvoid n27) (P53Three.affineAvoid n31))
  exact Or.inl ⟨⟨⟨old,un⟩,P53Three.affineAvoid n33,P53Three.affineAvoid n37⟩,
    P53Three.affineAvoid n39,P53Three.affineAvoid n677⟩

theorem joinPaths {lim x y z k l o p b e : Nat} {w v : String}
    (lft : Path x k z o b w) (rgt : Path y l z p e v)
    (kl : k≤lim) (ll : l≤lim) : Meet lim x y :=
  ⟨k,l,z,o,p,b,e,w,v,kl,ll,lft,rgt⟩

end P53Local376
