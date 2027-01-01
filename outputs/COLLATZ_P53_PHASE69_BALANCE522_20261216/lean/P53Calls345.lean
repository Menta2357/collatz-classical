import P53Books345
import P53Rank345
import CollatzResidualBase0Rank0P53Phase1_27_31

namespace P53Local345
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0Rank0P53Phase1_27_31 (Prior)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=33 ∨ i%6144=37
def Allowed (j : Nat) : Prop := P53Local322.Allowed j ∧ j%2048≠33 ∧ j%2048≠37
def IH (a : Nat) : Prop := ∀ j, Allowed j → 4096 * rank j < 729 * rank a → Transfer j
def Exterior : Prop :=
  ∀ j, P53Weighted.Need j → ¬(Prior j ∨ P53Local322.Target j) → ¬Target j → Transfer j

theorem admissible {j : Nat} (ok : Allowed j) :
    P53Weighted.Need j ∧ ¬(Prior j ∨ P53Local322.Target j) ∧ ¬Target j := by
  obtain ⟨old,n33,n37⟩ := ok
  obtain ⟨need,prior,nt⟩ := P53Local322.admissible old
  exact ⟨need,fun h => h.elim prior nt,by unfold Target; omega⟩

/-- A call either has an independent proof or belongs to the smaller exterior.
    It is an edge of the checked graph in both cases. -/
def Use (a j : Nat) := AutoRank.Edge rows j a ∧ (Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j :=
  ok.2.elim (fun h => ih j h (contraction ok.1)) id

def Meet (limit x y : Nat) : Prop :=
  ∃ k l z o p b e w v, k≤limit ∧ l≤limit ∧ Path x k z o b w ∧ Path y l z p e v

theorem move {lim x y : Nat} (m : Meet lim x y) : Converges x ↔ Converges y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hx,hy⟩ := m
  exact P53Three.meeting hx hy

/-- The left arm can move along the chain, but the origin a, its Y, the
    induction hypothesis and the per-arm clock budget never change. -/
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
    (mem : (⟨a,p,b,d⟩ : Four.Row) ∈ extra) :
    Use (a+p*t) (b+d*t) := by
  refine ⟨edgeNew _ mem t,?_⟩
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
  exact Or.inl ⟨⟨old,un⟩,P53Three.affineAvoid n33,P53Three.affineAvoid n37⟩

private theorem join {lim x y z k l o p b e : Nat} {w v : String}
    (lft : Path x k z o b w) (rgt : Path y l z p e v)
    (kl : k≤lim) (ll : l≤lim) : Meet lim x y :=
  ⟨k,l,z,o,p,b,e,w,v,kl,ll,lft,rgt⟩

theorem route33 (t : Nat) : Route (33+2048*t) 22 (X (33+2048*t)) 16 := by
  refine Route.step (join (path0_00 t) (path0_01 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 625 36864
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)
  refine Route.step (join (path0_02 t) (path0_03 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 213589 12582912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)
  refine Route.step (join (path0_04 t) (path0_05 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 351 20736
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)
  refine Route.step (join (path0_06 t) (path0_07 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 1875 110592
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)
  refine Route.step (join (path0_08 t) (path0_09 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 22501 1327104
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=4) rfl)
  refine Route.step (join (path0_10 t) (path0_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 2811 165888
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=5) rfl)
  refine Route.step (join (path0_12 t) (path0_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 3745 221184
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=6) rfl)
  refine Route.step (join (path0_14 t) (path0_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 415 24576
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=7) rfl)
  refine Route.step (join (path0_16 t) (path0_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 4953 294912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=8) rfl)
  refine Route.step (join (path0_18 t) (path0_19 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 115 6912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=9) rfl)
  refine Route.step (join (path0_20 t) (path0_21 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 2449 147456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=10) rfl)
  refine Route.step (join (path0_22 t) (path0_23 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 4233189 254803968
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=11) rfl)
  refine Route.step (join (path0_24 t) (path0_25 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 418087 25165824
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=12) rfl)
  refine Route.step (join (path0_26 t) (path0_27 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 811 49152
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=13) rfl)
  refine Route.step (join (path0_28 t) (path0_29 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 2739 165888
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=14) rfl)
  refine Route.step (join (path0_30 t) (path0_31 t) (by decide) (by decide)) ?_ ?_
  · exact source 33 2048 t 19477 1179648
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=15) rfl)
  exact Route.finish (join (path0_32 t) (path0_33 t) (by decide) (by decide))

theorem route37 (t : Nat) : Route (37+6144*t) 13 (X (37+6144*t)) 7 := by
  refine Route.step (join (path1_00 t) (path1_01 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 19417 3145728
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=16) rfl)
  refine Route.step (join (path1_02 t) (path1_03 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 331771 53747712
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=17) rfl)
  refine Route.step (join (path1_04 t) (path1_05 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 1819 294912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=18) rfl)
  refine Route.step (join (path1_06 t) (path1_07 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 12283 1990656
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=19) rfl)
  refine Route.step (join (path1_08 t) (path1_09 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 907 147456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=20) rfl)
  refine Route.step (join (path1_10 t) (path1_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 7261 1179648
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=21) rfl)
  refine Route.step (join (path1_12 t) (path1_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 37 6144 t 2721 442368
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=22) rfl)
  exact Route.finish (join (path1_14 t) (path1_15 t) (by decide) (by decide))

theorem phase33 (i : Nat) (p : i%2048=33) (ih : IH i) : Transfer i := by
  have form : i=33+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute ih (route33 _)

theorem branch37 (i : Nat) (p : i%6144=37) (ih : IH i) : Transfer i := by
  have form : i=37+6144*(i/6144) := by omega
  rw [form] at ih ⊢
  exact runRoute ih (route37 _)

theorem localCalls (i : Nat) (t : Target i) (ih : IH i) : Transfer i :=
  t.elim (fun p => phase33 i p ih) (fun p => branch37 i p ih)

theorem fromPointwise (ext : Exterior) (i : Nat) (t : Target i) : Transfer i := by
  apply localCalls i t
  intro j ok _
  obtain ⟨hj,cut,nt⟩ := admissible ok
  exact ext j hj cut nt

theorem strictCalls (i : Nat) (t : Target i)
    (ih : ∀ j, Allowed j → rank j < rank i → Transfer j) : Transfer i :=
  localCalls i t (fun j ok down => ih j ok (by omega))

end P53Local345
