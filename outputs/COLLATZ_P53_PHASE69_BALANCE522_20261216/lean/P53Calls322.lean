import P53Books322
import P53Rank322
import CollatzResidualBase0Rank0P53Phase21_25

namespace P53Local322
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase21_25 (Prior Added)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=1 ∨ i%2048=27 ∨ i%2048=31
def Allowed (j : Nat) : Prop := P53Phase25.Allowed j ∧ ¬Target j
def IH (a : Nat) : Prop := ∀ j, Allowed j → 4096 * rank j < 729 * rank a → Transfer j
def Exterior : Prop :=
  ∀ j, P53Weighted.Need j → ¬(Prior j ∨ Added j) → ¬Target j → Transfer j

theorem admissible {j : Nat} (ok : Allowed j) :
    P53Weighted.Need j ∧ ¬(Prior j ∨ Added j) ∧ ¬Target j := by
  obtain ⟨⟨⟨⟨hu,⟨n3,n341,n1075,n199,n7⟩,_,_⟩,n13⟩,n21,n25⟩,nt⟩ := ok
  refine ⟨hu.1,?_,nt⟩
  rintro (((old | (seven | e199)) | ph13) | (ph21 | ph25))
  · exact PhaseSeven.avoidsParent hu n3 n341 n1075 old
  · exact n7 seven
  · exact n199 e199
  · exact n13 ph13
  · exact n21 ph21
  · exact n25 ph25

/-- A call must be justified independently or be in the restricted
    domain and have the prescribed cost relative to the original a. -/
theorem pay {a j : Nat} (ih : IH a) (flex : P53Flex.FlexSafe j)
    (off : PhaseSeven.Off j) (n941 : j%2048≠941) (n283 : j%2048≠283)
    (n13 : j%2048≠13) (n21 : j%2048≠21) (n25 : j%2048≠25)
    (n1 : j%2048≠1) (n27 : j%2048≠27) (n31 : j%2048≠31)
    (e : AutoRank.Edge rows j a) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have ok : P53Phase25.Allowed j :=
    ⟨⟨⟨P53Flex.uOfFlex flex ng direct fav,off,n941,n283⟩,n13⟩,n21,n25⟩
  exact ih j ⟨ok,fun h => h.elim n1 (fun f => f.elim n27 n31)⟩ (contraction e)

theorem source (a p t : Nat) (ih : IH (a+p*t)) (b d : Nat)
    (ok : P53N17.Allowed b d)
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
    (mem : (⟨a,p,b,d⟩ : Four.Row) ∈ extra) :
    Transfer (b+d*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  exact pay ih (P53Flex.affineFlex b d t safe)
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
    (P53Three.affineAvoid n941) (P53Three.affineAvoid n283)
    (P53Three.affineAvoid n13) (P53Three.affineAvoid n21) (P53Three.affineAvoid n25)
    (P53Three.affineAvoid n1) (P53Three.affineAvoid n27) (P53Three.affineAvoid n31)
    (edgeNew _ mem t)

theorem chain1 (t : Nat) (ih : IH (1+6144*t)) : Transfer (1+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (path0_00 t) (path0_01 t)).mp hx
  have y0 := source 1 6144 t ih 37 98304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=0) rfl) x0
  have x1 := (P53Three.meeting (path0_02 t) (path0_03 t)).mp y0
  have y1 := source 1 6144 t ih 339 884736
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=1) rfl) x1
  have x2 := (P53Three.meeting (path0_04 t) (path0_05 t)).mp y1
  have y2 := source 1 6144 t ih 73 196608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=2) rfl) x2
  have x3 := (P53Three.meeting (path0_06 t) (path0_07 t)).mp y2
  have y3 := source 1 6144 t ih 14203 37748736
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=3) rfl) x3
  have x4 := (P53Three.meeting (path0_08 t) (path0_09 t)).mp y3
  have y4 := source 1 6144 t ih 93 248832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=4) rfl) x4
  have x5 := (P53Three.meeting (path0_10 t) (path0_11 t)).mp y4
  have y5 := source 1 6144 t ih 61 165888
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=5) rfl) x5
  have x6 := (P53Three.meeting (path0_12 t) (path0_13 t)).mp y5
  have y6 := source 1 6144 t ih 139 393216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=6) rfl) x6
  have x7 := (P53Three.meeting (path0_14 t) (path0_15 t)).mp y6
  have y7 := source 1 6144 t ih 4953 14155776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=7) rfl) x7
  have x8 := (P53Three.meeting (path0_16 t) (path0_17 t)).mp y7
  have y8 := source 1 6144 t ih 1081 3145728
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=8) rfl) x8
  have x9 := (P53Three.meeting (path0_18 t) (path0_19 t)).mp y8
  have y9 := source 1 6144 t ih 1617 4718592
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=9) rfl) x9
  have x10 := (P53Three.meeting (path0_20 t) (path0_21 t)).mp y9
  have y10 := source 1 6144 t ih 3727389 10871635968
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=10) rfl) x10
  have x11 := (P53Three.meeting (path0_22 t) (path0_23 t)).mp y10
  have y11 := source 1 6144 t ih 601 1769472
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=11) rfl) x11
  have x12 := (P53Three.meeting (path0_24 t) (path0_25 t)).mp y11
  have y12 := source 1 6144 t ih 38497 113246208
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=12) rfl) x12
  have x13 := (P53Three.meeting (path0_26 t) (path0_27 t)).mp y12
  have y13 := source 1 6144 t ih 1597 4718592
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=13) rfl) x13
  have x14 := (P53Three.meeting (path0_28 t) (path0_29 t)).mp y13
  have y14 := source 1 6144 t ih 43 147456
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=14) rfl) x14
  have x15 := (P53Three.meeting (path0_30 t) (path0_31 t)).mp y14
  have y15 := source 1 6144 t ih 349 1179648
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=15) rfl) x15
  have x16 := (P53Three.meeting (path0_32 t) (path0_33 t)).mp y15
  have y16 := source 1 6144 t ih 85 294912
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=16) rfl) x16
  exact (P53Three.meeting (path0_34 t) (path0_35 t)).mp y16

theorem chain2049 (t : Nat) (ih : IH (2049+6144*t)) : Transfer (2049+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (path1_00 t) (path1_01 t)).mp hx
  have y0 := source 2049 6144 t ih 131185 393216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=17) rfl) x0
  have x1 := (P53Three.meeting (path1_02 t) (path1_03 t)).mp y0
  have y1 := source 2049 6144 t ih 1049485 3145728
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=18) rfl) x1
  have x2 := (P53Three.meeting (path1_04 t) (path1_05 t)).mp y1
  have y2 := source 2049 6144 t ih 33583525 100663296
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=19) rfl) x2
  have x3 := (P53Three.meeting (path1_06 t) (path1_07 t)).mp y2
  have y3 := source 2049 6144 t ih 3542011 10616832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=20) rfl) x3
  exact (P53Three.meeting (path1_08 t) (path1_09 t)).mp y3

theorem chain27 (t : Nat) (ih : IH (27+2048*t)) : Transfer (27+2048*t) := by
  intro hx
  have x0 := (P53Three.meeting (path2_00 t) (path2_01 t)).mp hx
  have y0 := source 27 2048 t ih 1345 98304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=21) rfl) x0
  have x1 := (P53Three.meeting (path2_02 t) (path2_03 t)).mp y0
  have y1 := source 27 2048 t ih 2756167 201326592
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=22) rfl) x1
  have x2 := (P53Three.meeting (path2_04 t) (path2_05 t)).mp y1
  have y2 := source 27 2048 t ih 3027 221184
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=23) rfl) x2
  have x3 := (P53Three.meeting (path2_06 t) (path2_07 t)).mp y2
  have y3 := source 27 2048 t ih 4033 294912
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=24) rfl) x3
  have x4 := (P53Three.meeting (path2_08 t) (path2_09 t)).mp y3
  have y4 := source 27 2048 t ih 6045 442368
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=25) rfl) x4
  have x5 := (P53Three.meeting (path2_10 t) (path2_11 t)).mp y4
  have y5 := source 27 2048 t ih 687865 50331648
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=26) rfl) x5
  have x6 := (P53Three.meeting (path2_12 t) (path2_13 t)).mp y5
  have y6 := source 27 2048 t ih 435289 31850496
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=27) rfl) x6
  have x7 := (P53Three.meeting (path2_14 t) (path2_15 t)).mp y6
  have y7 := source 27 2048 t ih 2751451 201326592
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=28) rfl) x7
  exact (P53Three.meeting (path2_16 t) (path2_17 t)).mp y7

theorem chain31 (t : Nat) (ih : IH (31+4096*t)) : Transfer (31+4096*t) := by
  intro hx
  have x0 := (P53Three.meeting (path3_00 t) (path3_01 t)).mp hx
  have y0 := source 31 4096 t ih 9177 1179648
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=29) rfl) x0
  have x1 := (P53Three.meeting (path3_02 t) (path3_03 t)).mp y0
  have y1 := source 31 4096 t ih 69693 8957952
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=30) rfl) x1
  have x2 := (P53Three.meeting (path3_04 t) (path3_05 t)).mp y1
  have y2 := source 31 4096 t ih 1566229 201326592
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=31) rfl) x2
  have x3 := (P53Three.meeting (path3_06 t) (path3_07 t)).mp y2
  have y3 := source 31 4096 t ih 763 98304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=32) rfl) x3
  exact (P53Three.meeting (path3_08 t) (path3_09 t)).mp y3

/-- Only the ternary condition is needed at the origin of phase 1. -/
theorem splitOne {i : Nat} (p : i%2048=1) :
    (i%3≠2) ↔ (∃ t, i=1+6144*t) ∨ (∃ t, i=2049+6144*t) := by
  constructor
  · intro h
    by_cases q : i%6144=1
    · exact Or.inl ⟨i/6144, by omega⟩
    · exact Or.inr ⟨i/6144, by omega⟩
  · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩) <;> omega

theorem needTernary {i : Nat} (h : P53Weighted.Need i) : i%3≠2 := by
  have prior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := h.1.1.1
  have el : Eligible0 i := prior.2.1
  intro eq
  apply el.1
  omega

theorem phase1 (i : Nat) (p : i%2048=1) (live : i%3≠2) (ih : IH i) :
    Transfer i := by
  rcases (splitOne p).mp live with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact chain1 t ih
  · exact chain2049 t ih

theorem phase27 (i : Nat) (p : i%2048=27) (ih : IH i) : Transfer i := by
  have form : i=27+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact chain27 _ ih

theorem odd31 (t : Nat) : Base0Direct27.Direct (2079+4096*t) := by
  rw [show 2079+4096*t = 31+1024*(2+4*t) by omega]
  exact ⟨68+2187*(2+4*t),false,0,69+2187*(2+4*t),
    Base0Direct27.Prefix.r10_31 (2+4*t),by simp; omega,by omega,by simp; omega⟩

theorem phase31 (i : Nat) (p : i%2048=31) (ih : IH i) : Transfer i := by
  by_cases par : i%4096=31
  · have form : i=31+4096*(i/4096) := by omega
    rw [form] at ih ⊢
    exact chain31 _ ih
  · have form : i=2079+4096*(i/4096) := by omega
    rw [form]
    exact Base0Direct27.transfer _ (odd31 _)

theorem localCalls (i : Nat) (need : P53Weighted.Need i) (t : Target i) (ih : IH i) :
    Transfer i := by
  rcases t with p | p | p
  · exact phase1 i p (needTernary need) ih
  · exact phase27 i p ih
  · exact phase31 i p ih

theorem fromPointwise (ext : Exterior) (i : Nat) (need : P53Weighted.Need i)
    (t : Target i) : Transfer i := by
  apply localCalls i need t
  intro j ok _
  obtain ⟨hj,cut,nt⟩ := admissible ok
  exact ext j hj cut nt

theorem strictCalls (i : Nat) (need : P53Weighted.Need i) (t : Target i)
    (ih : ∀ j, Allowed j → rank j < rank i → Transfer j) : Transfer i :=
  localCalls i need t (fun j ok down => ih j ok (by omega))

end P53Local322
