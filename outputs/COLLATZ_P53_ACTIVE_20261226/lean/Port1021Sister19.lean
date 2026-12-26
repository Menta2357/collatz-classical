import Port1021Minus1
namespace Port1021Sister19
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
open GapSkewFast103
open P53Balance (Live NewDown weights522)
open P53Three (U)
open GapSeven205Compose (masks)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (NewlyRemoved)
set_option maxHeartbeats 150000000

def A (t : Nat) := 3385647929060349+5699868278390784*t
def J (t : Nat) := 28630952356435+48201307559424*t

private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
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
  refine ih live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

theorem hit_residue (t : Nat) (h : Phase1107GuardedCandidate.Cut (J t)) :
    t % 33554432 = 4061255 := by
  obtain ⟨n,eq,_⟩ := h
  unfold J Phase1107GuardedCandidate.a at eq
  have E' : (t : Int) = 4061255 + 33554432 *
    (25141603*((n : Int)-11394605387)-70539427615*((t : Int)-4061255)) := by omega
  have hm := congrArg (fun z : Int => z % 33554432) E'
  change (t : Int) % 33554432 =
    (4061255 + 33554432 *
    (25141603*((n : Int)-11394605387)-70539427615*((t : Int)-4061255))) % 33554432 at hm
  rw [Int.add_mul_emod_self_left] at hm
  exact Int.ofNat_inj.mp ((Int.natCast_emod t 33554432).trans (hm.trans (by decide)))

private theorem not56 (t : Nat) : ¬ Phase1107AdaptiveNet.Cut (J t) := by
  rintro ⟨r, hr, u, eq, _⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%3=0 ∧ r.d%3=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  have he := congrArg (fun i : Nat => i%3) eq
  change J t%3=(r.a+r.d*u)%3 at he
  rw [Nat.add_mod,Nat.mul_mod,ha,hd] at he
  have hj : J t%3=1 := by unfold J; omega
  omega

theorem transfer (t : Nat) (ih : Below (A t)) (outside : t%33554432≠4061255) :
    Transfer (A t) := by
  have rest := CentralBridge.below _ ih
  have p : Transfer (J t) := by
    apply give
    · intro live ha h51 h1569 h829
      have g : J t%512=83 := by unfold J; omega
      have pn : ¬ NewlyRemoved (J t) := by
        rintro (h73|h1107|h85)
        · omega
        · exact outside (hit_residue t h1107)
        · apply not85 _ h85
          omega
      exact rest _ ⟨⟨live,ha,h51,h1569,h829⟩,pn,not56 t⟩
        (AutoRank.sound _ ⟨3385647929060349,5699868278390784,28630952356435,48201307559424⟩
          (by decide +kernel) t)
    · exact affineFlex _ _ t (by decide +kernel)
    · intro m r hr
      have h : masks.all (fun p => decide (28630952356435%Nat.gcd 48201307559424 p.1 ≠
          p.2%Nat.gcd 48201307559424 p.1))=true := by decide +kernel
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp h (m,r) hr))
    · exact retain t (by decide +kernel)
  have q := GapSkewFast103.paid
    3385647929060349 5699868278390784 112982361158067 190210142896128 t
    rest (by decide +kernel)
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have e0 := shift_meet (xp ⟨3385647929060349,5699868278390784⟩) 41
    (xp ⟨28630952356435,48201307559424⟩) 4 (by decide +kernel) t
  have e1 := shift_meet (yp ⟨28630952356435,48201307559424⟩) 8
    (xp ⟨112982361158067,190210142896128⟩) 29 (by decide +kernel) t
  have e2 := shift_meet (yp ⟨112982361158067,190210142896128⟩) 19
    (yp ⟨3385647929060349,5699868278390784⟩) 35 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  rw [yp_at,xp_at] at e1
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (q (e1 (p (e0 hx))))

#print axioms hit_residue
#print axioms transfer
end Port1021Sister19
