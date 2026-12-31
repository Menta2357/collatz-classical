import K2Origin112
import NexoChain45

namespace K2Pending112
open K2Origin112 K2Period K2Labels NexoMatch42 NexoBase43
open CollatzCharacterBridge.CoberturaInverted
open K2Paid458 (positions)
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192

def B : List Nat := [3, 18, 33, 38, 61, 64, 67, 78, 87, 90, 93, 125, 126, 136, 165, 167, 170, 181, 183, 184, 189, 201, 248, 250, 251, 255, 268, 282, 292, 295, 310, 313, 318, 325, 332, 335, 338, 341, 349, 357, 369, 371, 380, 389, 395, 402, 410, 437, 440, 441, 443, 454, 459, 466, 471, 473, 479, 481, 482, 483, 491, 510, 515, 521, 522, 541, 556, 568, 591, 602, 603, 611, 614, 623, 626, 627, 630, 646, 650, 655, 662, 663, 676, 680, 692, 715, 716, 720, 733, 734, 736, 738, 749, 754, 756, 760, 769, 771, 772, 784, 788, 792, 798, 799, 802, 809, 815, 817, 819, 820, 822, 823]
def T : List Nat := [1, 5, 7, 16, 32, 35, 37, 39, 40, 47, 57, 65, 66, 68, 69, 70, 79, 81, 82, 84, 85, 88, 91, 107, 108, 109, 112, 114, 115, 117, 118, 121, 122, 129, 131, 132, 141, 151, 152, 153, 158, 162, 163, 166, 168, 169, 172, 174, 182, 193, 200, 203, 206, 207, 208, 213, 214, 221, 223, 235, 241, 243, 246, 247, 249, 254, 267, 273, 274, 291, 296, 297, 308, 309, 312, 316, 320, 324, 330, 333, 336, 337, 339, 340, 342, 347, 348, 365, 366, 367, 368, 370, 372, 377, 378, 379, 382, 385, 386, 388, 390, 397, 398, 401, 403, 404, 407, 408, 417, 419, 420, 421, 423, 426, 430, 432, 434, 435, 442, 444, 446, 447, 448, 449, 451, 452, 455, 465, 470, 478, 484, 485, 486, 487, 488, 523, 524, 529, 530, 532, 533, 534, 535, 552, 554, 557, 558, 559, 560, 563, 564, 566, 567, 572, 579, 580, 582, 587, 593, 598, 600, 601, 604, 605, 606, 607, 610, 613, 615, 617, 618, 619, 620, 624, 625, 628, 636, 637, 644, 647, 654, 657, 658, 659, 660, 661, 665, 673, 675, 682, 683, 685, 690, 691, 694, 695, 698, 702, 703, 704, 705, 709, 710, 711, 712, 718, 719, 727, 730, 731, 732, 735, 737, 741, 742, 743, 750, 751, 752, 753, 755, 758, 761, 762, 766, 773, 774, 775, 776, 777, 780, 781, 782, 783, 785, 786, 789, 791, 795, 796, 797, 800, 804, 805, 806, 807, 810, 811, 812, 813, 816, 818, 821, 824]
private def weave : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | k+1, x::xs, y::ys =>
    if x ≤ y then x :: weave k xs (y::ys) else y :: weave k (x::xs) ys
  | _+1, xs, ys => xs ++ ys

private theorem weave_perm (k : Nat) (xs ys : List Nat) :
    List.Perm (weave k xs ys) (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => exact List.Perm.refl _
      | cons y ys =>
        rw [weave]
        split
        · exact List.Perm.cons x (ih xs (y::ys))
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans List.perm_middle.symm

private theorem full :
    weave 824 (weave 570 positions B) T = List.range' 1 824 := by
  decide +kernel

theorem partition : List.Perm (List.range' 1 824) ((positions ++ B) ++ T) := by
  rw [←full]
  exact (weave_perm 824 _ _).trans ((weave_perm 570 positions B).append_right T)

theorem sizes : positions.length=458 ∧ B.length=112 ∧ T.length=254 ∧
    ((positions ++ B) ++ T).Nodup := by
  refine ⟨K2Paid458.inventory.1,by decide +kernel,by decide +kernel,partition.nodup ?_⟩
  exact List.nodup_range' 1 (by decide)

private def Covered (xs : List Nat) := ∀ n ∈ xs, ∃ s, Pending n s
private theorem consB {n : Nat} {s : Row} {xs : List Nat}
    (p : Pending n s) (h : Covered xs) : Covered (n::xs) := by
  intro m hm
  rcases List.mem_cons.mp hm with e|e
  · subst m
    exact ⟨s,p⟩
  · exact h m e
private theorem covers : Covered B :=
  consB Pending.p3 (consB Pending.p18 (consB Pending.p33 (consB Pending.p38 (consB Pending.p61 (consB Pending.p64 (consB Pending.p67 (consB Pending.p78 (consB Pending.p87 (consB Pending.p90 (consB Pending.p93 (consB Pending.p125 (consB Pending.p126 (consB Pending.p136 (consB Pending.p165 (consB Pending.p167 (consB Pending.p170 (consB Pending.p181 (consB Pending.p183 (consB Pending.p184 (consB Pending.p189 (consB Pending.p201 (consB Pending.p248 (consB Pending.p250 (consB Pending.p251 (consB Pending.p255 (consB Pending.p268 (consB Pending.p282 (consB Pending.p292 (consB Pending.p295 (consB Pending.p310 (consB Pending.p313 (consB Pending.p318 (consB Pending.p325 (consB Pending.p332 (consB Pending.p335 (consB Pending.p338 (consB Pending.p341 (consB Pending.p349 (consB Pending.p357 (consB Pending.p369 (consB Pending.p371 (consB Pending.p380 (consB Pending.p389 (consB Pending.p395 (consB Pending.p402 (consB Pending.p410 (consB Pending.p437 (consB Pending.p440 (consB Pending.p441 (consB Pending.p443 (consB Pending.p454 (consB Pending.p459 (consB Pending.p466 (consB Pending.p471 (consB Pending.p473 (consB Pending.p479 (consB Pending.p481 (consB Pending.p482 (consB Pending.p483 (consB Pending.p491 (consB Pending.p510 (consB Pending.p515 (consB Pending.p521 (consB Pending.p522 (consB Pending.p541 (consB Pending.p556 (consB Pending.p568 (consB Pending.p591 (consB Pending.p602 (consB Pending.p603 (consB Pending.p611 (consB Pending.p614 (consB Pending.p623 (consB Pending.p626 (consB Pending.p627 (consB Pending.p630 (consB Pending.p646 (consB Pending.p650 (consB Pending.p655 (consB Pending.p662 (consB Pending.p663 (consB Pending.p676 (consB Pending.p680 (consB Pending.p692 (consB Pending.p715 (consB Pending.p716 (consB Pending.p720 (consB Pending.p733 (consB Pending.p734 (consB Pending.p736 (consB Pending.p738 (consB Pending.p749 (consB Pending.p754 (consB Pending.p756 (consB Pending.p760 (consB Pending.p769 (consB Pending.p771 (consB Pending.p772 (consB Pending.p784 (consB Pending.p788 (consB Pending.p792 (consB Pending.p798 (consB Pending.p799 (consB Pending.p802 (consB Pending.p809 (consB Pending.p815 (consB Pending.p817 (consB Pending.p819 (consB Pending.p820 (consB Pending.p822 (consB Pending.p823 (by simp [Covered]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem memB (n : Nat) : n∈B ↔ ∃ s, Pending n s := by
  refine ⟨covers n,?_⟩
  rintro ⟨s,h⟩
  cases h <;> decide +kernel

theorem memT (n : Nat) : n∈T ↔ 0<n ∧ n≤824 ∧ n∉positions ∧ ¬∃ s, Pending n s := by
  have rangeI : n ∈ List.range' 1 824 ↔ 0<n ∧ n≤824 := by
    rw [List.mem_range']
    constructor
    · rintro ⟨k,h,e⟩
      omega
    · intro h
      exact ⟨n-1,by omega,by omega⟩
  rw [←memB]
  constructor
  · intro hn
    have bd := rangeI.mp (partition.mem_iff.mpr (List.mem_append.mpr (.inr hn)))
    have nd := sizes.2.2.2
    unfold List.Nodup at nd
    have no : n∉positions ++ B := fun h => (List.pairwise_append.mp nd).2.2 n h n hn rfl
    exact ⟨bd.1,bd.2,fun e => no (List.mem_append.mpr (.inl e)),fun e => no (List.mem_append.mpr (.inr e))⟩
  · rintro ⟨l,u,hp,hb⟩
    rcases List.mem_append.mp (partition.mem_iff.mp (rangeI.mpr ⟨l,u⟩)) with e|e
    · exact ((List.mem_append.mp e).elim hp hb).elim
    · exact e

private theorem checks {n : Nat} {s : Row} (h : Pending n s) :
    NexoMatch42.check (n,s)=true := by
  cases h <;> decide +kernel

private theorem books {n : Nat} {s : Row} (h : Pending n s) (z : Nat) :
    s.num z=(3*s.j z+2)*3^s.d+s.minus := by
  cases h
  · exact (live3 z).1
  · exact (live18 z).1
  · exact (live33 z).1
  · exact (live38 z).1
  · exact (live61 z).1
  · exact (live64 z).1
  · exact (live67 z).1
  · exact (live78 z).1
  · exact (live87 z).1
  · exact (live90 z).1
  · exact (live93 z).1
  · exact (live125 z).1
  · exact (live126 z).1
  · exact (live136 z).1
  · exact (live165 z).1
  · exact (live167 z).1
  · exact (live170 z).1
  · exact (live181 z).1
  · exact (live183 z).1
  · exact (live184 z).1
  · exact (live189 z).1
  · exact (live201 z).1
  · exact (live248 z).1
  · exact (live250 z).1
  · exact (live251 z).1
  · exact (live255 z).1
  · exact (live268 z).1
  · exact (live282 z).1
  · exact (live292 z).1
  · exact (live295 z).1
  · exact (live310 z).1
  · exact (live313 z).1
  · exact (live318 z).1
  · exact (live325 z).1
  · exact (live332 z).1
  · exact (live335 z).1
  · exact (live338 z).1
  · exact (live341 z).1
  · exact (live349 z).1
  · exact (live357 z).1
  · exact (live369 z).1
  · exact (live371 z).1
  · exact (live380 z).1
  · exact (live389 z).1
  · exact (live395 z).1
  · exact (live402 z).1
  · exact (live410 z).1
  · exact (live437 z).1
  · exact (live440 z).1
  · exact (live441 z).1
  · exact (live443 z).1
  · exact (live454 z).1
  · exact (live459 z).1
  · exact (live466 z).1
  · exact (live471 z).1
  · exact (live473 z).1
  · exact (live479 z).1
  · exact (live481 z).1
  · exact (live482 z).1
  · exact (live483 z).1
  · exact (live491 z).1
  · exact (live510 z).1
  · exact (live515 z).1
  · exact (live521 z).1
  · exact (live522 z).1
  · exact (live541 z).1
  · exact (live556 z).1
  · exact (live568 z).1
  · exact (live591 z).1
  · exact (live602 z).1
  · exact (live603 z).1
  · exact (live611 z).1
  · exact (live614 z).1
  · exact (live623 z).1
  · exact (live626 z).1
  · exact (live627 z).1
  · exact (live630 z).1
  · exact (live646 z).1
  · exact (live650 z).1
  · exact (live655 z).1
  · exact (live662 z).1
  · exact (live663 z).1
  · exact (live676 z).1
  · exact (live680 z).1
  · exact (live692 z).1
  · exact (live715 z).1
  · exact (live716 z).1
  · exact (live720 z).1
  · exact (live733 z).1
  · exact (live734 z).1
  · exact (live736 z).1
  · exact (live738 z).1
  · exact (live749 z).1
  · exact (live754 z).1
  · exact (live756 z).1
  · exact (live760 z).1
  · exact (live769 z).1
  · exact (live771 z).1
  · exact (live772 z).1
  · exact (live784 z).1
  · exact (live788 z).1
  · exact (live792 z).1
  · exact (live798 z).1
  · exact (live799 z).1
  · exact (live802 z).1
  · exact (live809 z).1
  · exact (live815 z).1
  · exact (live817 z).1
  · exact (live819 z).1
  · exact (live820 z).1
  · exact (live822 z).1
  · exact (live823 z).1

theorem label_eq {n : Nat} {s : Row} (h : Pending n s) (z : Nat) :
    label v n z = s.j z := by
  have hh := checks h
  simp only [NexoMatch42.check,decide_eq_true_eq] at hh
  have e := NexoLedger41.transport s z (v z) C D (row n).1 (row n).2
    (5434-s.shift) (NexoBase43.base z) hh.1 hh.2.1 hh.2.2
  change s.num z=(3*label v n z+2)*3^s.d+s.minus at e
  have prod := Nat.add_right_cancel (e.symm.trans (books h z))
  have same := Nat.eq_of_mul_eq_mul_right (by exact Nat.pow_pos (by decide : 0<3) : 0<3^s.d) prod
  omega

def Pays254 (z : Nat) := ∀ n ∈ T, Transfer (label v n z)

theorem pendingPay (z : Nat) (p : Pays112 z) (n : Nat) (hn : n∈B) :
    Transfer (label v n z) := by
  obtain ⟨s,h⟩ := (memB n).mp hn
  rw [label_eq h z]
  exact p n s h

theorem rest_iff (z : Nat) (p : Pays112 z) : NexoChain45.Rest z ↔ Pays254 z := by
  constructor
  · intro rest n hn
    obtain ⟨l,u,out,_⟩ := (memT n).mp hn
    exact rest n l u out
  · intro paid n l u out
    by_cases b : n∈B
    · exact pendingPay z p n b
    · exact paid n ((memT n).mpr ⟨l,u,out,fun e => b ((memB n).mpr e)⟩)

theorem rest (z : Nat) (p : Pays112 z) (q : Pays254 z) : NexoChain45.Rest z :=
  (rest_iff z p).mpr q
end K2Pending112
