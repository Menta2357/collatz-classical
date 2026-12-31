import K2Fine

namespace K2Origin112
open K2Labels K2Period CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

inductive Pending : Nat → Row → Prop where
  | p3 : Pending 3 row3
  | p18 : Pending 18 row18
  | p33 : Pending 33 row33
  | p38 : Pending 38 row38
  | p61 : Pending 61 row61
  | p64 : Pending 64 row64
  | p67 : Pending 67 row67
  | p78 : Pending 78 row78
  | p87 : Pending 87 row87
  | p90 : Pending 90 row90
  | p93 : Pending 93 row93
  | p125 : Pending 125 row125
  | p126 : Pending 126 row126
  | p136 : Pending 136 row136
  | p165 : Pending 165 row165
  | p167 : Pending 167 row167
  | p170 : Pending 170 row170
  | p181 : Pending 181 row181
  | p183 : Pending 183 row183
  | p184 : Pending 184 row184
  | p189 : Pending 189 row189
  | p201 : Pending 201 row201
  | p248 : Pending 248 row248
  | p250 : Pending 250 row250
  | p251 : Pending 251 row251
  | p255 : Pending 255 row255
  | p268 : Pending 268 row268
  | p282 : Pending 282 row282
  | p292 : Pending 292 row292
  | p295 : Pending 295 row295
  | p310 : Pending 310 row310
  | p313 : Pending 313 row313
  | p318 : Pending 318 row318
  | p325 : Pending 325 row325
  | p332 : Pending 332 row332
  | p335 : Pending 335 row335
  | p338 : Pending 338 row338
  | p341 : Pending 341 row341
  | p349 : Pending 349 row349
  | p357 : Pending 357 row357
  | p369 : Pending 369 row369
  | p371 : Pending 371 row371
  | p380 : Pending 380 row380
  | p389 : Pending 389 row389
  | p395 : Pending 395 row395
  | p402 : Pending 402 row402
  | p410 : Pending 410 row410
  | p437 : Pending 437 row437
  | p440 : Pending 440 row440
  | p441 : Pending 441 row441
  | p443 : Pending 443 row443
  | p454 : Pending 454 row454
  | p459 : Pending 459 row459
  | p466 : Pending 466 row466
  | p471 : Pending 471 row471
  | p473 : Pending 473 row473
  | p479 : Pending 479 row479
  | p481 : Pending 481 row481
  | p482 : Pending 482 row482
  | p483 : Pending 483 row483
  | p491 : Pending 491 row491
  | p510 : Pending 510 row510
  | p515 : Pending 515 row515
  | p521 : Pending 521 row521
  | p522 : Pending 522 row522
  | p541 : Pending 541 row541
  | p556 : Pending 556 row556
  | p568 : Pending 568 row568
  | p591 : Pending 591 row591
  | p602 : Pending 602 row602
  | p603 : Pending 603 row603
  | p611 : Pending 611 row611
  | p614 : Pending 614 row614
  | p623 : Pending 623 row623
  | p626 : Pending 626 row626
  | p627 : Pending 627 row627
  | p630 : Pending 630 row630
  | p646 : Pending 646 row646
  | p650 : Pending 650 row650
  | p655 : Pending 655 row655
  | p662 : Pending 662 row662
  | p663 : Pending 663 row663
  | p676 : Pending 676 row676
  | p680 : Pending 680 row680
  | p692 : Pending 692 row692
  | p715 : Pending 715 row715
  | p716 : Pending 716 row716
  | p720 : Pending 720 row720
  | p733 : Pending 733 row733
  | p734 : Pending 734 row734
  | p736 : Pending 736 row736
  | p738 : Pending 738 row738
  | p749 : Pending 749 row749
  | p754 : Pending 754 row754
  | p756 : Pending 756 row756
  | p760 : Pending 760 row760
  | p769 : Pending 769 row769
  | p771 : Pending 771 row771
  | p772 : Pending 772 row772
  | p784 : Pending 784 row784
  | p788 : Pending 788 row788
  | p792 : Pending 792 row792
  | p798 : Pending 798 row798
  | p799 : Pending 799 row799
  | p802 : Pending 802 row802
  | p809 : Pending 809 row809
  | p815 : Pending 815 row815
  | p817 : Pending 817 row817
  | p819 : Pending 819 row819
  | p820 : Pending 820 row820
  | p822 : Pending 822 row822
  | p823 : Pending 823 row823

theorem solved {n : Nat} {s : Row} (h : Pending n s) : K2Fine.Solved s := by
  cases h
  · exact K2Fine.done3
  · exact K2Fine.done18
  · exact K2Fine.done33
  · exact K2Fine.done38
  · exact K2Fine.done61
  · exact K2Fine.done64
  · exact K2Fine.done67
  · exact K2Fine.done78
  · exact K2Fine.done87
  · exact K2Fine.done90
  · exact K2Fine.done93
  · exact K2Fine.done125
  · exact K2Fine.done126
  · exact K2Fine.done136
  · exact K2Fine.done165
  · exact K2Fine.done167
  · exact K2Fine.done170
  · exact K2Fine.done181
  · exact K2Fine.done183
  · exact K2Fine.done184
  · exact K2Fine.done189
  · exact K2Fine.done201
  · exact K2Fine.done248
  · exact K2Fine.done250
  · exact K2Fine.done251
  · exact K2Fine.done255
  · exact K2Fine.done268
  · exact K2Fine.done282
  · exact K2Fine.done292
  · exact K2Fine.done295
  · exact K2Fine.done310
  · exact K2Fine.done313
  · exact K2Fine.done318
  · exact K2Fine.done325
  · exact K2Fine.done332
  · exact K2Fine.done335
  · exact K2Fine.done338
  · exact K2Fine.done341
  · exact K2Fine.done349
  · exact K2Fine.done357
  · exact K2Fine.done369
  · exact K2Fine.done371
  · exact K2Fine.done380
  · exact K2Fine.done389
  · exact K2Fine.done395
  · exact K2Fine.done402
  · exact K2Fine.done410
  · exact K2Fine.done437
  · exact K2Fine.done440
  · exact K2Fine.done441
  · exact K2Fine.done443
  · exact K2Fine.done454
  · exact K2Fine.done459
  · exact K2Fine.done466
  · exact K2Fine.done471
  · exact K2Fine.done473
  · exact K2Fine.done479
  · exact K2Fine.done481
  · exact K2Fine.done482
  · exact K2Fine.done483
  · exact K2Fine.done491
  · exact K2Fine.done510
  · exact K2Fine.done515
  · exact K2Fine.done521
  · exact K2Fine.done522
  · exact K2Fine.done541
  · exact K2Fine.done556
  · exact K2Fine.done568
  · exact K2Fine.done591
  · exact K2Fine.done602
  · exact K2Fine.done603
  · exact K2Fine.done611
  · exact K2Fine.done614
  · exact K2Fine.done623
  · exact K2Fine.done626
  · exact K2Fine.done627
  · exact K2Fine.done630
  · exact K2Fine.done646
  · exact K2Fine.done650
  · exact K2Fine.done655
  · exact K2Fine.done662
  · exact K2Fine.done663
  · exact K2Fine.done676
  · exact K2Fine.done680
  · exact K2Fine.done692
  · exact K2Fine.done715
  · exact K2Fine.done716
  · exact K2Fine.done720
  · exact K2Fine.done733
  · exact K2Fine.done734
  · exact K2Fine.done736
  · exact K2Fine.done738
  · exact K2Fine.done749
  · exact K2Fine.done754
  · exact K2Fine.done756
  · exact K2Fine.done760
  · exact K2Fine.done769
  · exact K2Fine.done771
  · exact K2Fine.done772
  · exact K2Fine.done784
  · exact K2Fine.done788
  · exact K2Fine.done792
  · exact K2Fine.done798
  · exact K2Fine.done799
  · exact K2Fine.done802
  · exact K2Fine.done809
  · exact K2Fine.done815
  · exact K2Fine.done817
  · exact K2Fine.done819
  · exact K2Fine.done820
  · exact K2Fine.done822
  · exact K2Fine.done823

def Root (i z : Nat) := 9*i+7=2^(m0+L*z)
def Pays112 (z : Nat) := ∀ n s, Pending n s → Transfer (s.j z)
def Below (C : Nat → Prop) (i : Nat) :=
  ∀ j, LiveNow j → C j → newRank j < newRank i → Transfer j

theorem local112 {C : Nat → Prop} (phase : ∀ i, C i → i%2048=1137)
    (rem : K2Gate.Extra C) {i z : Nat} (root : Root i z) (ih : Below C i) :
    Pays112 z := by
  intro n s h
  exact ((solved h) z).2 C phase rem i root ih

-- Other i z j records the remaining obligations for this very origin.
-- An edge back to i cannot be used as an external payment.
def OtherPaid (Other : Nat → Nat → Nat → Prop) (i z : Nat) :=
  ∀ j, Other i z j → j ≠ i ∧ Transfer j

structure Inputs (C : Nat → Prop) (Other : Nat → Nat → Nat → Prop) : Prop where
  phase : ∀ i, C i → i%2048=1137
  cover : ∀ i, LiveNow i → C i → ∃ z, Root i z
  externalPay : ∀ i z, LiveNow i → C i → Root i z → OtherPaid Other i z
  assemble : ∀ i z, LiveNow i → C i → Root i z →
    OtherPaid Other i z → Pays112 z → Transfer i

variable {C : Nat → Prop} {Other : Nat → Nat → Nat → Prop}

theorem bounded (h : Inputs C Other) (rem : K2Gate.Extra C) (b : Nat) :
    ∀ i, LiveNow i → C i → newRank i < b → Transfer i := by
  induction b with
  | zero =>
    intro i _ _ hi
    exact (Nat.not_lt_zero _ hi).elim
  | succ b ih =>
    intro i li ci hi
    obtain ⟨z,root⟩ := h.cover i li ci
    have smaller : Below C i := by
      intro j lj cj lt
      exact ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
    exact h.assemble i z li ci root (h.externalPay i z li ci root)
      (local112 h.phase rem root smaller)

theorem origin (h : Inputs C Other) (rem : K2Gate.Extra C) (i : Nat)
    (li : LiveNow i) (ci : C i) : Transfer i :=
  bounded h rem (newRank i+1) i li ci (Nat.lt_succ_self _)

theorem all112 (h : Inputs C Other) (rem : K2Gate.Extra C) {i z : Nat}
    (root : Root i z) : Pays112 z :=
  local112 h.phase rem root (bounded h rem (newRank i))

theorem restore (h : Inputs C Other) (rem : K2Gate.Extra C) : K2Live438.Remaining := by
  intro i li old
  by_cases ci : C i
  · exact origin h rem i li ci
  · exact rem i li (fun bad => bad.elim old ci)

theorem remaining_iff (h : Inputs C Other) : K2Live438.Remaining ↔ K2Gate.Extra C :=
  ⟨fun old i li off => old i li (fun u => off (.inl u)), restore h⟩
end K2Origin112
