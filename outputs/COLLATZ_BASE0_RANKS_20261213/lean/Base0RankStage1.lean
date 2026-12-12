import CollatzResidualBase0Full70

/-! Generated from the pinned Stage 1 rows by generar.py. -/
namespace Base0RankStage1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Outside : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → Transfer i

private theorem eligible {i : Nat} (ternary : (i+1)%3≠0)
    (reserve : (i+1)%8192≠0)
    (zeroGuard : ∀ b, i=4*b → (9*b+1)%8≠0 ∧ (9*b+1)%16≠2)
    (oneGuard : ∀ b, i=4*b+1 → (81*b+25)%32≠0) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨b,k,d,entry,book,guard⟩ | ⟨b,k,d,entry,book,_⟩)
    · obtain ⟨noEight,noTwo⟩ := zeroGuard b entry
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at book guard
        omega
      | succ k =>
        have multiple : 2*4^(k+1)*d=8*(4^k*d) := by
          rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
          ac_rfl
        rw [multiple] at book
        omega
    · have blocked := oneGuard b entry
      rw [Nat.mul_assoc] at book
      omega

private theorem exterior (rem : Outside) {i : Nat}
    (low : LowRank i) (admissible : Eligible0 i)
    (no15 : i%32≠15) (no28 : i%32≠28) (no84 : i%128≠84)
    (noEight : i%8≠6) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · have noSix : i%32≠6 := by omega
    refine rem i low admissible (fun hit => no28 (support32 hit)) no15 direct
      (fun hit => no84 (CollatzResidualBase0Six84.nexo_in_phase84 hit))
      (fun hit => no84 (CollatzResidualBase0Six84.monks_in_phase84 hit))
      ?_ no84 noSix noEight
    rintro ⟨j,rfl⟩
    exact noSix (by omega)

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

-- Residue 30 modulo 96, in the order of the input encounters.

theorem r30L0 (j : Nat) :
    Path (X (30+96*j)) 5 (80+243*j) 3 76 "EEOOO" := by
  have book : Path 92 5 80 3 76 "EEOOO" := by unfold Path; decide +kernel
  rw [show X (30+96*j) = 92+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30R0 (j : Nat) :
    Path (X (994+3072*j)) 10 (80+243*j) 3 1352 "EEEOEEEEOO" := by
  have book : Path 2984 10 80 3 1352 "EEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (994+3072*j) = 2984+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L1 (j : Nat) :
    Path (Y (994+3072*j)) 10 (2126+6561*j) 4 1526 "EOEEEEOOEO" := by
  have book : Path 26858 10 2126 4 1526 "EOEEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (994+3072*j) = 26858+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R1 (j : Nat) :
    Path (X (372+1152*j)) 7 (2126+6561*j) 5 454 "EOOOOEO" := by
  have book : Path 1118 7 2126 5 454 "EOOOOEO" := by unfold Path; decide +kernel
  rw [show X (372+1152*j) = 1118+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r30L2 (j : Nat) :
    Path (Y (372+1152*j)) 7 (236+729*j) 1 16 "EEEEOEE" := by
  have book : Path 10064 7 236 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (372+1152*j) = 10064+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30R2 (j : Nat) :
    Path (X (61+192*j)) 6 (236+729*j) 4 119 "OEOOEO" := by
  have book : Path 185 6 236 4 119 "OEOOEO" := by unfold Path; decide +kernel
  rw [show X (61+192*j) = 185+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L3 (j : Nat) :
    Path (Y (61+192*j)) 6 (704+2187*j) 3 47 "OOEEEO" := by
  have book : Path 1667 6 704 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show Y (61+192*j) = 1667+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R3 (j : Nat) :
    Path (X (5922+18432*j)) 11 (704+2187*j) 4 2584 "EEEOEEOEOEO" := by
  have book : Path 17768 11 704 4 2584 "EEEOEEOEOEO" := by unfold Path; decide +kernel
  rw [show X (5922+18432*j) = 17768+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r30L4 (j : Nat) :
    Path (Y (5922+18432*j)) 11 (703+2187*j) 2 518 "EOEEEEEEEOE" := by
  have book : Path 159914 11 703 2 518 "EOEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (5922+18432*j) = 159914+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30R4 (j : Nat) :
    Path (X (832+2592*j)) 5 (703+2187*j) 2 14 "EOEOE" := by
  have book : Path 2498 5 703 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (832+2592*j) = 2498+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30L5 (j : Nat) :
    Path (Y (832+2592*j)) 5 (2108+6561*j) 1 4 "EEOEE" := by
  have book : Path 22484 5 2108 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (832+2592*j) = 22484+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r30R5 (j : Nat) :
    Path (X (63114+196608*j)) 16 (2108+6561*j) 6 118112 "EEEEEOEEOOEOEOEO" := by
  have book : Path 189344 16 2108 6 118112 "EEEEEOEEOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (63114+196608*j) = 189344+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L6 (j : Nat) :
    Path (Y (63114+196608*j)) 16 (18956+59049*j) 6 12974 "EOEOEEOOOEEEEOEE" := by
  have book : Path 1704098 16 18956 6 12974 "EOEOEEOOOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (63114+196608*j) = 1704098+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R6 (j : Nat) :
    Path (X (17749+55296*j)) 11 (18956+59049*j) 6 3367 "OEOEOEOEOEO" := by
  have book : Path 53249 11 18956 6 3367 "OEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (17749+55296*j) = 53249+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30L7 (j : Nat) :
    Path (Y (17749+55296*j)) 11 (56864+177147*j) 5 1423 "OOEOEEOEEEO" := by
  have book : Path 479243 11 56864 5 1423 "OOEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (17749+55296*j) = 479243+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r30R7 (j : Nat) :
    Path (X (63108+196608*j)) 16 (56864+177147*j) 9 135446 "EOOOEOEOEOEOEOEO" := by
  have book : Path 189326 16 56864 9 135446 "EOOOEOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (63108+196608*j) = 189326+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L8 (j : Nat) :
    Path (Y (63108+196608*j)) 16 (26+81*j) 0 0 "EEEEEEEEEEEEEEEE" := by
  have book : Path 1703936 16 26 0 0 "EEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (63108+196608*j) = 1703936+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R8 (j : Nat) :
    Path (X (738+2304*j)) 8 (26+81*j) 1 8 "EEEOEEEE" := by
  have book : Path 2216 8 26 1 8 "EEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (738+2304*j) = 2216+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r30L9 (j : Nat) :
    Path (Y (738+2304*j)) 8 (2105+6561*j) 3 338 "EOEEEEOO" := by
  have book : Path 19946 8 2105 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (738+2304*j) = 19946+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30R9 (j : Nat) :
    Path (Y (30+96*j)) 5 (2105+6561*j) 4 130 "EOOOO" := by
  have book : Path 830 5 2105 4 130 "EOOOO" := by unfold Path; decide +kernel
  rw [show Y (30+96*j) = 830+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid30_0 (rem : Outside) (j : Nat) : Transfer (994+3072*j) := by
  refine exterior rem ⟨2, 249+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid30_1 (rem : Outside) (j : Nat) : Transfer (372+1152*j) := by
  refine exterior rem ⟨1, 187+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=93+288*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid30_2 (rem : Outside) (j : Nat) : Transfer (61+192*j) := by
  refine exterior rem ⟨0, 63+192*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=15+48*j by omega]
    omega

private theorem paid30_3 (rem : Outside) (j : Nat) : Transfer (5922+18432*j) := by
  refine exterior rem ⟨2, 1481+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid30_4 (rem : Outside) (j : Nat) : Transfer (832+2592*j) := by
  refine exterior rem ⟨1, 417+1296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=208+648*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid30_5 (rem : Outside) (j : Nat) : Transfer (63114+196608*j) := by
  refine exterior rem ⟨2, 15779+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid30_6 (rem : Outside) (j : Nat) : Transfer (17749+55296*j) := by
  refine exterior rem ⟨0, 17751+55296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=4437+13824*j by omega]
    omega

private theorem paid30_7 (rem : Outside) (j : Nat) : Transfer (63108+196608*j) := by
  refine exterior rem ⟨1, 31555+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=15777+49152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid30_8 (rem : Outside) (j : Nat) : Transfer (738+2304*j) := by
  refine exterior rem ⟨2, 185+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

theorem transfer30 (rem : Outside) (j : Nat) : Transfer (30+96*j) := by
  intro hx
  have h0 := paid30_0 rem j (transport (r30L0 j) (r30R0 j) hx)
  have h1 := paid30_1 rem j (transport (r30L1 j) (r30R1 j) h0)
  have h2 := paid30_2 rem j (transport (r30L2 j) (r30R2 j) h1)
  have h3 := paid30_3 rem j (transport (r30L3 j) (r30R3 j) h2)
  have h4 := paid30_4 rem j (transport (r30L4 j) (r30R4 j) h3)
  have h5 := paid30_5 rem j (transport (r30L5 j) (r30R5 j) h4)
  have h6 := paid30_6 rem j (transport (r30L6 j) (r30R6 j) h5)
  have h7 := paid30_7 rem j (transport (r30L7 j) (r30R7 j) h6)
  have h8 := paid30_8 rem j (transport (r30L8 j) (r30R8 j) h7)
  exact transport (r30L9 j) (r30R9 j) h8

-- Residue 46 modulo 96, in the order of the input encounters.

theorem r46L0 (j : Nat) :
    Path (X (46+96*j)) 5 (40+81*j) 2 20 "EEOOE" := by
  have book : Path 140 5 40 2 20 "EEOOE" := by unfold Path; decide +kernel
  rw [show X (46+96*j) = 140+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r46R0 (j : Nat) :
    Path (X (1506+3072*j)) 10 (40+81*j) 2 280 "EEEOEEEEOE" := by
  have book : Path 4520 10 40 2 280 "EEEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (1506+3072*j) = 4520+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r46L1 (j : Nat) :
    Path (Y (1506+3072*j)) 10 (1073+2187*j) 3 338 "EOEEEEOOEE" := by
  have book : Path 40682 10 1073 3 338 "EOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1506+3072*j) = 40682+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r46R1 (j : Nat) :
    Path (X (1128+2304*j)) 8 (1073+2187*j) 4 422 "EOEEOOEO" := by
  have book : Path 3386 8 1073 4 422 "EOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (1128+2304*j) = 3386+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r46L2 (j : Nat) :
    Path (Y (1128+2304*j)) 8 (3215+6561*j) 3 188 "EEOOEEEO" := by
  have book : Path 30476 8 3215 3 188 "EEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (1128+2304*j) = 30476+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r46R2 (j : Nat) :
    Path (X (36106+73728*j)) 13 (3215+6561*j) 5 15520 "EEEEEOEOOEOEO" := by
  have book : Path 108320 13 3215 5 15520 "EEEEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (36106+73728*j) = 108320+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r46L3 (j : Nat) :
    Path (Y (36106+73728*j)) 13 (28919+59049*j) 5 8122 "EOEOEEOEEEOEO" := by
  have book : Path 974882 13 28919 5 8122 "EOEOEEOEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (36106+73728*j) = 974882+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r46R3 (j : Nat) :
    Path (X (18052+36864*j)) 12 (28919+59049*j) 7 8678 "EOOOEOEOEOEO" := by
  have book : Path 54158 12 28919 7 8678 "EOOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (18052+36864*j) = 54158+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r46L4 (j : Nat) :
    Path (Y (18052+36864*j)) 12 (119+243*j) 0 0 "EEEEEEEEEEEE" := by
  have book : Path 487424 12 119 0 0 "EEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (18052+36864*j) = 487424+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r46R4 (j : Nat) :
    Path (X (1122+2304*j)) 8 (119+243*j) 2 152 "EEEOEEEO" := by
  have book : Path 3368 8 119 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
  rw [show X (1122+2304*j) = 3368+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r46L5 (j : Nat) :
    Path (Y (1122+2304*j)) 8 (1066+2187*j) 2 70 "EOEEEEOE" := by
  have book : Path 30314 8 1066 2 70 "EOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (1122+2304*j) = 30314+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r46R5 (j : Nat) :
    Path (Y (46+96*j)) 5 (1066+2187*j) 3 38 "EOOOE" := by
  have book : Path 1262 5 1066 3 38 "EOOOE" := by unfold Path; decide +kernel
  rw [show Y (46+96*j) = 1262+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid46_0 (rem : Outside) (j : Nat) : Transfer (1506+3072*j) := by
  refine exterior rem ⟨2, 377+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid46_1 (rem : Outside) (j : Nat) : Transfer (1128+2304*j) := by
  refine exterior rem ⟨1, 565+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=282+576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid46_2 (rem : Outside) (j : Nat) : Transfer (36106+73728*j) := by
  refine exterior rem ⟨2, 9027+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid46_3 (rem : Outside) (j : Nat) : Transfer (18052+36864*j) := by
  refine exterior rem ⟨1, 9027+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4513+9216*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid46_4 (rem : Outside) (j : Nat) : Transfer (1122+2304*j) := by
  refine exterior rem ⟨2, 281+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

theorem transfer46 (rem : Outside) (j : Nat) : Transfer (46+96*j) := by
  intro hx
  have h0 := paid46_0 rem j (transport (r46L0 j) (r46R0 j) hx)
  have h1 := paid46_1 rem j (transport (r46L1 j) (r46R1 j) h0)
  have h2 := paid46_2 rem j (transport (r46L2 j) (r46R2 j) h1)
  have h3 := paid46_3 rem j (transport (r46L3 j) (r46R3 j) h2)
  have h4 := paid46_4 rem j (transport (r46L4 j) (r46R4 j) h3)
  exact transport (r46L5 j) (r46R5 j) h4

-- Residue 78 modulo 96, in the order of the input encounters.

theorem r78L0 (j : Nat) :
    Path (X (78+96*j)) 5 (67+81*j) 2 20 "EEOOE" := by
  have book : Path 236 5 67 2 20 "EEOOE" := by unfold Path; decide +kernel
  rw [show X (78+96*j) = 236+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r78R0 (j : Nat) :
    Path (X (2530+3072*j)) 10 (67+81*j) 2 280 "EEEOEEEEOE" := by
  have book : Path 7592 10 67 2 280 "EEEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (2530+3072*j) = 7592+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r78L1 (j : Nat) :
    Path (Y (2530+3072*j)) 10 (1802+2187*j) 3 338 "EOEEEEOOEE" := by
  have book : Path 68330 10 1802 3 338 "EOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (2530+3072*j) = 68330+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r78R1 (j : Nat) :
    Path (X (1896+2304*j)) 8 (1802+2187*j) 4 422 "EOEEOOEO" := by
  have book : Path 5690 8 1802 4 422 "EOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (1896+2304*j) = 5690+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r78L2 (j : Nat) :
    Path (Y (1896+2304*j)) 8 (5402+6561*j) 3 188 "EEOOEEEO" := by
  have book : Path 51212 8 5402 3 188 "EEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (1896+2304*j) = 51212+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r78R2 (j : Nat) :
    Path (X (5056+6144*j)) 11 (5402+6561*j) 6 4366 "EOEOEOOEOEO" := by
  have book : Path 15170 11 5402 6 4366 "EOEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (5056+6144*j) = 15170+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r78L3 (j : Nat) :
    Path (Y (5056+6144*j)) 11 (200+243*j) 1 4 "EEOEEEEEEEE" := by
  have book : Path 136532 11 200 1 4 "EEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (5056+6144*j) = 136532+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r78R3 (j : Nat) :
    Path (X (1890+2304*j)) 8 (200+243*j) 2 152 "EEEOEEEO" := by
  have book : Path 5672 8 200 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
  rw [show X (1890+2304*j) = 5672+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r78L4 (j : Nat) :
    Path (Y (1890+2304*j)) 8 (1795+2187*j) 2 70 "EOEEEEOE" := by
  have book : Path 51050 8 1795 2 70 "EOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (1890+2304*j) = 51050+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r78R4 (j : Nat) :
    Path (Y (78+96*j)) 5 (1795+2187*j) 3 38 "EOOOE" := by
  have book : Path 2126 5 1795 3 38 "EOOOE" := by unfold Path; decide +kernel
  rw [show Y (78+96*j) = 2126+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid78_0 (rem : Outside) (j : Nat) : Transfer (2530+3072*j) := by
  refine exterior rem ⟨2, 633+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid78_1 (rem : Outside) (j : Nat) : Transfer (1896+2304*j) := by
  refine exterior rem ⟨1, 949+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=474+576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid78_2 (rem : Outside) (j : Nat) : Transfer (5056+6144*j) := by
  refine exterior rem ⟨1, 2529+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1264+1536*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid78_3 (rem : Outside) (j : Nat) : Transfer (1890+2304*j) := by
  refine exterior rem ⟨2, 473+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

theorem transfer78 (rem : Outside) (j : Nat) : Transfer (78+96*j) := by
  intro hx
  have h0 := paid78_0 rem j (transport (r78L0 j) (r78R0 j) hx)
  have h1 := paid78_1 rem j (transport (r78L1 j) (r78R1 j) h0)
  have h2 := paid78_2 rem j (transport (r78L2 j) (r78R2 j) h1)
  have h3 := paid78_3 rem j (transport (r78L3 j) (r78R3 j) h2)
  exact transport (r78L4 j) (r78R4 j) h3

-- Residue 94 modulo 96, in the order of the input encounters.

theorem r94L0 (j : Nat) :
    Path (X (94+96*j)) 5 (242+243*j) 3 76 "EEOOO" := by
  have book : Path 284 5 242 3 76 "EEOOO" := by unfold Path; decide +kernel
  rw [show X (94+96*j) = 284+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r94R0 (j : Nat) :
    Path (X (378+384*j)) 7 (242+243*j) 3 304 "EEEEOOO" := by
  have book : Path 1136 7 242 3 304 "EEEEOOO" := by unfold Path; decide +kernel
  rw [show X (378+384*j) = 1136+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r94L1 (j : Nat) :
    Path (Y (378+384*j)) 7 (6473+6561*j) 4 238 "EOEOOEO" := by
  have book : Path 10226 7 6473 4 238 "EOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (378+384*j) = 10226+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r94R1 (j : Nat) :
    Path (X (54549+55296*j)) 11 (6473+6561*j) 4 1135 "OEOEOEEEEEO" := by
  have book : Path 163649 11 6473 4 1135 "OEOEOEEEEEO" := by unfold Path; decide +kernel
  rw [show X (54549+55296*j) = 163649+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r94L2 (j : Nat) :
    Path (Y (54549+55296*j)) 11 (174757+177147*j) 5 1487 "OOEOEEEEOOE" := by
  have book : Path 1472843 11 174757 5 1487 "OOEOEEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (54549+55296*j) = 1472843+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r94R2 (j : Nat) :
    Path (X (1551627+1572864*j)) 19 (174757+177147*j) 9 935927 "OOEEEEOEOEOEOEEOOOE" := by
  have book : Path 4654883 19 174757 9 935927 "OOEEEEOEOEOEOEEOOOE" := by unfold Path; decide +kernel
  rw [show X (1551627+1572864*j) = 4654883+4718592*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r94L3 (j : Nat) :
    Path (Y (1551627+1572864*j)) 19 (58252+59049*j) 6 135755 "OEEOOOEEEEOEEEEEEOE" := by
  have book : Path 41893949 19 58252 6 135755 "OEEOOOEEEEOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (1551627+1572864*j) = 41893949+42467328*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r94R3 (j : Nat) :
    Path (X (775812+786432*j)) 18 (58252+59049*j) 8 91570 "EOOOEOEOEOEOEEEEOE" := by
  have book : Path 2327438 18 58252 8 91570 "EOOOEOEOEOEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (775812+786432*j) = 2327438+2359296*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r94L4 (j : Nat) :
    Path (Y (775812+786432*j)) 18 (2159+2187*j) 3 401408 "EEEEEEEEEEEEEOEEOO" := by
  have book : Path 20946944 18 2159 3 401408 "EEEEEEEEEEEEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (775812+786432*j) = 20946944+21233664*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r94R4 (j : Nat) :
    Path (X (61410+62208*j)) 8 (2159+2187*j) 1 8 "EEEOEEEE" := by
  have book : Path 184232 8 2159 1 8 "EEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (61410+62208*j) = 184232+186624*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r94L5 (j : Nat) :
    Path (Y (61410+62208*j)) 8 (174878+177147*j) 3 338 "EOEEEEOO" := by
  have book : Path 1658090 8 174878 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (61410+62208*j) = 1658090+1679616*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r94R5 (j : Nat) :
    Path (X (776322+786432*j)) 18 (174878+177147*j) 9 2141288 "EEEOEOEEEOOEOEOOOO" := by
  have book : Path 2328968 18 174878 9 2141288 "EEEOEOEEEOOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (776322+786432*j) = 2328968+2359296*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r94L6 (j : Nat) :
    Path (Y (776322+786432*j)) 18 (19430+19683*j) 5 4418 "EOEEEOOEOEEOEEEEEE" := by
  have book : Path 20960714 18 19430 5 4418 "EOEEEOOEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (776322+786432*j) = 20960714+21233664*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r94R6 (j : Nat) :
    Path (X (40936+41472*j)) 9 (19430+19683*j) 4 550 "EOEEOOEEO" := by
  have book : Path 122810 9 19430 4 550 "EOEEOOEEO" := by unfold Path; decide +kernel
  rw [show X (40936+41472*j) = 122810+124416*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r94L7 (j : Nat) :
    Path (Y (40936+41472*j)) 9 (19429+19683*j) 2 20 "EEOOEEEEE" := by
  have book : Path 1105292 9 19429 2 20 "EEOOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (40936+41472*j) = 1105292+1119744*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r94R7 (j : Nat) :
    Path (X (48516+49152*j)) 14 (19429+19683*j) 7 6886 "EOOOEOEOOEOEEE" := by
  have book : Path 145550 14 19429 7 6886 "EOOOEOEOOEOEEE" := by unfold Path; decide +kernel
  rw [show X (48516+49152*j) = 145550+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r94L8 (j : Nat) :
    Path (Y (48516+49152*j)) 14 (6479+6561*j) 4 45824 "EEEEEEEEOEEOOO" := by
  have book : Path 1309952 14 6479 4 45824 "EEEEEEEEOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (48516+49152*j) = 1309952+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r94R8 (j : Nat) :
    Path (Y (94+96*j)) 5 (6479+6561*j) 4 130 "EOOOO" := by
  have book : Path 2558 5 6479 4 130 "EOOOO" := by unfold Path; decide +kernel
  rw [show Y (94+96*j) = 2558+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid94_0 (rem : Outside) (j : Nat) : Transfer (378+384*j) := by
  refine exterior rem ⟨2, 95+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid94_1 (rem : Outside) (j : Nat) : Transfer (54549+55296*j) := by
  refine exterior rem ⟨0, 54551+55296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=13637+13824*j by omega]
    omega

private theorem paid94_2 (rem : Outside) (j : Nat) : Transfer (1551627+1572864*j) := by
  refine exterior rem ⟨0, 1551629+1572864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid94_3 (rem : Outside) (j : Nat) : Transfer (775812+786432*j) := by
  refine exterior rem ⟨1, 387907+393216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=193953+196608*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid94_4 (rem : Outside) (j : Nat) : Transfer (61410+62208*j) := by
  refine exterior rem ⟨2, 15353+15552*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid94_5 (rem : Outside) (j : Nat) : Transfer (776322+786432*j) := by
  refine exterior rem ⟨2, 194081+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid94_6 (rem : Outside) (j : Nat) : Transfer (40936+41472*j) := by
  refine exterior rem ⟨1, 20469+20736*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=10234+10368*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid94_7 (rem : Outside) (j : Nat) : Transfer (48516+49152*j) := by
  refine exterior rem ⟨1, 24259+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=12129+12288*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer94 (rem : Outside) (j : Nat) : Transfer (94+96*j) := by
  intro hx
  have h0 := paid94_0 rem j (transport (r94L0 j) (r94R0 j) hx)
  have h1 := paid94_1 rem j (transport (r94L1 j) (r94R1 j) h0)
  have h2 := paid94_2 rem j (transport (r94L2 j) (r94R2 j) h1)
  have h3 := paid94_3 rem j (transport (r94L3 j) (r94R3 j) h2)
  have h4 := paid94_4 rem j (transport (r94L4 j) (r94R4 j) h3)
  have h5 := paid94_5 rem j (transport (r94L5 j) (r94R5 j) h4)
  have h6 := paid94_6 rem j (transport (r94L6 j) (r94R6 j) h5)
  have h7 := paid94_7 rem j (transport (r94L7 j) (r94R7 j) h6)
  exact transport (r94L8 j) (r94R8 j) h7

theorem restore14 (rem : Outside) (i : Nat) (eligible : Eligible0 i)
    (phase : i%32=14) : Transfer i := by
  have not14 : i%96≠14 := by
    intro hit
    exact eligible.1 ⟨(i+1)/3, by omega⟩
  by_cases first : i%96=46
  · rw [show i=46+96*(i/96) by omega]
    exact transfer46 rem (i/96)
  · rw [show i=78+96*(i/96) by omega]
    exact transfer78 rem (i/96)

theorem restore30 (rem : Outside) (i : Nat) (eligible : Eligible0 i)
    (phase : i%32=30) : Transfer i := by
  have not62 : i%96≠62 := by
    intro hit
    exact eligible.1 ⟨(i+1)/3, by omega⟩
  by_cases first : i%96=30
  · rw [show i=30+96*(i/96) by omega]
    exact transfer30 rem (i/96)
  · rw [show i=94+96*(i/96) by omega]
    exact transfer94 rem (i/96)

end Base0RankStage1
