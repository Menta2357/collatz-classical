import CollatzResidualBase65Selector

/-! Generated from the pinned 27-row table. Only the direct suffix is used. -/
namespace Base0Direct27

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open Base0Second620 (word)
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

def Book (x j z s B : Nat) : Prop :=
  orbit x j = z ∧ oddCount x j = s ∧ additive x j = B

private theorem fromPath {x j z s B : Nat} {w : String}
    (p : Path x j z s B w) : Book x j z s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

private theorem compose {x y z j k s t B D : Nat}
    (p : Book x j y s B) (q : Book y k z t D) :
    Book x (j+k) z (s+t) (3^t*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy], by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩

def oddCost : Nat → Nat
  | 0 => 0
  | h+1 => 3*oddCost h+2^h

theorem oddCost_formula (h : Nat) : oddCost h = 3^h-2^h := by
  have identity : oddCost h+2^h = 3^h := by
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [oddCost, Nat.pow_succ]
      omega
  omega

def oddWord : Nat → String
  | 0 => ""
  | h+1 => (oddWord h).push 'O'

theorem oddPrefix (h c : Nat) (positive : 0<c) :
    Path (2^h*c-1) h (3^h*c-1) h (oddCost h) (oddWord h) := by
  induction h generalizing c with
  | zero => simp [Path, orbit, oddCount, additive, word, oddCost, oddWord]
  | succ h ih =>
    have entry : 2^(h+1)*c-1 = 2^h*(2*c)-1 := by rw [Nat.pow_succ, Nat.mul_assoc]
    obtain ⟨step, count, cost, bits⟩ := ih (2*c) (by omega)
    rw [← entry] at step count cost bits
    let d := 3^h*c
    have pos : 0<d := Nat.mul_pos (Nat.pow_pos (by decide)) positive
    have scale : 3^h*(2*c) = 2*d := by dsimp [d]; ac_rfl
    have before : orbit (2^(h+1)*c-1) h = 2*d-1 :=
      step.trans (congrArg (fun n : Nat => n-1) scale)
    have parity : orbit (2^(h+1)*c-1) h%2 = 1 := by rw [before]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · have output : 3^(h+1)*c = 3*d := by dsimp [d]; rw [Nat.pow_succ]; ac_rfl
      rw [orbit_succ, before, output]
      have odd : (2*d-1)%2 = 1 := by omega
      have step := shortcut_odd odd
      omega
    · simp [oddCount, count, parity]
    · simp [additive, cost, parity, oddCost]
    · have notEven : orbit (2^(h+1)*c-1) h%2 ≠ 0 := by omega
      simp only [word, bits, if_neg notEven, oddWord]

private theorem leftTail (m : Nat) : Path (8+12*m) 2 (2+3*m) 0 0 "EE" := by
  have book : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  exact liftAffine (z:=3) book (by decide) (by decide) m

private theorem rightTail (m : Nat) : Path (2+4*m) 2 (2+3*m) 1 2 "EO" := by
  have book : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) book (by decide) (by decide) m

theorem suffixBooks {s h c : Nat} (entry : s+1=2^h*c) (odd : c%2=1)
    (phase : (3^h*c)%4=3) :
    let d := 3^h*c
    Book (3*s+2) (h+2) ((3*d-1)/4) h (oddCost h) ∧
      Book s (h+2) ((3*d-1)/4) (h+1) (3*oddCost h+2^(h+1)) := by
  dsimp only
  let d := 3^h*c
  let m := d/4
  have dForm : d=4*m+3 := by dsimp [m, d]; omega
  have xSmall : s=2^h*c-1 := by omega
  have xLarge : 3*s+2=2^h*(3*c)-1 := by
    rw [show 2^h*(3*c)=3*(2^h*c) by ac_rfl, ← entry]
    omega
  have dLarge : 3^h*(3*c)=3*d := by dsimp [d]; ac_rfl
  have left := oddPrefix h (3*c) (by omega)
  have right := oddPrefix h c (by omega)
  rw [← xLarge, dLarge] at left
  rw [← xSmall, show 3^h*c=d by rfl] at right
  have tailX := leftTail m
  have tailY := rightTail m
  rw [show 8+12*m=3*d-1 by omega, show 2+3*m=(3*d-1)/4 by omega] at tailX
  rw [show 2+4*m=d-1 by omega, show 2+3*m=(3*d-1)/4 by omega] at tailY
  exact ⟨by simpa using compose (fromPath left) (fromPath tailX),
    by simpa [Nat.pow_succ] using compose (fromPath right) (fromPath tailY)⟩

private theorem noNeighbors {a : Nat}
    (zeroGuard : ∀ b, a=4*b → (9*b+1)%8 ≠ 0 ∧ (9*b+1)%16 ≠ 2)
    (oneGuard : ∀ b, a=4*b+1 → (81*b+25)%128 ≠ 0 ∧ (81*b+25)%256 ≠ 32) :
    ¬ Fusion701Pruned.NeighborGuard a := by
  rintro (⟨b, k, c, entry, eq, phase⟩ | ⟨b, k, c, entry, eq, phase⟩)
  · obtain ⟨noEight, noTwo⟩ := zeroGuard b entry
    cases k with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at eq phase
      omega
    | succ k =>
      have scaled : 2*4^(k+1)*c = 8*(4^k*c) := by
        rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
        ac_rfl
      rw [scaled] at eq
      exact noEight (by rw [eq, Nat.mul_mod_right])
  · obtain ⟨no128, no32⟩ := oneGuard b entry
    cases k with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at eq phase
      omega
    | succ k =>
      have scaled : 32*4^(k+1)*c = 128*(4^k*c) := by
        rw [Nat.pow_succ, show (128 : Nat) = 32*4 by decide]
        ac_rfl
      rw [scaled] at eq
      exact no128 (by rw [eq, Nat.mul_mod_right])

private theorem notRemoved {a : Nat} (phase : a%32≠28) : ¬ Removed a :=
  fun hit => phase (support32 hit)

inductive Prefix : Nat → Nat → Bool → Prop where
  | r05_19 (q : Nat) : Prefix (19+32*q) (50+81*q) false
  | r05_20 (q : Nat) : Prefix (20+32*q) (53+81*q) false
  | r07_35 (q : Nat) : Prefix (35+128*q) (68+243*q) false
  | r07_64 (q : Nat) : Prefix (64+128*q) (41+81*q) false
  | r07_103 (q : Nat) : Prefix (103+128*q) (197+243*q) false
  | r08_159 (q : Nat) : Prefix (159+256*q) (455+729*q) false
  | r08_251 (q : Nat) : Prefix (251+256*q) (239+243*q) false
  | r09_16 (q : Nat) : Prefix (16+512*q) (8+243*q) false
  | r09_87 (q : Nat) : Prefix (87+512*q) (125+729*q) false
  | r09_93 (q : Nat) : Prefix (93+512*q) (134+729*q) false
  | r09_167 (q : Nat) : Prefix (167+512*q) (239+729*q) false
  | r09_205 (q : Nat) : Prefix (205+512*q) (293+729*q) false
  | r09_256 (q : Nat) : Prefix (256+512*q) (122+243*q) false
  | r09_332 (q : Nat) : Prefix (332+512*q) (158+243*q) false
  | r09_483 (q : Nat) : Prefix (483+512*q) (689+729*q) false
  | r10_31 (q : Nat) : Prefix (31+1024*q) (68+2187*q) false
  | r10_61 (q : Nat) : Prefix (61+1024*q) (44+729*q) false
  | r10_96 (q : Nat) : Prefix (96+1024*q) (23+243*q) false
  | r10_259 (q : Nat) : Prefix (259+1024*q) (185+729*q) false
  | r10_260 (q : Nat) : Prefix (260+1024*q) (62+243*q) true
  | r10_290 (q : Nat) : Prefix (290+1024*q) (23+81*q) false
  | r10_488 (q : Nat) : Prefix (488+1024*q) (116+243*q) false
  | r10_503 (q : Nat) : Prefix (503+1024*q) (1076+2187*q) false
  | r10_731 (q : Nat) : Prefix (731+1024*q) (521+729*q) false
  | r10_752 (q : Nat) : Prefix (752+1024*q) (536+729*q) false
  | r10_891 (q : Nat) : Prefix (891+1024*q) (635+729*q) false
  | r10_967 (q : Nat) : Prefix (967+1024*q) (689+729*q) false

private theorem r05_19X (q : Nat) :
    Path (X (19+32*q)) 5 (152+243*q) 4 85 "OOEOO" := by
  have book : Path 59 5 152 4 85 "OOEOO" := by unfold Path; decide +kernel
  rw [show X (19+32*q) = 59+96*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r05_19Y (q : Nat) :
    Path (Y (19+32*q)) 5 (50+81*q) 1 1 "OEEEE" := by
  have book : Path 533 5 50 1 1 "OEEEE" := by unfold Path; decide +kernel
  rw [show Y (19+32*q) = 533+864*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r05_20X (q : Nat) :
    Path (X (20+32*q)) 5 (161+243*q) 4 130 "EOOOO" := by
  have book : Path 62 5 161 4 130 "EOOOO" := by unfold Path; decide +kernel
  rw [show X (20+32*q) = 62+96*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r05_20Y (q : Nat) :
    Path (Y (20+32*q)) 5 (53+81*q) 1 16 "EEEEO" := by
  have book : Path 560 5 53 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show Y (20+32*q) = 560+864*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r07_35X (q : Nat) :
    Path (X (35+128*q)) 7 (206+729*q) 5 367 "OOEOEOO" := by
  have book : Path 107 7 206 5 367 "OOEOEOO" := by unfold Path; decide +kernel
  rw [show X (35+128*q) = 107+384*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r07_35Y (q : Nat) :
    Path (Y (35+128*q)) 7 (68+243*q) 2 19 "OEEEOEE" := by
  have book : Path 965 7 68 2 19 "OEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (35+128*q) = 965+3456*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r07_64X (q : Nat) :
    Path (X (64+128*q)) 7 (125+243*q) 4 286 "EOEOEOO" := by
  have book : Path 194 7 125 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show X (64+128*q) = 194+384*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r07_64Y (q : Nat) :
    Path (Y (64+128*q)) 7 (41+81*q) 1 4 "EEOEEEE" := by
  have book : Path 1748 7 41 1 4 "EEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (64+128*q) = 1748+3456*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r07_103X (q : Nat) :
    Path (X (103+128*q)) 7 (593+729*q) 5 331 "OOOEEOO" := by
  have book : Path 311 7 593 5 331 "OOOEEOO" := by unfold Path; decide +kernel
  rw [show X (103+128*q) = 311+384*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r07_103Y (q : Nat) :
    Path (Y (103+128*q)) 7 (197+243*q) 2 7 "OEOEEEE" := by
  have book : Path 2801 7 197 2 7 "OEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (103+128*q) = 2801+3456*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r08_159X (q : Nat) :
    Path (X (159+256*q)) 8 (1367+2187*q) 6 761 "OOOOOEEO" := by
  have book : Path 479 8 1367 6 761 "OOOOOEEO" := by unfold Path; decide +kernel
  rw [show X (159+256*q) = 479+768*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r08_159Y (q : Nat) :
    Path (Y (159+256*q)) 8 (455+729*q) 3 29 "OEOOEEEE" := by
  have book : Path 4313 8 455 3 29 "OEOOEEEE" := by unfold Path; decide +kernel
  rw [show Y (159+256*q) = 4313+6912*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r08_251X (q : Nat) :
    Path (X (251+256*q)) 8 (719+729*q) 5 599 "OOEEOEOO" := by
  have book : Path 755 8 719 5 599 "OOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (251+256*q) = 755+768*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r08_251Y (q : Nat) :
    Path (Y (251+256*q)) 8 (239+243*q) 2 11 "OEEOEEEE" := by
  have book : Path 6797 8 239 2 11 "OEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (251+256*q) = 6797+6912*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_16X (q : Nat) :
    Path (X (16+512*q)) 9 (26+729*q) 5 1162 "EOEOOEEOO" := by
  have book : Path 50 9 26 5 1162 "EOEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (16+512*q) = 50+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_16Y (q : Nat) :
    Path (Y (16+512*q)) 9 (8+243*q) 2 28 "EEOEOEEEE" := by
  have book : Path 452 9 8 2 28 "EEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (16+512*q) = 452+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_87X (q : Nat) :
    Path (X (87+512*q)) 9 (377+2187*q) 6 1297 "OOOEOEEOO" := by
  have book : Path 263 9 377 6 1297 "OOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (87+512*q) = 263+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_87Y (q : Nat) :
    Path (Y (87+512*q)) 9 (125+729*q) 3 37 "OEOEOEEEE" := by
  have book : Path 2369 9 125 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (87+512*q) = 2369+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_93X (q : Nat) :
    Path (X (93+512*q)) 9 (404+2187*q) 6 1999 "OEOOEEOOO" := by
  have book : Path 281 9 404 6 1999 "OEOOEEOOO" := by unfold Path; decide +kernel
  rw [show X (93+512*q) = 281+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_93Y (q : Nat) :
    Path (Y (93+512*q)) 9 (134+729*q) 3 271 "OOEEEEEEO" := by
  have book : Path 2531 9 134 3 271 "OOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (93+512*q) = 2531+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_167X (q : Nat) :
    Path (X (167+512*q)) 9 (719+2187*q) 6 1441 "OOOEEOEOO" := by
  have book : Path 503 9 719 6 1441 "OOOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (167+512*q) = 503+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_167Y (q : Nat) :
    Path (Y (167+512*q)) 9 (239+729*q) 3 85 "OEOEEEOEE" := by
  have book : Path 4529 9 239 3 85 "OEOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (167+512*q) = 4529+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_205X (q : Nat) :
    Path (X (205+512*q)) 9 (881+2187*q) 6 1279 "OEOOOOEEO" := by
  have book : Path 617 9 881 6 1279 "OEOOOOEEO" := by unfold Path; decide +kernel
  rw [show X (205+512*q) = 617+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_205Y (q : Nat) :
    Path (Y (205+512*q)) 9 (293+729*q) 3 31 "OOEEOEEEE" := by
  have book : Path 5555 9 293 3 31 "OOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (205+512*q) = 5555+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_256X (q : Nat) :
    Path (X (256+512*q)) 9 (368+729*q) 5 1306 "EOEOEOEOO" := by
  have book : Path 770 9 368 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (256+512*q) = 770+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_256Y (q : Nat) :
    Path (Y (256+512*q)) 9 (122+243*q) 2 76 "EEOEEEOEE" := by
  have book : Path 6932 9 122 2 76 "EEOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (256+512*q) = 6932+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_332X (q : Nat) :
    Path (X (332+512*q)) 9 (476+729*q) 5 1198 "EOOEEOEOO" := by
  have book : Path 998 9 476 5 1198 "EOOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (332+512*q) = 998+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_332Y (q : Nat) :
    Path (Y (332+512*q)) 9 (158+243*q) 2 40 "EEEOOEEEE" := by
  have book : Path 8984 9 158 2 40 "EEEOOEEEE" := by unfold Path; decide +kernel
  rw [show Y (332+512*q) = 8984+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r09_483X (q : Nat) :
    Path (X (483+512*q)) 9 (2069+2187*q) 6 1549 "OOEOEOEOO" := by
  have book : Path 1451 9 2069 6 1549 "OOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (483+512*q) = 1451+1536*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r09_483Y (q : Nat) :
    Path (Y (483+512*q)) 9 (689+729*q) 3 121 "OEEEOEOEE" := by
  have book : Path 13061 9 689 3 121 "OEEEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (483+512*q) = 13061+13824*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_31X (q : Nat) :
    Path (X (31+1024*q)) 10 (206+6561*q) 7 3179 "OOOOOEEEOO" := by
  have book : Path 95 10 206 7 3179 "OOOOOEEEOO" := by unfold Path; decide +kernel
  rw [show X (31+1024*q) = 95+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_31Y (q : Nat) :
    Path (Y (31+1024*q)) 10 (68+2187*q) 4 215 "OEOOEEEOEE" := by
  have book : Path 857 10 68 4 215 "OEOOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (31+1024*q) = 857+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_61X (q : Nat) :
    Path (X (61+1024*q)) 10 (134+2187*q) 6 2351 "OEOOEOEEOO" := by
  have book : Path 185 10 134 6 2351 "OEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (61+1024*q) = 185+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_61Y (q : Nat) :
    Path (Y (61+1024*q)) 10 (44+729*q) 3 47 "OOEEEOEEEE" := by
  have book : Path 1667 10 44 3 47 "OOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (61+1024*q) = 1667+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_96X (q : Nat) :
    Path (X (96+1024*q)) 10 (71+729*q) 5 2234 "EOEOEEOEOO" := by
  have book : Path 290 10 71 5 2234 "EOEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (96+1024*q) = 290+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_96Y (q : Nat) :
    Path (Y (96+1024*q)) 10 (23+243*q) 2 44 "EEOEEOEEEE" := by
  have book : Path 2612 10 23 2 44 "EEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (96+1024*q) = 2612+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_259X (q : Nat) :
    Path (X (259+1024*q)) 10 (557+2187*q) 6 2477 "OOEOEEOEOO" := by
  have book : Path 779 10 557 6 2477 "OOEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (259+1024*q) = 779+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_259Y (q : Nat) :
    Path (Y (259+1024*q)) 10 (185+729*q) 3 89 "OEEEOOEEEE" := by
  have book : Path 7013 10 185 3 89 "OEEEOOEEEE" := by unfold Path; decide +kernel
  rw [show Y (259+1024*q) = 7013+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_260X (q : Nat) :
    Path (X (260+1024*q)) 10 (62+243*q) 4 146 "EOOOEOEEEE" := by
  have book : Path 782 10 62 4 146 "EOOOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (260+1024*q) = 782+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_260Y (q : Nat) :
    Path (Y (260+1024*q)) 10 (188+729*q) 3 2432 "EEEEEEEOOO" := by
  have book : Path 7040 10 188 3 2432 "EEEEEEEOOO" := by unfold Path; decide +kernel
  rw [show Y (260+1024*q) = 7040+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_290X (q : Nat) :
    Path (X (290+1024*q)) 10 (71+243*q) 4 2072 "EEEOEEOEOO" := by
  have book : Path 872 10 71 4 2072 "EEEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (290+1024*q) = 872+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_290Y (q : Nat) :
    Path (Y (290+1024*q)) 10 (23+81*q) 1 2 "EOEEEEEEEE" := by
  have book : Path 7850 10 23 1 2 "EOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (290+1024*q) = 7850+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_488X (q : Nat) :
    Path (X (488+1024*q)) 10 (350+729*q) 5 2162 "EOEEOOEEOO" := by
  have book : Path 1466 10 350 5 2162 "EOEEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (488+1024*q) = 1466+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_488Y (q : Nat) :
    Path (Y (488+1024*q)) 10 (116+243*q) 2 20 "EEOOEEEEEE" := by
  have book : Path 13196 10 116 2 20 "EEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (488+1024*q) = 13196+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_503X (q : Nat) :
    Path (X (503+1024*q)) 10 (3230+6561*q) 7 2963 "OOOEOOOEEO" := by
  have book : Path 1511 10 3230 7 2963 "OOOEOOOEEO" := by unfold Path; decide +kernel
  rw [show X (503+1024*q) = 1511+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_503Y (q : Nat) :
    Path (Y (503+1024*q)) 10 (1076+2187*q) 4 143 "OEOEOOEEEE" := by
  have book : Path 13601 10 1076 4 143 "OEOEOOEEEE" := by unfold Path; decide +kernel
  rw [show Y (503+1024*q) = 13601+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_731X (q : Nat) :
    Path (X (731+1024*q)) 10 (1565+2187*q) 6 2405 "OOEEOOEEOO" := by
  have book : Path 2195 10 1565 6 2405 "OOEEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (731+1024*q) = 2195+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_731Y (q : Nat) :
    Path (Y (731+1024*q)) 10 (521+729*q) 3 65 "OEEOEOEEEE" := by
  have book : Path 19757 10 521 3 65 "OEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (731+1024*q) = 19757+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_752X (q : Nat) :
    Path (X (752+1024*q)) 10 (1610+2187*q) 6 2558 "EOEOOOOEEO" := by
  have book : Path 2258 10 1610 6 2558 "EOEOOOOEEO" := by unfold Path; decide +kernel
  rw [show X (752+1024*q) = 2258+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_752Y (q : Nat) :
    Path (Y (752+1024*q)) 10 (536+729*q) 3 116 "EEOEOOEEEE" := by
  have book : Path 20324 10 536 3 116 "EEOEOOEEEE" := by unfold Path; decide +kernel
  rw [show Y (752+1024*q) = 20324+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_891X (q : Nat) :
    Path (X (891+1024*q)) 10 (1907+2187*q) 6 2693 "OOEEOEOEOO" := by
  have book : Path 2675 10 1907 6 2693 "OOEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (891+1024*q) = 2675+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_891Y (q : Nat) :
    Path (Y (891+1024*q)) 10 (635+729*q) 3 161 "OEEOEEEOEE" := by
  have book : Path 24077 10 635 3 161 "OEEOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (891+1024*q) = 24077+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

private theorem r10_967X (q : Nat) :
    Path (X (967+1024*q)) 10 (2069+2187*q) 6 2369 "OOOEEEOEOO" := by
  have book : Path 2903 10 2069 6 2369 "OOOEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (967+1024*q) = 2903+3072*q by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

private theorem r10_967Y (q : Nat) :
    Path (Y (967+1024*q)) 10 (689+729*q) 3 53 "OEOEEOEEEE" := by
  have book : Path 26129 10 689 3 53 "OEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (967+1024*q) = 26129+27648*q by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

theorem prefixBooks {a s : Nat} {rev : Bool} (pre : Prefix a s rev) :
    ∃ (k sx sy Bx By : Nat) (wx wy : String),
      Path (X a) k (if rev then s else 3*s+2) sx Bx wx ∧
        Path (Y a) k (if rev then 3*s+2 else s) sy By wy := by
  cases pre with
  | r05_19 q =>
    refine ⟨5, 4, 1, 85, 1,
      "OOEOO", "OEEEE", ?_, ?_⟩
    · change Path (X (19+32*q)) 5 (3*(50+81*q)+2) 4 85 "OOEOO"
      rw [show 3*(50+81*q)+2 = 152+243*q by omega]
      exact r05_19X q
    · change Path (Y (19+32*q)) 5 (50+81*q) 1 1 "OEEEE"
      exact r05_19Y q
  | r05_20 q =>
    refine ⟨5, 4, 1, 130, 16,
      "EOOOO", "EEEEO", ?_, ?_⟩
    · change Path (X (20+32*q)) 5 (3*(53+81*q)+2) 4 130 "EOOOO"
      rw [show 3*(53+81*q)+2 = 161+243*q by omega]
      exact r05_20X q
    · change Path (Y (20+32*q)) 5 (53+81*q) 1 16 "EEEEO"
      exact r05_20Y q
  | r07_35 q =>
    refine ⟨7, 5, 2, 367, 19,
      "OOEOEOO", "OEEEOEE", ?_, ?_⟩
    · change Path (X (35+128*q)) 7 (3*(68+243*q)+2) 5 367 "OOEOEOO"
      rw [show 3*(68+243*q)+2 = 206+729*q by omega]
      exact r07_35X q
    · change Path (Y (35+128*q)) 7 (68+243*q) 2 19 "OEEEOEE"
      exact r07_35Y q
  | r07_64 q =>
    refine ⟨7, 4, 1, 286, 4,
      "EOEOEOO", "EEOEEEE", ?_, ?_⟩
    · change Path (X (64+128*q)) 7 (3*(41+81*q)+2) 4 286 "EOEOEOO"
      rw [show 3*(41+81*q)+2 = 125+243*q by omega]
      exact r07_64X q
    · change Path (Y (64+128*q)) 7 (41+81*q) 1 4 "EEOEEEE"
      exact r07_64Y q
  | r07_103 q =>
    refine ⟨7, 5, 2, 331, 7,
      "OOOEEOO", "OEOEEEE", ?_, ?_⟩
    · change Path (X (103+128*q)) 7 (3*(197+243*q)+2) 5 331 "OOOEEOO"
      rw [show 3*(197+243*q)+2 = 593+729*q by omega]
      exact r07_103X q
    · change Path (Y (103+128*q)) 7 (197+243*q) 2 7 "OEOEEEE"
      exact r07_103Y q
  | r08_159 q =>
    refine ⟨8, 6, 3, 761, 29,
      "OOOOOEEO", "OEOOEEEE", ?_, ?_⟩
    · change Path (X (159+256*q)) 8 (3*(455+729*q)+2) 6 761 "OOOOOEEO"
      rw [show 3*(455+729*q)+2 = 1367+2187*q by omega]
      exact r08_159X q
    · change Path (Y (159+256*q)) 8 (455+729*q) 3 29 "OEOOEEEE"
      exact r08_159Y q
  | r08_251 q =>
    refine ⟨8, 5, 2, 599, 11,
      "OOEEOEOO", "OEEOEEEE", ?_, ?_⟩
    · change Path (X (251+256*q)) 8 (3*(239+243*q)+2) 5 599 "OOEEOEOO"
      rw [show 3*(239+243*q)+2 = 719+729*q by omega]
      exact r08_251X q
    · change Path (Y (251+256*q)) 8 (239+243*q) 2 11 "OEEOEEEE"
      exact r08_251Y q
  | r09_16 q =>
    refine ⟨9, 5, 2, 1162, 28,
      "EOEOOEEOO", "EEOEOEEEE", ?_, ?_⟩
    · change Path (X (16+512*q)) 9 (3*(8+243*q)+2) 5 1162 "EOEOOEEOO"
      rw [show 3*(8+243*q)+2 = 26+729*q by omega]
      exact r09_16X q
    · change Path (Y (16+512*q)) 9 (8+243*q) 2 28 "EEOEOEEEE"
      exact r09_16Y q
  | r09_87 q =>
    refine ⟨9, 6, 3, 1297, 37,
      "OOOEOEEOO", "OEOEOEEEE", ?_, ?_⟩
    · change Path (X (87+512*q)) 9 (3*(125+729*q)+2) 6 1297 "OOOEOEEOO"
      rw [show 3*(125+729*q)+2 = 377+2187*q by omega]
      exact r09_87X q
    · change Path (Y (87+512*q)) 9 (125+729*q) 3 37 "OEOEOEEEE"
      exact r09_87Y q
  | r09_93 q =>
    refine ⟨9, 6, 3, 1999, 271,
      "OEOOEEOOO", "OOEEEEEEO", ?_, ?_⟩
    · change Path (X (93+512*q)) 9 (3*(134+729*q)+2) 6 1999 "OEOOEEOOO"
      rw [show 3*(134+729*q)+2 = 404+2187*q by omega]
      exact r09_93X q
    · change Path (Y (93+512*q)) 9 (134+729*q) 3 271 "OOEEEEEEO"
      exact r09_93Y q
  | r09_167 q =>
    refine ⟨9, 6, 3, 1441, 85,
      "OOOEEOEOO", "OEOEEEOEE", ?_, ?_⟩
    · change Path (X (167+512*q)) 9 (3*(239+729*q)+2) 6 1441 "OOOEEOEOO"
      rw [show 3*(239+729*q)+2 = 719+2187*q by omega]
      exact r09_167X q
    · change Path (Y (167+512*q)) 9 (239+729*q) 3 85 "OEOEEEOEE"
      exact r09_167Y q
  | r09_205 q =>
    refine ⟨9, 6, 3, 1279, 31,
      "OEOOOOEEO", "OOEEOEEEE", ?_, ?_⟩
    · change Path (X (205+512*q)) 9 (3*(293+729*q)+2) 6 1279 "OEOOOOEEO"
      rw [show 3*(293+729*q)+2 = 881+2187*q by omega]
      exact r09_205X q
    · change Path (Y (205+512*q)) 9 (293+729*q) 3 31 "OOEEOEEEE"
      exact r09_205Y q
  | r09_256 q =>
    refine ⟨9, 5, 2, 1306, 76,
      "EOEOEOEOO", "EEOEEEOEE", ?_, ?_⟩
    · change Path (X (256+512*q)) 9 (3*(122+243*q)+2) 5 1306 "EOEOEOEOO"
      rw [show 3*(122+243*q)+2 = 368+729*q by omega]
      exact r09_256X q
    · change Path (Y (256+512*q)) 9 (122+243*q) 2 76 "EEOEEEOEE"
      exact r09_256Y q
  | r09_332 q =>
    refine ⟨9, 5, 2, 1198, 40,
      "EOOEEOEOO", "EEEOOEEEE", ?_, ?_⟩
    · change Path (X (332+512*q)) 9 (3*(158+243*q)+2) 5 1198 "EOOEEOEOO"
      rw [show 3*(158+243*q)+2 = 476+729*q by omega]
      exact r09_332X q
    · change Path (Y (332+512*q)) 9 (158+243*q) 2 40 "EEEOOEEEE"
      exact r09_332Y q
  | r09_483 q =>
    refine ⟨9, 6, 3, 1549, 121,
      "OOEOEOEOO", "OEEEOEOEE", ?_, ?_⟩
    · change Path (X (483+512*q)) 9 (3*(689+729*q)+2) 6 1549 "OOEOEOEOO"
      rw [show 3*(689+729*q)+2 = 2069+2187*q by omega]
      exact r09_483X q
    · change Path (Y (483+512*q)) 9 (689+729*q) 3 121 "OEEEOEOEE"
      exact r09_483Y q
  | r10_31 q =>
    refine ⟨10, 7, 4, 3179, 215,
      "OOOOOEEEOO", "OEOOEEEOEE", ?_, ?_⟩
    · change Path (X (31+1024*q)) 10 (3*(68+2187*q)+2) 7 3179 "OOOOOEEEOO"
      rw [show 3*(68+2187*q)+2 = 206+6561*q by omega]
      exact r10_31X q
    · change Path (Y (31+1024*q)) 10 (68+2187*q) 4 215 "OEOOEEEOEE"
      exact r10_31Y q
  | r10_61 q =>
    refine ⟨10, 6, 3, 2351, 47,
      "OEOOEOEEOO", "OOEEEOEEEE", ?_, ?_⟩
    · change Path (X (61+1024*q)) 10 (3*(44+729*q)+2) 6 2351 "OEOOEOEEOO"
      rw [show 3*(44+729*q)+2 = 134+2187*q by omega]
      exact r10_61X q
    · change Path (Y (61+1024*q)) 10 (44+729*q) 3 47 "OOEEEOEEEE"
      exact r10_61Y q
  | r10_96 q =>
    refine ⟨10, 5, 2, 2234, 44,
      "EOEOEEOEOO", "EEOEEOEEEE", ?_, ?_⟩
    · change Path (X (96+1024*q)) 10 (3*(23+243*q)+2) 5 2234 "EOEOEEOEOO"
      rw [show 3*(23+243*q)+2 = 71+729*q by omega]
      exact r10_96X q
    · change Path (Y (96+1024*q)) 10 (23+243*q) 2 44 "EEOEEOEEEE"
      exact r10_96Y q
  | r10_259 q =>
    refine ⟨10, 6, 3, 2477, 89,
      "OOEOEEOEOO", "OEEEOOEEEE", ?_, ?_⟩
    · change Path (X (259+1024*q)) 10 (3*(185+729*q)+2) 6 2477 "OOEOEEOEOO"
      rw [show 3*(185+729*q)+2 = 557+2187*q by omega]
      exact r10_259X q
    · change Path (Y (259+1024*q)) 10 (185+729*q) 3 89 "OEEEOOEEEE"
      exact r10_259Y q
  | r10_260 q =>
    refine ⟨10, 4, 3, 146, 2432,
      "EOOOEOEEEE", "EEEEEEEOOO", ?_, ?_⟩
    · change Path (X (260+1024*q)) 10 (62+243*q) 4 146 "EOOOEOEEEE"
      exact r10_260X q
    · change Path (Y (260+1024*q)) 10 (3*(62+243*q)+2) 3 2432 "EEEEEEEOOO"
      rw [show 3*(62+243*q)+2 = 188+729*q by omega]
      exact r10_260Y q
  | r10_290 q =>
    refine ⟨10, 4, 1, 2072, 2,
      "EEEOEEOEOO", "EOEEEEEEEE", ?_, ?_⟩
    · change Path (X (290+1024*q)) 10 (3*(23+81*q)+2) 4 2072 "EEEOEEOEOO"
      rw [show 3*(23+81*q)+2 = 71+243*q by omega]
      exact r10_290X q
    · change Path (Y (290+1024*q)) 10 (23+81*q) 1 2 "EOEEEEEEEE"
      exact r10_290Y q
  | r10_488 q =>
    refine ⟨10, 5, 2, 2162, 20,
      "EOEEOOEEOO", "EEOOEEEEEE", ?_, ?_⟩
    · change Path (X (488+1024*q)) 10 (3*(116+243*q)+2) 5 2162 "EOEEOOEEOO"
      rw [show 3*(116+243*q)+2 = 350+729*q by omega]
      exact r10_488X q
    · change Path (Y (488+1024*q)) 10 (116+243*q) 2 20 "EEOOEEEEEE"
      exact r10_488Y q
  | r10_503 q =>
    refine ⟨10, 7, 4, 2963, 143,
      "OOOEOOOEEO", "OEOEOOEEEE", ?_, ?_⟩
    · change Path (X (503+1024*q)) 10 (3*(1076+2187*q)+2) 7 2963 "OOOEOOOEEO"
      rw [show 3*(1076+2187*q)+2 = 3230+6561*q by omega]
      exact r10_503X q
    · change Path (Y (503+1024*q)) 10 (1076+2187*q) 4 143 "OEOEOOEEEE"
      exact r10_503Y q
  | r10_731 q =>
    refine ⟨10, 6, 3, 2405, 65,
      "OOEEOOEEOO", "OEEOEOEEEE", ?_, ?_⟩
    · change Path (X (731+1024*q)) 10 (3*(521+729*q)+2) 6 2405 "OOEEOOEEOO"
      rw [show 3*(521+729*q)+2 = 1565+2187*q by omega]
      exact r10_731X q
    · change Path (Y (731+1024*q)) 10 (521+729*q) 3 65 "OEEOEOEEEE"
      exact r10_731Y q
  | r10_752 q =>
    refine ⟨10, 6, 3, 2558, 116,
      "EOEOOOOEEO", "EEOEOOEEEE", ?_, ?_⟩
    · change Path (X (752+1024*q)) 10 (3*(536+729*q)+2) 6 2558 "EOEOOOOEEO"
      rw [show 3*(536+729*q)+2 = 1610+2187*q by omega]
      exact r10_752X q
    · change Path (Y (752+1024*q)) 10 (536+729*q) 3 116 "EEOEOOEEEE"
      exact r10_752Y q
  | r10_891 q =>
    refine ⟨10, 6, 3, 2693, 161,
      "OOEEOEOEOO", "OEEOEEEOEE", ?_, ?_⟩
    · change Path (X (891+1024*q)) 10 (3*(635+729*q)+2) 6 2693 "OOEEOEOEOO"
      rw [show 3*(635+729*q)+2 = 1907+2187*q by omega]
      exact r10_891X q
    · change Path (Y (891+1024*q)) 10 (635+729*q) 3 161 "OEEOEEEOEE"
      exact r10_891Y q
  | r10_967 q =>
    refine ⟨10, 6, 3, 2369, 53,
      "OOOEEEOEOO", "OEOEEOEEEE", ?_, ?_⟩
    · change Path (X (967+1024*q)) 10 (3*(689+729*q)+2) 6 2369 "OOOEEEOEOO"
      rw [show 3*(689+729*q)+2 = 2069+2187*q by omega]
      exact r10_967X q
    · change Path (Y (967+1024*q)) 10 (689+729*q) 3 53 "OEOEEOEEEE"
      exact r10_967Y q

theorem prefixExterior {a s : Nat} {rev : Bool} (pre : Prefix a s rev) :
    LowRank a ∧ ¬8192∣a+1 ∧ ¬Fusion701Pruned.NeighborGuard a ∧ ¬Removed a := by
  cases pre with
  | r05_19 q =>
    refine ⟨⟨0, 21+32*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r05_20 q =>
    refine ⟨⟨1, 11+16*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r07_35 q =>
    refine ⟨⟨0, 37+128*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r07_64 q =>
    refine ⟨⟨1, 33+64*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r07_103 q =>
    refine ⟨⟨0, 105+128*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r08_159 q =>
    refine ⟨⟨0, 161+256*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r08_251 q =>
    refine ⟨⟨0, 253+256*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_16 q =>
    refine ⟨⟨1, 9+256*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_87 q =>
    refine ⟨⟨0, 89+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_93 q =>
    refine ⟨⟨0, 95+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_167 q =>
    refine ⟨⟨0, 169+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_205 q =>
    refine ⟨⟨0, 207+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_256 q =>
    refine ⟨⟨1, 129+256*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_332 q =>
    refine ⟨⟨1, 167+256*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r09_483 q =>
    refine ⟨⟨0, 485+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_31 q =>
    refine ⟨⟨0, 33+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_61 q =>
    refine ⟨⟨0, 63+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_96 q =>
    refine ⟨⟨1, 49+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_259 q =>
    refine ⟨⟨0, 261+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_260 q =>
    refine ⟨⟨1, 131+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_290 q =>
    refine ⟨⟨2, 73+256*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_488 q =>
    refine ⟨⟨1, 245+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_503 q =>
    refine ⟨⟨0, 505+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_731 q =>
    refine ⟨⟨0, 733+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_752 q =>
    refine ⟨⟨1, 377+512*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_891 q =>
    refine ⟨⟨0, 893+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega
  | r10_967 q =>
    refine ⟨⟨0, 969+1024*q, by decide, by omega, by omega⟩,
      ?_, noNeighbors (by intro b eq; constructor <;> omega)
        (by intro b eq; constructor <;> omega), notRemoved (by omega)⟩
    rintro ⟨m, hm⟩
    omega

theorem prefixEligible_iff {a s rev} (pre : Prefix a s rev) :
    Eligible0 a ↔ ¬3 ∣ a+1 := by
  obtain ⟨_, reserve, neighbors, _⟩ := prefixExterior pre
  exact ⟨fun el => el.1, fun ternary => ⟨ternary, reserve, neighbors⟩⟩

def Direct (a : Nat) : Prop :=
  ∃ (s : Nat) (rev : Bool) (h c : Nat),
    Prefix a s rev ∧ s+1=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3

theorem directBooks {a : Nat} (hit : Direct a) :
    ∃ z j sx sy Bx By, Book (X a) j z sx Bx ∧ Book (Y a) j z sy By := by
  obtain ⟨s, rev, h, c, pre, entry, odd, phase⟩ := hit
  obtain ⟨k, sx, sy, Bx, By, wx, wy, px, py⟩ := prefixBooks pre
  obtain ⟨tailX, tailY⟩ := suffixBooks entry odd phase
  cases rev with
  | false =>
    change Path (X a) k (3*s+2) sx Bx wx at px
    change Path (Y a) k s sy By wy at py
    exact ⟨_, _, _, _, _, _, compose (fromPath px) tailX, compose (fromPath py) tailY⟩
  | true =>
    change Path (X a) k s sx Bx wx at px
    change Path (Y a) k (3*s+2) sy By wy at py
    exact ⟨_, _, _, _, _, _, compose (fromPath px) tailY, compose (fromPath py) tailX⟩

theorem transfer : ∀ a, Direct a → Transfer a := by
  intro a hit hx
  obtain ⟨z, j, sx, sy, Bx, By, bx, by_⟩ := directBooks hit
  have reached := (converges_shift (X a) j).mpr hx
  rw [bx.1] at reached
  apply (converges_shift (Y a) j).mp
  rwa [by_.1]

theorem freshFamily (r : Nat) :
    Direct (19+384*r) ∧ LowRank (19+384*r) ∧ Eligible0 (19+384*r) ∧
      ¬ Removed (19+384*r) := by
  have pre := Prefix.r05_19 (12*r)
  rw [show 19+32*(12*r)=19+384*r by omega] at pre
  obtain ⟨rank, _, _, fresh⟩ := prefixExterior pre
  have eligible := (prefixEligible_iff pre).mpr (by rintro ⟨m, hm⟩; omega)
  refine ⟨⟨50+81*(12*r), false, 0, 51+81*(12*r), pre, ?_, ?_, ?_⟩,
    rank, eligible, fresh⟩ <;> omega

theorem fresh19 : Direct 19 ∧ LowRank 19 ∧ Eligible0 19 ∧ ¬ Removed 19 :=
  freshFamily 0

end Base0Direct27
