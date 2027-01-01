import NexoChain45
namespace NexoJump65
open CollatzCharacterBridge.CoberturaInverted NexoMatch42 NexoBase43
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
def ax (m : Nat) := 3*(row m).1*2^64
def ay (n : Nat) := 27*(row n).1*2^64
def bx (m : Nat) := X ((row m).1*14554241653716343095+(row m).2)
def by0 (n : Nat) := Y ((row n).1*14554241653716343095+(row n).2)
def ok (n m s t : Nat) := decide (
  ay n = 2^s*(ay n/2^s) ∧ ax m = 2^t*(ax m/2^t) ∧
  orbit (by0 n) s = orbit (bx m) t ∧
  3^(oddCount (by0 n) s)*(ay n/2^s) = 3^(oddCount (bx m) t)*(ax m/2^t))
theorem jump (n m s t : Nat) (h : ok n m s t = true) (z : Nat) :
    orbit (Y (label v n z)) s = orbit (X (label v m z)) t := by
  unfold ok at h
  obtain ⟨hy,hx,e,c⟩ := of_decide_eq_true h
  have a : Y (label v n z) = by0 n + ay n * K2Period.quotient z := by
    unfold Y label v by0 ay
    unfold Y
    ring
  have b : X (label v m z) = bx m + ax m * K2Period.quotient z := by
    unfold X label v bx ax
    unfold X
    ring
  rw [a,b,hy,hx,Nat.mul_assoc (2^s),Nat.mul_assoc (2^t),
    (R370Cut149.liftOrbit s _ _).2,(R370Cut149.liftOrbit t _ _).2,e,
    ← Nat.mul_assoc,← Nat.mul_assoc,c]
theorem hit0 : ok 1 8 255 223 = true := by decide +kernel
theorem hit1 : ok 31 37 230 178 = true := by decide +kernel
theorem hit2 : ok 39 46 143 114 = true := by decide +kernel
theorem hit3 : ok 57 64 274 222 = true := by decide +kernel
theorem hit4 : ok 66 69 148 138 = true := by decide +kernel
theorem hit5 : ok 79 87 195 139 = true := by decide +kernel
theorem hit6 : ok 90 92 257 224 = true := by decide +kernel
theorem hit7 : ok 108 109 11 7 = true := by decide +kernel
theorem hit8 : ok 112 114 24 0 = true := by decide +kernel
theorem hit9 : ok 117 119 67 47 = true := by decide +kernel
theorem hit10 : ok 132 137 152 97 = true := by decide +kernel
theorem hit11 : ok 152 154 100 84 = true := by decide +kernel
theorem hit12 : ok 161 163 44 26 = true := by decide +kernel
theorem hit13 : ok 166 171 228 200 = true := by decide +kernel
theorem hit14 : ok 182 183 98 86 = true := by decide +kernel
theorem hit15 : ok 201 205 96 69 = true := by decide +kernel
theorem hit16 : ok 207 208 20 18 = true := by decide +kernel
theorem hit17 : ok 241 247 263 225 = true := by decide +kernel
theorem hit18 : ok 249 250 60 53 = true := by decide +kernel
theorem hit19 : ok 254 255 8 0 = true := by decide +kernel
theorem hit20 : ok 266 268 14 0 = true := by decide +kernel
theorem hit21 : ok 272 281 290 216 = true := by decide +kernel
theorem hit22 : ok 296 299 50 38 = true := by decide +kernel
theorem hit23 : ok 308 312 176 153 = true := by decide +kernel
theorem hit24 : ok 318 322 104 86 = true := by decide +kernel
theorem hit25 : ok 324 325 10 0 = true := by decide +kernel
theorem hit26 : ok 336 337 6 0 = true := by decide +kernel
theorem hit27 : ok 338 344 104 71 = true := by decide +kernel
theorem hit28 : ok 347 348 110 107 = true := by decide +kernel
theorem hit29 : ok 365 368 107 83 = true := by decide +kernel
theorem hit30 : ok 370 379 308 249 = true := by decide +kernel
theorem hit31 : ok 385 386 303 300 = true := by decide +kernel
theorem hit32 : ok 388 400 303 231 = true := by decide +kernel
theorem hit33 : ok 402 404 63 53 = true := by decide +kernel
theorem hit34 : ok 407 409 306 302 = true := by decide +kernel
theorem hit35 : ok 420 421 53 51 = true := by decide +kernel
theorem hit36 : ok 430 439 278 232 = true := by decide +kernel
theorem hit37 : ok 441 442 109 106 = true := by decide +kernel
theorem hit38 : ok 447 458 162 89 = true := by decide +kernel
theorem hit39 : ok 478 480 94 87 = true := by decide +kernel
theorem hit40 : ok 483 486 67 44 = true := by decide +kernel
theorem hit41 : ok 488 493 176 146 = true := by decide +kernel
theorem hit42 : ok 522 523 43 38 = true := by decide +kernel
theorem hit43 : ok 530 534 101 67 = true := by decide +kernel
theorem hit44 : ok 556 557 78 60 = true := by decide +kernel
theorem hit45 : ok 560 567 247 207 = true := by decide +kernel
theorem hit46 : ok 568 574 279 246 = true := by decide +kernel
theorem hit47 : ok 593 601 199 162 = true := by decide +kernel
theorem hit48 : ok 605 619 310 214 = true := by decide +kernel
theorem hit49 : ok 623 624 55 50 = true := by decide +kernel
theorem hit50 : ok 628 630 41 28 = true := by decide +kernel
theorem hit51 : ok 636 637 10 6 = true := by decide +kernel
theorem hit52 : ok 646 647 45 42 = true := by decide +kernel
theorem hit53 : ok 655 657 265 247 = true := by decide +kernel
theorem hit54 : ok 659 661 55 50 = true := by decide +kernel
theorem hit55 : ok 663 667 110 96 = true := by decide +kernel
theorem hit56 : ok 680 682 283 274 = true := by decide +kernel
theorem hit57 : ok 685 693 259 220 = true := by decide +kernel
theorem hit58 : ok 695 703 277 200 = true := by decide +kernel
theorem hit59 : ok 705 711 218 185 = true := by decide +kernel
theorem hit60 : ok 720 734 320 209 = true := by decide +kernel
theorem hit61 : ok 737 738 6 0 = true := by decide +kernel
theorem hit62 : ok 741 742 51 49 = true := by decide +kernel
theorem hit63 : ok 747 755 124 85 = true := by decide +kernel
theorem hit64 : ok 761 764 57 42 = true := by decide +kernel
theorem hit65 : ok 773 774 12 10 = true := by decide +kernel
theorem hit66 : ok 776 777 17 6 = true := by decide +kernel
theorem hit67 : ok 783 784 28 21 = true := by decide +kernel
theorem hit68 : ok 789 798 62 19 = true := by decide +kernel
theorem hit69 : ok 810 811 26 21 = true := by decide +kernel
end NexoJump65
