import Mer459
import Mer458
import Mer451

namespace Mer460
open Mer453 Mer454 Mer455 Mer459

structure Cell (k t : Nat) where
  val : Nat
  eq : val = S B k t

def initial (k : Nat) : Cell k 0 := ⟨1,(start _ _).symm⟩
def zero (t : Nat) : Cell 0 t := ⟨2^t,(zeroLevel _ _).symm⟩

def advance {k t : Nat} (a : Cell (k+1) t) (b : Cell k t)
    (hk : k+1≤8) (ht : t+1≤48) : Cell (k+1) (t+1) :=
  ⟨(a.val+B^h k t*b.val)%N B, by
    have wide : 2^(t+1)+1<B :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ht) 1)
        (by decide : 2^48+1<B)
    rw [a.eq,b.eq]
    exact (exactRec wide hk).symm⟩

def c8_0 : Cell 8 0 := initial 8
def c7_0 : Cell 7 0 := initial 7
def c8_1 : Cell 8 1 := advance c8_0 c7_0 (by decide) (by decide)
def c6_0 : Cell 6 0 := initial 6
def c7_1 : Cell 7 1 := advance c7_0 c6_0 (by decide) (by decide)
def c8_2 : Cell 8 2 := advance c8_1 c7_1 (by decide) (by decide)
def c5_0 : Cell 5 0 := initial 5
def c6_1 : Cell 6 1 := advance c6_0 c5_0 (by decide) (by decide)
def c7_2 : Cell 7 2 := advance c7_1 c6_1 (by decide) (by decide)
def c8_3 : Cell 8 3 := advance c8_2 c7_2 (by decide) (by decide)
def c4_0 : Cell 4 0 := initial 4
def c5_1 : Cell 5 1 := advance c5_0 c4_0 (by decide) (by decide)
def c6_2 : Cell 6 2 := advance c6_1 c5_1 (by decide) (by decide)
def c7_3 : Cell 7 3 := advance c7_2 c6_2 (by decide) (by decide)
def c8_4 : Cell 8 4 := advance c8_3 c7_3 (by decide) (by decide)
def c3_0 : Cell 3 0 := initial 3
def c4_1 : Cell 4 1 := advance c4_0 c3_0 (by decide) (by decide)
def c5_2 : Cell 5 2 := advance c5_1 c4_1 (by decide) (by decide)
def c6_3 : Cell 6 3 := advance c6_2 c5_2 (by decide) (by decide)
def c7_4 : Cell 7 4 := advance c7_3 c6_3 (by decide) (by decide)
def c8_5 : Cell 8 5 := advance c8_4 c7_4 (by decide) (by decide)
def c2_0 : Cell 2 0 := initial 2
def c3_1 : Cell 3 1 := advance c3_0 c2_0 (by decide) (by decide)
def c4_2 : Cell 4 2 := advance c4_1 c3_1 (by decide) (by decide)
def c5_3 : Cell 5 3 := advance c5_2 c4_2 (by decide) (by decide)
def c6_4 : Cell 6 4 := advance c6_3 c5_3 (by decide) (by decide)
def c7_5 : Cell 7 5 := advance c7_4 c6_4 (by decide) (by decide)
def c8_6 : Cell 8 6 := advance c8_5 c7_5 (by decide) (by decide)
def c1_0 : Cell 1 0 := initial 1
def c2_1 : Cell 2 1 := advance c2_0 c1_0 (by decide) (by decide)
def c3_2 : Cell 3 2 := advance c3_1 c2_1 (by decide) (by decide)
def c4_3 : Cell 4 3 := advance c4_2 c3_2 (by decide) (by decide)
def c5_4 : Cell 5 4 := advance c5_3 c4_3 (by decide) (by decide)
def c6_5 : Cell 6 5 := advance c6_4 c5_4 (by decide) (by decide)
def c7_6 : Cell 7 6 := advance c7_5 c6_5 (by decide) (by decide)
def c8_7 : Cell 8 7 := advance c8_6 c7_6 (by decide) (by decide)
def c0_0 : Cell 0 0 := initial 0
def c1_1 : Cell 1 1 := advance c1_0 c0_0 (by decide) (by decide)
def c2_2 : Cell 2 2 := advance c2_1 c1_1 (by decide) (by decide)
def c3_3 : Cell 3 3 := advance c3_2 c2_2 (by decide) (by decide)
def c4_4 : Cell 4 4 := advance c4_3 c3_3 (by decide) (by decide)
def c5_5 : Cell 5 5 := advance c5_4 c4_4 (by decide) (by decide)
def c6_6 : Cell 6 6 := advance c6_5 c5_5 (by decide) (by decide)
def c7_7 : Cell 7 7 := advance c7_6 c6_6 (by decide) (by decide)
def c8_8 : Cell 8 8 := advance c8_7 c7_7 (by decide) (by decide)
def c0_1 : Cell 0 1 := zero 1
def c1_2 : Cell 1 2 := advance c1_1 c0_1 (by decide) (by decide)
def c2_3 : Cell 2 3 := advance c2_2 c1_2 (by decide) (by decide)
def c3_4 : Cell 3 4 := advance c3_3 c2_3 (by decide) (by decide)
def c4_5 : Cell 4 5 := advance c4_4 c3_4 (by decide) (by decide)
def c5_6 : Cell 5 6 := advance c5_5 c4_5 (by decide) (by decide)
def c6_7 : Cell 6 7 := advance c6_6 c5_6 (by decide) (by decide)
def c7_8 : Cell 7 8 := advance c7_7 c6_7 (by decide) (by decide)
def c8_9 : Cell 8 9 := advance c8_8 c7_8 (by decide) (by decide)
def c0_2 : Cell 0 2 := zero 2
def c1_3 : Cell 1 3 := advance c1_2 c0_2 (by decide) (by decide)
def c2_4 : Cell 2 4 := advance c2_3 c1_3 (by decide) (by decide)
def c3_5 : Cell 3 5 := advance c3_4 c2_4 (by decide) (by decide)
def c4_6 : Cell 4 6 := advance c4_5 c3_5 (by decide) (by decide)
def c5_7 : Cell 5 7 := advance c5_6 c4_6 (by decide) (by decide)
def c6_8 : Cell 6 8 := advance c6_7 c5_7 (by decide) (by decide)
def c7_9 : Cell 7 9 := advance c7_8 c6_8 (by decide) (by decide)
def c8_10 : Cell 8 10 := advance c8_9 c7_9 (by decide) (by decide)
def c0_3 : Cell 0 3 := zero 3
def c1_4 : Cell 1 4 := advance c1_3 c0_3 (by decide) (by decide)
def c2_5 : Cell 2 5 := advance c2_4 c1_4 (by decide) (by decide)
def c3_6 : Cell 3 6 := advance c3_5 c2_5 (by decide) (by decide)
def c4_7 : Cell 4 7 := advance c4_6 c3_6 (by decide) (by decide)
def c5_8 : Cell 5 8 := advance c5_7 c4_7 (by decide) (by decide)
def c6_9 : Cell 6 9 := advance c6_8 c5_8 (by decide) (by decide)
def c7_10 : Cell 7 10 := advance c7_9 c6_9 (by decide) (by decide)
def c8_11 : Cell 8 11 := advance c8_10 c7_10 (by decide) (by decide)
def c0_4 : Cell 0 4 := zero 4
def c1_5 : Cell 1 5 := advance c1_4 c0_4 (by decide) (by decide)
def c2_6 : Cell 2 6 := advance c2_5 c1_5 (by decide) (by decide)
def c3_7 : Cell 3 7 := advance c3_6 c2_6 (by decide) (by decide)
def c4_8 : Cell 4 8 := advance c4_7 c3_7 (by decide) (by decide)
def c5_9 : Cell 5 9 := advance c5_8 c4_8 (by decide) (by decide)
def c6_10 : Cell 6 10 := advance c6_9 c5_9 (by decide) (by decide)
def c7_11 : Cell 7 11 := advance c7_10 c6_10 (by decide) (by decide)
def c8_12 : Cell 8 12 := advance c8_11 c7_11 (by decide) (by decide)
def c0_5 : Cell 0 5 := zero 5
def c1_6 : Cell 1 6 := advance c1_5 c0_5 (by decide) (by decide)
def c2_7 : Cell 2 7 := advance c2_6 c1_6 (by decide) (by decide)
def c3_8 : Cell 3 8 := advance c3_7 c2_7 (by decide) (by decide)
def c4_9 : Cell 4 9 := advance c4_8 c3_8 (by decide) (by decide)
def c5_10 : Cell 5 10 := advance c5_9 c4_9 (by decide) (by decide)
def c6_11 : Cell 6 11 := advance c6_10 c5_10 (by decide) (by decide)
def c7_12 : Cell 7 12 := advance c7_11 c6_11 (by decide) (by decide)
def c8_13 : Cell 8 13 := advance c8_12 c7_12 (by decide) (by decide)
def c0_6 : Cell 0 6 := zero 6
def c1_7 : Cell 1 7 := advance c1_6 c0_6 (by decide) (by decide)
def c2_8 : Cell 2 8 := advance c2_7 c1_7 (by decide) (by decide)
def c3_9 : Cell 3 9 := advance c3_8 c2_8 (by decide) (by decide)
def c4_10 : Cell 4 10 := advance c4_9 c3_9 (by decide) (by decide)
def c5_11 : Cell 5 11 := advance c5_10 c4_10 (by decide) (by decide)
def c6_12 : Cell 6 12 := advance c6_11 c5_11 (by decide) (by decide)
def c7_13 : Cell 7 13 := advance c7_12 c6_12 (by decide) (by decide)
def c8_14 : Cell 8 14 := advance c8_13 c7_13 (by decide) (by decide)
def c0_7 : Cell 0 7 := zero 7
def c1_8 : Cell 1 8 := advance c1_7 c0_7 (by decide) (by decide)
def c2_9 : Cell 2 9 := advance c2_8 c1_8 (by decide) (by decide)
def c3_10 : Cell 3 10 := advance c3_9 c2_9 (by decide) (by decide)
def c4_11 : Cell 4 11 := advance c4_10 c3_10 (by decide) (by decide)
def c5_12 : Cell 5 12 := advance c5_11 c4_11 (by decide) (by decide)
def c6_13 : Cell 6 13 := advance c6_12 c5_12 (by decide) (by decide)
def c7_14 : Cell 7 14 := advance c7_13 c6_13 (by decide) (by decide)
def c8_15 : Cell 8 15 := advance c8_14 c7_14 (by decide) (by decide)
def c0_8 : Cell 0 8 := zero 8
def c1_9 : Cell 1 9 := advance c1_8 c0_8 (by decide) (by decide)
def c2_10 : Cell 2 10 := advance c2_9 c1_9 (by decide) (by decide)
def c3_11 : Cell 3 11 := advance c3_10 c2_10 (by decide) (by decide)
def c4_12 : Cell 4 12 := advance c4_11 c3_11 (by decide) (by decide)
def c5_13 : Cell 5 13 := advance c5_12 c4_12 (by decide) (by decide)
def c6_14 : Cell 6 14 := advance c6_13 c5_13 (by decide) (by decide)
def c7_15 : Cell 7 15 := advance c7_14 c6_14 (by decide) (by decide)
def c8_16 : Cell 8 16 := advance c8_15 c7_15 (by decide) (by decide)
def c0_9 : Cell 0 9 := zero 9
def c1_10 : Cell 1 10 := advance c1_9 c0_9 (by decide) (by decide)
def c2_11 : Cell 2 11 := advance c2_10 c1_10 (by decide) (by decide)
def c3_12 : Cell 3 12 := advance c3_11 c2_11 (by decide) (by decide)
def c4_13 : Cell 4 13 := advance c4_12 c3_12 (by decide) (by decide)
def c5_14 : Cell 5 14 := advance c5_13 c4_13 (by decide) (by decide)
def c6_15 : Cell 6 15 := advance c6_14 c5_14 (by decide) (by decide)
def c7_16 : Cell 7 16 := advance c7_15 c6_15 (by decide) (by decide)
def c8_17 : Cell 8 17 := advance c8_16 c7_16 (by decide) (by decide)
def c0_10 : Cell 0 10 := zero 10
def c1_11 : Cell 1 11 := advance c1_10 c0_10 (by decide) (by decide)
def c2_12 : Cell 2 12 := advance c2_11 c1_11 (by decide) (by decide)
def c3_13 : Cell 3 13 := advance c3_12 c2_12 (by decide) (by decide)
def c4_14 : Cell 4 14 := advance c4_13 c3_13 (by decide) (by decide)
def c5_15 : Cell 5 15 := advance c5_14 c4_14 (by decide) (by decide)
def c6_16 : Cell 6 16 := advance c6_15 c5_15 (by decide) (by decide)
def c7_17 : Cell 7 17 := advance c7_16 c6_16 (by decide) (by decide)
def c8_18 : Cell 8 18 := advance c8_17 c7_17 (by decide) (by decide)
def c0_11 : Cell 0 11 := zero 11
def c1_12 : Cell 1 12 := advance c1_11 c0_11 (by decide) (by decide)
def c2_13 : Cell 2 13 := advance c2_12 c1_12 (by decide) (by decide)
def c3_14 : Cell 3 14 := advance c3_13 c2_13 (by decide) (by decide)
def c4_15 : Cell 4 15 := advance c4_14 c3_14 (by decide) (by decide)
def c5_16 : Cell 5 16 := advance c5_15 c4_15 (by decide) (by decide)
def c6_17 : Cell 6 17 := advance c6_16 c5_16 (by decide) (by decide)
def c7_18 : Cell 7 18 := advance c7_17 c6_17 (by decide) (by decide)
def c8_19 : Cell 8 19 := advance c8_18 c7_18 (by decide) (by decide)
def c0_12 : Cell 0 12 := zero 12
def c1_13 : Cell 1 13 := advance c1_12 c0_12 (by decide) (by decide)
def c2_14 : Cell 2 14 := advance c2_13 c1_13 (by decide) (by decide)
def c3_15 : Cell 3 15 := advance c3_14 c2_14 (by decide) (by decide)
def c4_16 : Cell 4 16 := advance c4_15 c3_15 (by decide) (by decide)
def c5_17 : Cell 5 17 := advance c5_16 c4_16 (by decide) (by decide)
def c6_18 : Cell 6 18 := advance c6_17 c5_17 (by decide) (by decide)
def c7_19 : Cell 7 19 := advance c7_18 c6_18 (by decide) (by decide)
def c8_20 : Cell 8 20 := advance c8_19 c7_19 (by decide) (by decide)
def c0_13 : Cell 0 13 := zero 13
def c1_14 : Cell 1 14 := advance c1_13 c0_13 (by decide) (by decide)
def c2_15 : Cell 2 15 := advance c2_14 c1_14 (by decide) (by decide)
def c3_16 : Cell 3 16 := advance c3_15 c2_15 (by decide) (by decide)
def c4_17 : Cell 4 17 := advance c4_16 c3_16 (by decide) (by decide)
def c5_18 : Cell 5 18 := advance c5_17 c4_17 (by decide) (by decide)
def c6_19 : Cell 6 19 := advance c6_18 c5_18 (by decide) (by decide)
def c7_20 : Cell 7 20 := advance c7_19 c6_19 (by decide) (by decide)
def c8_21 : Cell 8 21 := advance c8_20 c7_20 (by decide) (by decide)
def c0_14 : Cell 0 14 := zero 14
def c1_15 : Cell 1 15 := advance c1_14 c0_14 (by decide) (by decide)
def c2_16 : Cell 2 16 := advance c2_15 c1_15 (by decide) (by decide)
def c3_17 : Cell 3 17 := advance c3_16 c2_16 (by decide) (by decide)
def c4_18 : Cell 4 18 := advance c4_17 c3_17 (by decide) (by decide)
def c5_19 : Cell 5 19 := advance c5_18 c4_18 (by decide) (by decide)
def c6_20 : Cell 6 20 := advance c6_19 c5_19 (by decide) (by decide)
def c7_21 : Cell 7 21 := advance c7_20 c6_20 (by decide) (by decide)
def c8_22 : Cell 8 22 := advance c8_21 c7_21 (by decide) (by decide)
def c0_15 : Cell 0 15 := zero 15
def c1_16 : Cell 1 16 := advance c1_15 c0_15 (by decide) (by decide)
def c2_17 : Cell 2 17 := advance c2_16 c1_16 (by decide) (by decide)
def c3_18 : Cell 3 18 := advance c3_17 c2_17 (by decide) (by decide)
def c4_19 : Cell 4 19 := advance c4_18 c3_18 (by decide) (by decide)
def c5_20 : Cell 5 20 := advance c5_19 c4_19 (by decide) (by decide)
def c6_21 : Cell 6 21 := advance c6_20 c5_20 (by decide) (by decide)
def c7_22 : Cell 7 22 := advance c7_21 c6_21 (by decide) (by decide)
def c8_23 : Cell 8 23 := advance c8_22 c7_22 (by decide) (by decide)
def c0_16 : Cell 0 16 := zero 16
def c1_17 : Cell 1 17 := advance c1_16 c0_16 (by decide) (by decide)
def c2_18 : Cell 2 18 := advance c2_17 c1_17 (by decide) (by decide)
def c3_19 : Cell 3 19 := advance c3_18 c2_18 (by decide) (by decide)
def c4_20 : Cell 4 20 := advance c4_19 c3_19 (by decide) (by decide)
def c5_21 : Cell 5 21 := advance c5_20 c4_20 (by decide) (by decide)
def c6_22 : Cell 6 22 := advance c6_21 c5_21 (by decide) (by decide)
def c7_23 : Cell 7 23 := advance c7_22 c6_22 (by decide) (by decide)
def c8_24 : Cell 8 24 := advance c8_23 c7_23 (by decide) (by decide)
def c0_17 : Cell 0 17 := zero 17
def c1_18 : Cell 1 18 := advance c1_17 c0_17 (by decide) (by decide)
def c2_19 : Cell 2 19 := advance c2_18 c1_18 (by decide) (by decide)
def c3_20 : Cell 3 20 := advance c3_19 c2_19 (by decide) (by decide)
def c4_21 : Cell 4 21 := advance c4_20 c3_20 (by decide) (by decide)
def c5_22 : Cell 5 22 := advance c5_21 c4_21 (by decide) (by decide)
def c6_23 : Cell 6 23 := advance c6_22 c5_22 (by decide) (by decide)
def c7_24 : Cell 7 24 := advance c7_23 c6_23 (by decide) (by decide)
def c8_25 : Cell 8 25 := advance c8_24 c7_24 (by decide) (by decide)
def c0_18 : Cell 0 18 := zero 18
def c1_19 : Cell 1 19 := advance c1_18 c0_18 (by decide) (by decide)
def c2_20 : Cell 2 20 := advance c2_19 c1_19 (by decide) (by decide)
def c3_21 : Cell 3 21 := advance c3_20 c2_20 (by decide) (by decide)
def c4_22 : Cell 4 22 := advance c4_21 c3_21 (by decide) (by decide)
def c5_23 : Cell 5 23 := advance c5_22 c4_22 (by decide) (by decide)
def c6_24 : Cell 6 24 := advance c6_23 c5_23 (by decide) (by decide)
def c7_25 : Cell 7 25 := advance c7_24 c6_24 (by decide) (by decide)
def c8_26 : Cell 8 26 := advance c8_25 c7_25 (by decide) (by decide)
def c0_19 : Cell 0 19 := zero 19
def c1_20 : Cell 1 20 := advance c1_19 c0_19 (by decide) (by decide)
def c2_21 : Cell 2 21 := advance c2_20 c1_20 (by decide) (by decide)
def c3_22 : Cell 3 22 := advance c3_21 c2_21 (by decide) (by decide)
def c4_23 : Cell 4 23 := advance c4_22 c3_22 (by decide) (by decide)
def c5_24 : Cell 5 24 := advance c5_23 c4_23 (by decide) (by decide)
def c6_25 : Cell 6 25 := advance c6_24 c5_24 (by decide) (by decide)
def c7_26 : Cell 7 26 := advance c7_25 c6_25 (by decide) (by decide)
def c8_27 : Cell 8 27 := advance c8_26 c7_26 (by decide) (by decide)
def c0_20 : Cell 0 20 := zero 20
def c1_21 : Cell 1 21 := advance c1_20 c0_20 (by decide) (by decide)
def c2_22 : Cell 2 22 := advance c2_21 c1_21 (by decide) (by decide)
def c3_23 : Cell 3 23 := advance c3_22 c2_22 (by decide) (by decide)
def c4_24 : Cell 4 24 := advance c4_23 c3_23 (by decide) (by decide)
def c5_25 : Cell 5 25 := advance c5_24 c4_24 (by decide) (by decide)
def c6_26 : Cell 6 26 := advance c6_25 c5_25 (by decide) (by decide)
def c7_27 : Cell 7 27 := advance c7_26 c6_26 (by decide) (by decide)
def c8_28 : Cell 8 28 := advance c8_27 c7_27 (by decide) (by decide)
def c0_21 : Cell 0 21 := zero 21
def c1_22 : Cell 1 22 := advance c1_21 c0_21 (by decide) (by decide)
def c2_23 : Cell 2 23 := advance c2_22 c1_22 (by decide) (by decide)
def c3_24 : Cell 3 24 := advance c3_23 c2_23 (by decide) (by decide)
def c4_25 : Cell 4 25 := advance c4_24 c3_24 (by decide) (by decide)
def c5_26 : Cell 5 26 := advance c5_25 c4_25 (by decide) (by decide)
def c6_27 : Cell 6 27 := advance c6_26 c5_26 (by decide) (by decide)
def c7_28 : Cell 7 28 := advance c7_27 c6_27 (by decide) (by decide)
def c8_29 : Cell 8 29 := advance c8_28 c7_28 (by decide) (by decide)
def c0_22 : Cell 0 22 := zero 22
def c1_23 : Cell 1 23 := advance c1_22 c0_22 (by decide) (by decide)
def c2_24 : Cell 2 24 := advance c2_23 c1_23 (by decide) (by decide)
def c3_25 : Cell 3 25 := advance c3_24 c2_24 (by decide) (by decide)
def c4_26 : Cell 4 26 := advance c4_25 c3_25 (by decide) (by decide)
def c5_27 : Cell 5 27 := advance c5_26 c4_26 (by decide) (by decide)
def c6_28 : Cell 6 28 := advance c6_27 c5_27 (by decide) (by decide)
def c7_29 : Cell 7 29 := advance c7_28 c6_28 (by decide) (by decide)
def c8_30 : Cell 8 30 := advance c8_29 c7_29 (by decide) (by decide)
def c0_23 : Cell 0 23 := zero 23
def c1_24 : Cell 1 24 := advance c1_23 c0_23 (by decide) (by decide)
def c2_25 : Cell 2 25 := advance c2_24 c1_24 (by decide) (by decide)
def c3_26 : Cell 3 26 := advance c3_25 c2_25 (by decide) (by decide)
def c4_27 : Cell 4 27 := advance c4_26 c3_26 (by decide) (by decide)
def c5_28 : Cell 5 28 := advance c5_27 c4_27 (by decide) (by decide)
def c6_29 : Cell 6 29 := advance c6_28 c5_28 (by decide) (by decide)
def c7_30 : Cell 7 30 := advance c7_29 c6_29 (by decide) (by decide)
def c8_31 : Cell 8 31 := advance c8_30 c7_30 (by decide) (by decide)
def c0_24 : Cell 0 24 := zero 24
def c1_25 : Cell 1 25 := advance c1_24 c0_24 (by decide) (by decide)
def c2_26 : Cell 2 26 := advance c2_25 c1_25 (by decide) (by decide)
def c3_27 : Cell 3 27 := advance c3_26 c2_26 (by decide) (by decide)
def c4_28 : Cell 4 28 := advance c4_27 c3_27 (by decide) (by decide)
def c5_29 : Cell 5 29 := advance c5_28 c4_28 (by decide) (by decide)
def c6_30 : Cell 6 30 := advance c6_29 c5_29 (by decide) (by decide)
def c7_31 : Cell 7 31 := advance c7_30 c6_30 (by decide) (by decide)
def c8_32 : Cell 8 32 := advance c8_31 c7_31 (by decide) (by decide)
def c0_25 : Cell 0 25 := zero 25
def c1_26 : Cell 1 26 := advance c1_25 c0_25 (by decide) (by decide)
def c2_27 : Cell 2 27 := advance c2_26 c1_26 (by decide) (by decide)
def c3_28 : Cell 3 28 := advance c3_27 c2_27 (by decide) (by decide)
def c4_29 : Cell 4 29 := advance c4_28 c3_28 (by decide) (by decide)
def c5_30 : Cell 5 30 := advance c5_29 c4_29 (by decide) (by decide)
def c6_31 : Cell 6 31 := advance c6_30 c5_30 (by decide) (by decide)
def c7_32 : Cell 7 32 := advance c7_31 c6_31 (by decide) (by decide)
def c8_33 : Cell 8 33 := advance c8_32 c7_32 (by decide) (by decide)
def c0_26 : Cell 0 26 := zero 26
def c1_27 : Cell 1 27 := advance c1_26 c0_26 (by decide) (by decide)
def c2_28 : Cell 2 28 := advance c2_27 c1_27 (by decide) (by decide)
def c3_29 : Cell 3 29 := advance c3_28 c2_28 (by decide) (by decide)
def c4_30 : Cell 4 30 := advance c4_29 c3_29 (by decide) (by decide)
def c5_31 : Cell 5 31 := advance c5_30 c4_30 (by decide) (by decide)
def c6_32 : Cell 6 32 := advance c6_31 c5_31 (by decide) (by decide)
def c7_33 : Cell 7 33 := advance c7_32 c6_32 (by decide) (by decide)
def c8_34 : Cell 8 34 := advance c8_33 c7_33 (by decide) (by decide)
def c0_27 : Cell 0 27 := zero 27
def c1_28 : Cell 1 28 := advance c1_27 c0_27 (by decide) (by decide)
def c2_29 : Cell 2 29 := advance c2_28 c1_28 (by decide) (by decide)
def c3_30 : Cell 3 30 := advance c3_29 c2_29 (by decide) (by decide)
def c4_31 : Cell 4 31 := advance c4_30 c3_30 (by decide) (by decide)
def c5_32 : Cell 5 32 := advance c5_31 c4_31 (by decide) (by decide)
def c6_33 : Cell 6 33 := advance c6_32 c5_32 (by decide) (by decide)
def c7_34 : Cell 7 34 := advance c7_33 c6_33 (by decide) (by decide)
def c8_35 : Cell 8 35 := advance c8_34 c7_34 (by decide) (by decide)
def c0_28 : Cell 0 28 := zero 28
def c1_29 : Cell 1 29 := advance c1_28 c0_28 (by decide) (by decide)
def c2_30 : Cell 2 30 := advance c2_29 c1_29 (by decide) (by decide)
def c3_31 : Cell 3 31 := advance c3_30 c2_30 (by decide) (by decide)
def c4_32 : Cell 4 32 := advance c4_31 c3_31 (by decide) (by decide)
def c5_33 : Cell 5 33 := advance c5_32 c4_32 (by decide) (by decide)
def c6_34 : Cell 6 34 := advance c6_33 c5_33 (by decide) (by decide)
def c7_35 : Cell 7 35 := advance c7_34 c6_34 (by decide) (by decide)
def c8_36 : Cell 8 36 := advance c8_35 c7_35 (by decide) (by decide)
def c0_29 : Cell 0 29 := zero 29
def c1_30 : Cell 1 30 := advance c1_29 c0_29 (by decide) (by decide)
def c2_31 : Cell 2 31 := advance c2_30 c1_30 (by decide) (by decide)
def c3_32 : Cell 3 32 := advance c3_31 c2_31 (by decide) (by decide)
def c4_33 : Cell 4 33 := advance c4_32 c3_32 (by decide) (by decide)
def c5_34 : Cell 5 34 := advance c5_33 c4_33 (by decide) (by decide)
def c6_35 : Cell 6 35 := advance c6_34 c5_34 (by decide) (by decide)
def c7_36 : Cell 7 36 := advance c7_35 c6_35 (by decide) (by decide)
def c8_37 : Cell 8 37 := advance c8_36 c7_36 (by decide) (by decide)
def c0_30 : Cell 0 30 := zero 30
def c1_31 : Cell 1 31 := advance c1_30 c0_30 (by decide) (by decide)
def c2_32 : Cell 2 32 := advance c2_31 c1_31 (by decide) (by decide)
def c3_33 : Cell 3 33 := advance c3_32 c2_32 (by decide) (by decide)
def c4_34 : Cell 4 34 := advance c4_33 c3_33 (by decide) (by decide)
def c5_35 : Cell 5 35 := advance c5_34 c4_34 (by decide) (by decide)
def c6_36 : Cell 6 36 := advance c6_35 c5_35 (by decide) (by decide)
def c7_37 : Cell 7 37 := advance c7_36 c6_36 (by decide) (by decide)
def c8_38 : Cell 8 38 := advance c8_37 c7_37 (by decide) (by decide)
def c0_31 : Cell 0 31 := zero 31
def c1_32 : Cell 1 32 := advance c1_31 c0_31 (by decide) (by decide)
def c2_33 : Cell 2 33 := advance c2_32 c1_32 (by decide) (by decide)
def c3_34 : Cell 3 34 := advance c3_33 c2_33 (by decide) (by decide)
def c4_35 : Cell 4 35 := advance c4_34 c3_34 (by decide) (by decide)
def c5_36 : Cell 5 36 := advance c5_35 c4_35 (by decide) (by decide)
def c6_37 : Cell 6 37 := advance c6_36 c5_36 (by decide) (by decide)
def c7_38 : Cell 7 38 := advance c7_37 c6_37 (by decide) (by decide)
def c8_39 : Cell 8 39 := advance c8_38 c7_38 (by decide) (by decide)
def c0_32 : Cell 0 32 := zero 32
def c1_33 : Cell 1 33 := advance c1_32 c0_32 (by decide) (by decide)
def c2_34 : Cell 2 34 := advance c2_33 c1_33 (by decide) (by decide)
def c3_35 : Cell 3 35 := advance c3_34 c2_34 (by decide) (by decide)
def c4_36 : Cell 4 36 := advance c4_35 c3_35 (by decide) (by decide)
def c5_37 : Cell 5 37 := advance c5_36 c4_36 (by decide) (by decide)
def c6_38 : Cell 6 38 := advance c6_37 c5_37 (by decide) (by decide)
def c7_39 : Cell 7 39 := advance c7_38 c6_38 (by decide) (by decide)
def c8_40 : Cell 8 40 := advance c8_39 c7_39 (by decide) (by decide)
def c0_33 : Cell 0 33 := zero 33
def c1_34 : Cell 1 34 := advance c1_33 c0_33 (by decide) (by decide)
def c2_35 : Cell 2 35 := advance c2_34 c1_34 (by decide) (by decide)
def c3_36 : Cell 3 36 := advance c3_35 c2_35 (by decide) (by decide)
def c4_37 : Cell 4 37 := advance c4_36 c3_36 (by decide) (by decide)
def c5_38 : Cell 5 38 := advance c5_37 c4_37 (by decide) (by decide)
def c6_39 : Cell 6 39 := advance c6_38 c5_38 (by decide) (by decide)
def c7_40 : Cell 7 40 := advance c7_39 c6_39 (by decide) (by decide)
def c8_41 : Cell 8 41 := advance c8_40 c7_40 (by decide) (by decide)
def c0_34 : Cell 0 34 := zero 34
def c1_35 : Cell 1 35 := advance c1_34 c0_34 (by decide) (by decide)
def c2_36 : Cell 2 36 := advance c2_35 c1_35 (by decide) (by decide)
def c3_37 : Cell 3 37 := advance c3_36 c2_36 (by decide) (by decide)
def c4_38 : Cell 4 38 := advance c4_37 c3_37 (by decide) (by decide)
def c5_39 : Cell 5 39 := advance c5_38 c4_38 (by decide) (by decide)
def c6_40 : Cell 6 40 := advance c6_39 c5_39 (by decide) (by decide)
def c7_41 : Cell 7 41 := advance c7_40 c6_40 (by decide) (by decide)
def c8_42 : Cell 8 42 := advance c8_41 c7_41 (by decide) (by decide)
def c0_35 : Cell 0 35 := zero 35
def c1_36 : Cell 1 36 := advance c1_35 c0_35 (by decide) (by decide)
def c2_37 : Cell 2 37 := advance c2_36 c1_36 (by decide) (by decide)
def c3_38 : Cell 3 38 := advance c3_37 c2_37 (by decide) (by decide)
def c4_39 : Cell 4 39 := advance c4_38 c3_38 (by decide) (by decide)
def c5_40 : Cell 5 40 := advance c5_39 c4_39 (by decide) (by decide)
def c6_41 : Cell 6 41 := advance c6_40 c5_40 (by decide) (by decide)
def c7_42 : Cell 7 42 := advance c7_41 c6_41 (by decide) (by decide)
def c8_43 : Cell 8 43 := advance c8_42 c7_42 (by decide) (by decide)
def c0_36 : Cell 0 36 := zero 36
def c1_37 : Cell 1 37 := advance c1_36 c0_36 (by decide) (by decide)
def c2_38 : Cell 2 38 := advance c2_37 c1_37 (by decide) (by decide)
def c3_39 : Cell 3 39 := advance c3_38 c2_38 (by decide) (by decide)
def c4_40 : Cell 4 40 := advance c4_39 c3_39 (by decide) (by decide)
def c5_41 : Cell 5 41 := advance c5_40 c4_40 (by decide) (by decide)
def c6_42 : Cell 6 42 := advance c6_41 c5_41 (by decide) (by decide)
def c7_43 : Cell 7 43 := advance c7_42 c6_42 (by decide) (by decide)
def c8_44 : Cell 8 44 := advance c8_43 c7_43 (by decide) (by decide)
def c0_37 : Cell 0 37 := zero 37
def c1_38 : Cell 1 38 := advance c1_37 c0_37 (by decide) (by decide)
def c2_39 : Cell 2 39 := advance c2_38 c1_38 (by decide) (by decide)
def c3_40 : Cell 3 40 := advance c3_39 c2_39 (by decide) (by decide)
def c4_41 : Cell 4 41 := advance c4_40 c3_40 (by decide) (by decide)
def c5_42 : Cell 5 42 := advance c5_41 c4_41 (by decide) (by decide)
def c6_43 : Cell 6 43 := advance c6_42 c5_42 (by decide) (by decide)
def c7_44 : Cell 7 44 := advance c7_43 c6_43 (by decide) (by decide)
def c8_45 : Cell 8 45 := advance c8_44 c7_44 (by decide) (by decide)
def c0_38 : Cell 0 38 := zero 38
def c1_39 : Cell 1 39 := advance c1_38 c0_38 (by decide) (by decide)
def c2_40 : Cell 2 40 := advance c2_39 c1_39 (by decide) (by decide)
def c3_41 : Cell 3 41 := advance c3_40 c2_40 (by decide) (by decide)
def c4_42 : Cell 4 42 := advance c4_41 c3_41 (by decide) (by decide)
def c5_43 : Cell 5 43 := advance c5_42 c4_42 (by decide) (by decide)
def c6_44 : Cell 6 44 := advance c6_43 c5_43 (by decide) (by decide)
def c7_45 : Cell 7 45 := advance c7_44 c6_44 (by decide) (by decide)
def c8_46 : Cell 8 46 := advance c8_45 c7_45 (by decide) (by decide)
def c0_39 : Cell 0 39 := zero 39
def c1_40 : Cell 1 40 := advance c1_39 c0_39 (by decide) (by decide)
def c2_41 : Cell 2 41 := advance c2_40 c1_40 (by decide) (by decide)
def c3_42 : Cell 3 42 := advance c3_41 c2_41 (by decide) (by decide)
def c4_43 : Cell 4 43 := advance c4_42 c3_42 (by decide) (by decide)
def c5_44 : Cell 5 44 := advance c5_43 c4_43 (by decide) (by decide)
def c6_45 : Cell 6 45 := advance c6_44 c5_44 (by decide) (by decide)
def c7_46 : Cell 7 46 := advance c7_45 c6_45 (by decide) (by decide)
def c8_47 : Cell 8 47 := advance c8_46 c7_46 (by decide) (by decide)
def c0_40 : Cell 0 40 := zero 40
def c1_41 : Cell 1 41 := advance c1_40 c0_40 (by decide) (by decide)
def c2_42 : Cell 2 42 := advance c2_41 c1_41 (by decide) (by decide)
def c3_43 : Cell 3 43 := advance c3_42 c2_42 (by decide) (by decide)
def c4_44 : Cell 4 44 := advance c4_43 c3_43 (by decide) (by decide)
def c5_45 : Cell 5 45 := advance c5_44 c4_44 (by decide) (by decide)
def c6_46 : Cell 6 46 := advance c6_45 c5_45 (by decide) (by decide)
def c7_47 : Cell 7 47 := advance c7_46 c6_46 (by decide) (by decide)

def finish (x y f g : Nat) := (x*f + y*g)/B^6560%B

theorem certify (x y f g r : Nat) (hx : x = U0 B) (hy : y = U1 B)
    (test : finish x y f g = r) : Mer457.central f g = r := by
  subst x
  subst y
  unfold Mer457.central
  unfold finish at test
  exact test

theorem leftEq : c8_47.val = U0 B := by
  unfold U0
  exact c8_47.eq

def rotate (base x : Nat) := (base^779*x)%N base

theorem rotateEq (base x : Nat) (he : x=S base 7 47) : rotate base x = U1 base := by
  subst x
  unfold U1 rotate
  exact Eq.refl _

theorem rightEq : rotate B c7_47.val = U1 B :=
  rotateEq B c7_47.val c7_47.eq

theorem evaluation : finish c8_47.val (rotate B c7_47.val) F0 F1 = 16877137524839997 := by decide +kernel

theorem central : Mer457.central F0 F1 = 16877137524839997 :=
  certify c8_47.val (rotate B c7_47.val) F0 F1 16877137524839997 leftEq rightEq evaluation

theorem average : ∃ l : Mer452.Labels, Mer456.Aligned 6560 F0 F1 l ∧
    (Mer447.alphabet (Mer449.cost (Mer452.table l)) 48).sum ≤ 60*2^48 :=
  Mer458.average Mer459.good (Nat.le_of_eq central)

theorem originals : ∃ l : Mer452.Labels, Mer456.Aligned 6560 F0 F1 l ∧
    ∀ b a D : Nat, 6698≤b → D%2=1 →
    276520501248^b*Mer422.count (2^(48*b+47)) (Mer451.high (Mer452.table l) b a D) ≤
      48*276520161280^b*2^(48*b+47) := by
  obtain ⟨l,hl,havg⟩ := average
  exact ⟨l,hl,Mer451.countBound (Mer452.bounded l) havg⟩
end Mer460
