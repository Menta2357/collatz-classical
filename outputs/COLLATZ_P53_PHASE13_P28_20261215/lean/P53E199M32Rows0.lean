import P53E199Core

namespace P53E199

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53M32

set_option maxHeartbeats 3000000

theorem m32Row3 (ext : Exterior) (t : Nat) : Transfer (3+192*t) := by
  intro hx
  have step0 := (P53Three.meeting (row3P00 t) (row3P01 t)).mp hx
  have step1 := (P53Three.meeting (row3P02 t) (row3P03 t)).mp
    ((payM32 ext 7 384 t (by decide)) step0)
  exact (P53Three.meeting (row3P04 t) (row3P05 t)).mp
    ((payM32 ext 61 3072 t (by decide)) step1)

theorem m32Row67 (ext : Exterior) (t : Nat) : Transfer (67+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row67P00 t) (row67P01 t)).mp hx
  have step1 := (P53Three.meeting (row67P02 t) (row67P03 t)).mp
    ((payM32 ext 92689 786432 t (by decide)) step0)
  have step2 := (P53Three.meeting (row67P04 t) (row67P05 t)).mp
    ((payM32 ext 104275 884736 t (by decide)) step1)
  have step3 := (P53Three.meeting (row67P06 t) (row67P07 t)).mp
    ((payM32 ext 4887 41472 t (by decide)) step2)
  have step4 := (P53Three.meeting (row67P08 t) (row67P09 t)).mp
    ((payM32 ext 26067 221184 t (by decide)) step3)
  have step5 := (P53Three.meeting (row67P10 t) (row67P11 t)).mp
    ((payM32 ext 1447 12288 t (by decide)) step4)
  exact (P53Three.meeting (row67P12 t) (row67P13 t)).mp
    ((payM32 ext 11581 98304 t (by decide)) step5)

theorem m32Row99 (ext : Exterior) (t : Nat) : Transfer (99+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row99P00 t) (row99P01 t)).mp hx
  have step1 := (P53Three.meeting (row99P02 t) (row99P03 t)).mp
    ((payM32 ext 51121 294912 t (by decide)) step0)
  have step2 := (P53Three.meeting (row99P04 t) (row99P05 t)).mp
    ((payM32 ext 460095 2654208 t (by decide)) step1)
  have step3 := (P53Three.meeting (row99P06 t) (row99P07 t)).mp
    ((payM32 ext 817945 4718592 t (by decide)) step2)
  have step4 := (P53Three.meeting (row99P08 t) (row99P09 t)).mp
    ((payM32 ext 655095 3779136 t (by decide)) step3)
  have step5 := (P53Three.meeting (row99P10 t) (row99P11 t)).mp
    ((payM32 ext 1635891 9437184 t (by decide)) step4)
  have step6 := (P53Three.meeting (row99P12 t) (row99P13 t)).mp
    ((payM32 ext 6211321 35831808 t (by decide)) step5)
  have step7 := (P53Three.meeting (row99P14 t) (row99P15 t)).mp
    ((payM32 ext 1035219 5971968 t (by decide)) step6)
  have step8 := (P53Three.meeting (row99P16 t) (row99P17 t)).mp
    ((payM32 ext 28755 165888 t (by decide)) step7)
  have step9 := (P53Three.meeting (row99P18 t) (row99P19 t)).mp
    ((payM32 ext 17035 98304 t (by decide)) step8)
  have step10 := (P53Three.meeting (row99P20 t) (row99P21 t)).mp
    ((payM32 ext 57495 331776 t (by decide)) step9)
  exact (P53Three.meeting (row99P22 t) (row99P23 t)).mp
    ((payM32 ext 306643 1769472 t (by decide)) step10)

theorem m32Row163 (ext : Exterior) (t : Nat) : Transfer (163+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row163P00 t) (row163P01 t)).mp hx
  have step1 := (P53Three.meeting (row163P02 t) (row163P03 t)).mp
    ((payM32 ext 13981 49152 t (by decide)) step0)
  have step2 := (P53Three.meeting (row163P04 t) (row163P05 t)).mp
    ((payM32 ext 566257 1990656 t (by decide)) step1)
  have step3 := (P53Three.meeting (row163P06 t) (row163P07 t)).mp
    ((payM32 ext 9060123 31850496 t (by decide)) step2)
  have step4 := (P53Three.meeting (row163P08 t) (row163P09 t)).mp
    ((payM32 ext 1274079 4478976 t (by decide)) step3)
  have step5 := (P53Three.meeting (row163P10 t) (row163P11 t)).mp
    ((payM32 ext 6795091 23887872 t (by decide)) step4)
  have step6 := (P53Three.meeting (row163P12 t) (row163P13 t)).mp
    ((payM32 ext 318519 1119744 t (by decide)) step5)
  have step7 := (P53Three.meeting (row163P14 t) (row163P15 t)).mp
    ((payM32 ext 1698771 5971968 t (by decide)) step6)
  have step8 := (P53Three.meeting (row163P16 t) (row163P17 t)).mp
    ((payM32 ext 47187 165888 t (by decide)) step7)
  have step9 := (P53Three.meeting (row163P18 t) (row163P19 t)).mp
    ((payM32 ext 41937 147456 t (by decide)) step8)
  have step10 := (P53Three.meeting (row163P20 t) (row163P21 t)).mp
    ((payM32 ext 1132317 3981312 t (by decide)) step9)
  exact (P53Three.meeting (row163P22 t) (row163P23 t)).mp
    ((payM32 ext 503251 1769472 t (by decide)) step10)

theorem m32Row259 (ext : Exterior) (t : Nat) : Transfer (259+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row259P00 t) (row259P01 t)).mp hx
  have step1 := (P53Three.meeting (row259P02 t) (row259P03 t)).mp
    ((payM32 ext 519 1152 t (by decide)) step0)
  have step2 := (P53Three.meeting (row259P04 t) (row259P05 t)).mp
    ((payM32 ext 9355 20736 t (by decide)) step1)
  have step3 := (P53Three.meeting (row259P06 t) (row259P07 t)).mp
    ((payM32 ext 7185241 15925248 t (by decide)) step2)
  have step4 := (P53Three.meeting (row259P08 t) (row259P09 t)).mp
    ((payM32 ext 168403 373248 t (by decide)) step3)
  have step5 := (P53Three.meeting (row259P10 t) (row259P11 t)).mp
    ((payM32 ext 88699 196608 t (by decide)) step4)
  exact (P53Three.meeting (row259P12 t) (row259P13 t)).mp
    ((payM32 ext 1419193 3145728 t (by decide)) step5)

end P53E199
