import P53E199SevenCore

namespace P53E199Seven

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53M32

set_option maxHeartbeats 3000000

theorem row99 (ext : Exterior) (t : Nat) : Transfer (99+576*t) := by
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

theorem row163 (ext : Exterior) (t : Nat) : Transfer (163+576*t) := by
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

theorem row291 (ext : Exterior) (t : Nat) : Transfer (291+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row291P00 t) (row291P01 t)).mp hx
  have step1 := (P53Three.meeting (row291P02 t) (row291P03 t)).mp
    ((payM32 ext 28017 55296 t (by decide)) step0)
  have step2 := (P53Three.meeting (row291P04 t) (row291P05 t)).mp
    ((payM32 ext 398473 786432 t (by decide)) step1)
  have step3 := (P53Three.meeting (row291P06 t) (row291P07 t)).mp
    ((payM32 ext 796939 1572864 t (by decide)) step2)
  have step4 := (P53Three.meeting (row291P08 t) (row291P09 t)).mp
    ((payM32 ext 149413 294912 t (by decide)) step3)
  have step5 := (P53Three.meeting (row291P10 t) (row291P11 t)).mp
    ((payM32 ext 1792953 3538944 t (by decide)) step4)
  have step6 := (P53Three.meeting (row291P12 t) (row291P13 t)).mp
    ((payM32 ext 99607 196608 t (by decide)) step5)
  have step7 := (P53Three.meeting (row291P14 t) (row291P15 t)).mp
    ((payM32 ext 896469 1769472 t (by decide)) step6)
  have step8 := (P53Three.meeting (row291P16 t) (row291P17 t)).mp
    ((payM32 ext 2017053 3981312 t (by decide)) step7)
  exact (P53Three.meeting (row291P18 t) (row291P19 t)).mp
    ((payM32 ext 896467 1769472 t (by decide)) step8)

end P53E199Seven
