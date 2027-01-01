import P53E199SevenCore

namespace P53E199Seven

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53M32

set_option maxHeartbeats 3000000

theorem row355 (ext : Exterior) (t : Nat) : Transfer (355+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row355P00 t) (row355P01 t)).mp hx
  have step1 := (P53Three.meeting (row355P02 t) (row355P03 t)).mp
    ((payM32 ext 1897 3072 t (by decide)) step0)
  have step2 := (P53Three.meeting (row355P04 t) (row355P05 t)).mp
    ((payM32 ext 15181 24576 t (by decide)) step1)
  have step3 := (P53Three.meeting (row355P06 t) (row355P07 t)).mp
    ((payM32 ext 409905 663552 t (by decide)) step2)
  have step4 := (P53Three.meeting (row355P08 t) (row355P09 t)).mp
    ((payM32 ext 5829769 9437184 t (by decide)) step3)
  have step5 := (P53Three.meeting (row355P10 t) (row355P11 t)).mp
    ((payM32 ext 2914873 4718592 t (by decide)) step4)
  have step6 := (P53Three.meeting (row355P12 t) (row355P13 t)).mp
    ((payM32 ext 2459421 3981312 t (by decide)) step5)
  exact (P53Three.meeting (row355P14 t) (row355P15 t)).mp
    ((payM32 ext 1093075 1769472 t (by decide)) step6)

theorem row483 (ext : Exterior) (t : Nat) : Transfer (483+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row483P00 t) (row483P01 t)).mp hx
  have step1 := (P53Three.meeting (row483P02 t) (row483P03 t)).mp
    ((payM32 ext 10321 12288 t (by decide)) step0)
  have step2 := (P53Three.meeting (row483P04 t) (row483P05 t)).mp
    ((payM32 ext 185791 221184 t (by decide)) step1)
  have step3 := (P53Three.meeting (row483P06 t) (row483P07 t)).mp
    ((payM32 ext 2972667 3538944 t (by decide)) step2)
  have step4 := (P53Three.meeting (row483P08 t) (row483P09 t)).mp
    ((payM32 ext 23223 27648 t (by decide)) step3)
  have step5 := (P53Three.meeting (row483P10 t) (row483P11 t)).mp
    ((payM32 ext 123859 147456 t (by decide)) step4)
  have step6 := (P53Three.meeting (row483P12 t) (row483P13 t)).mp
    ((payM32 ext 247717 294912 t (by decide)) step5)
  have step7 := (P53Three.meeting (row483P14 t) (row483P15 t)).mp
    ((payM32 ext 1114725 1327104 t (by decide)) step6)
  have step8 := (P53Three.meeting (row483P16 t) (row483P17 t)).mp
    ((payM32 ext 5945203 7077888 t (by decide)) step7)
  have step9 := (P53Three.meeting (row483P18 t) (row483P19 t)).mp
    ((payM32 ext 1981725 2359296 t (by decide)) step8)
  have step10 := (P53Three.meeting (row483P20 t) (row483P21 t)).mp
    ((payM32 ext 1486293 1769472 t (by decide)) step9)
  have step11 := (P53Three.meeting (row483P22 t) (row483P23 t)).mp
    ((payM32 ext 3344157 3981312 t (by decide)) step10)
  exact (P53Three.meeting (row483P24 t) (row483P25 t)).mp
    ((payM32 ext 1486291 1769472 t (by decide)) step11)

theorem row547 (ext : Exterior) (t : Nat) : Transfer (547+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row547P00 t) (row547P01 t)).mp hx
  have step1 := (P53Three.meeting (row547P02 t) (row547P03 t)).mp
    ((payM32 ext 93499 98304 t (by decide)) step0)
  have step2 := (P53Three.meeting (row547P04 t) (row547P05 t)).mp
    ((payM32 ext 4487995 4718592 t (by decide)) step1)
  have step3 := (P53Three.meeting (row547P06 t) (row547P07 t)).mp
    ((payM32 ext 631123 663552 t (by decide)) step2)
  have step4 := (P53Three.meeting (row547P08 t) (row547P09 t)).mp
    ((payM32 ext 70123 73728 t (by decide)) step3)
  have step5 := (P53Three.meeting (row547P10 t) (row547P11 t)).mp
    ((payM32 ext 420741 442368 t (by decide)) step4)
  have step6 := (P53Three.meeting (row547P12 t) (row547P13 t)).mp
    ((payM32 ext 2243955 2359296 t (by decide)) step5)
  have step7 := (P53Three.meeting (row547P14 t) (row547P15 t)).mp
    ((payM32 ext 140241 147456 t (by decide)) step6)
  have step8 := (P53Three.meeting (row547P16 t) (row547P17 t)).mp
    ((payM32 ext 3786525 3981312 t (by decide)) step7)
  exact (P53Three.meeting (row547P18 t) (row547P19 t)).mp
    ((payM32 ext 1682899 1769472 t (by decide)) step8)

end P53E199Seven
