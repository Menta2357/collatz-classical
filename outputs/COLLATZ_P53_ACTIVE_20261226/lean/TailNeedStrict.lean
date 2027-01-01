import TailOlderStrict
import TailOlder25E199Strict
import TailM32PairStrict
namespace TailNeedStrict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem solve (i : Nat) (need : P53Weighted.Need i) (notLive : ¬P53Balance.Live i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  by_cases h521 : P53Local521.Target i
  · exact Tail521Strict.phase i h521 need ih
  by_cases h49 : P53Local49.Target i
  · exact Tail49Strict.phase49 i h49 need ih
  by_cases h43 : P53Local43.Target i
  · exact Tail43Strict.phase43 i h43 need ih
  by_cases h376 : P53Local376.Target i
  · exact Tail376Strict.phaseBoth i h376 ih
  by_cases h29 : P53Local29.Target i
  · exact Tail29Strict.phase29 i h29 need ih
  by_cases h39 : i%2048=39
  · exact Tail39Strict.phase39 i h39 ih
  by_cases h677 : i%2048=677
  · exact Tail677Strict.phase677 i h677 need ih
  by_cases h33 : i%2048=33
  · exact Tail3337Strict.phase33 i h33 ih
  by_cases h37 : i%2048=37
  · exact Tail3337Strict.phase37 i h37 need ih
  by_cases h1 : i%2048=1
  · exact Tail25_1_27Strict.phase1 i h1 need ih
  by_cases h27 : i%2048=27
  · exact Tail25_1_27Strict.phase27 i h27 ih
  by_cases h31 : i%2048=31
  · exact Tail376Strict.phase31 i h31 ih
  by_cases h21 : i%2048=21
  · exact Tail376Strict.phase21 i h21 ih
  by_cases h25 : i%2048=25
  · exact Tail25_1_27Strict.phase25 i h25 ih
  by_cases h13 : i%2048=13
  · exact Tail13E199Strict.phase13 i h13 ih
  by_cases h7 : i%2048=7
  · exact Tail677Strict.phase7 i h7 ih
  by_cases h199 : P53E199.Family i
  · exact Tail13E199Strict.family199 i h199 ih
  by_cases h341 : i%2048=341
  · exact TailPairStrict.transfer341 i h341 ih
  by_cases h1075 : i%2048=1075
  · exact TailPairStrict.transfer1075 i h1075 ih
  by_cases h3 : i%32=3
  · exact TailM32Strict.family i h3 (P53Local322.needTernary need) ih
  apply False.elim
  apply notLive
  refine ⟨(P53Local521.liveSpec i).mpr ⟨need,?_⟩,h521⟩
  rintro ((((((((((old | (seven | e199)) | ph13) | (ph21 | ph25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · rcases old with ((((((prior | phase) | prev) | n1) | n65) | all341) | all1075)
    · exact prior.elim need.2 need.1.2
    · exact h3 phase
    · exact h341 (CollatzResidualBase0Rank0P53N17N81.support prev)
    · exact h341 (CollatzResidualBase0Rank0P53N1.support n1)
    · exact h341 (CollatzResidualBase0Rank0P53N65.support n65)
    · exact h341 all341
    · exact h1075 all1075
  · exact h7 seven
  · exact h199 e199
  · exact h13 ph13
  · exact h21 ph21
  · exact h25 ph25
  · exact prev.elim h1 (fun z => z.elim h27 h31)
  · exact mid.elim h33 h37
  · exact last.elim h39 h677
  · exact h29 ph29
  · exact h376 both
  · exact h43 ph43
  · exact h49 ph49

#print axioms solve
end TailNeedStrict
