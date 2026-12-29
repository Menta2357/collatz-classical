import Selector370Data
open Pruned370 Selector370Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Selector370Good
theorem good_chunk0 : good root chunk0 = true := by decide
theorem good_chunk1 : good root chunk1 = true := by decide
theorem good_chunk2 : good root chunk2 = true := by
  change (entryOK root (Entry.rest ⟨327,1536⟩) && good root chunk0 && good root chunk1) = true
  rw [good_chunk0,good_chunk1]
  decide
theorem good_chunk3 : good root chunk3 = true := by decide
theorem good_chunk4 : good root chunk4 = true := by decide
theorem good_chunk5 : good root chunk5 = true := by
  change (entryOK root (Entry.rest ⟨1576,2048⟩) && good root chunk3 && good root chunk4) = true
  rw [good_chunk3,good_chunk4]
  decide
theorem good_chunk6 : good root chunk6 = true := by
  change (entryOK root (Entry.rest ⟨844,2048⟩) && good root chunk2 && good root chunk5) = true
  rw [good_chunk2,good_chunk5]
  decide
theorem good_chunk7 : good root chunk7 = true := by decide
theorem good_chunk8 : good root chunk8 = true := by decide
theorem good_chunk9 : good root chunk9 = true := by
  change (entryOK root (Entry.rest ⟨3996,13824⟩) && good root chunk7 && good root chunk8) = true
  rw [good_chunk7,good_chunk8]
  decide
theorem good_chunk10 : good root chunk10 = true := by decide
theorem good_chunk11 : good root chunk11 = true := by decide
theorem good_chunk12 : good root chunk12 = true := by
  change (entryOK root (Entry.rest ⟨8576,165888⟩) && good root chunk10 && good root chunk11) = true
  rw [good_chunk10,good_chunk11]
  decide
theorem good_chunk13 : good root chunk13 = true := by
  change (entryOK root (Entry.rest ⟨5852,7776⟩) && good root chunk9 && good root chunk12) = true
  rw [good_chunk9,good_chunk12]
  decide
theorem good_chunk14 : good root chunk14 = true := by
  change (entryOK root (Entry.rest ⟨2688,4096⟩) && good root chunk6 && good root chunk13) = true
  rw [good_chunk6,good_chunk13]
  decide
theorem good_chunk15 : good root chunk15 = true := by decide
theorem good_chunk16 : good root chunk16 = true := by decide
theorem good_chunk17 : good root chunk17 = true := by
  change (entryOK root (Entry.rest ⟨16192,41472⟩) && good root chunk15 && good root chunk16) = true
  rw [good_chunk15,good_chunk16]
  decide
theorem good_chunk18 : good root chunk18 = true := by decide
theorem good_chunk19 : good root chunk19 = true := by decide
theorem good_chunk20 : good root chunk20 = true := by
  change (entryOK root (Entry.paid Selector370Batch1.route85 Selector370Batch1.bank85) && good root chunk18 && good root chunk19) = true
  rw [good_chunk18,good_chunk19]
  decide
theorem good_chunk21 : good root chunk21 = true := by
  change (entryOK root (Entry.rest ⟨21884,49152⟩) && good root chunk17 && good root chunk20) = true
  rw [good_chunk17,good_chunk20]
  decide
theorem good_chunk22 : good root chunk22 = true := by decide
theorem good_chunk23 : good root chunk23 = true := by decide
theorem good_chunk24 : good root chunk24 = true := by
  change (entryOK root (Entry.rest ⟨51529,65536⟩) && good root chunk22 && good root chunk23) = true
  rw [good_chunk22,good_chunk23]
  decide
theorem good_chunk25 : good root chunk25 = true := by decide
theorem good_chunk26 : good root chunk26 = true := by decide
theorem good_chunk27 : good root chunk27 = true := by
  change (entryOK root (Entry.rest ⟨81295,331776⟩) && good root chunk25 && good root chunk26) = true
  rw [good_chunk25,good_chunk26]
  decide
theorem good_chunk28 : good root chunk28 = true := by
  change (entryOK root (Entry.rest ⟨65414,262144⟩) && good root chunk24 && good root chunk27) = true
  rw [good_chunk24,good_chunk27]
  decide
theorem good_chunk29 : good root chunk29 = true := by
  change (entryOK root (Entry.rest ⟨38720,524288⟩) && good root chunk21 && good root chunk28) = true
  rw [good_chunk21,good_chunk28]
  decide
theorem good_chunk30 : good root chunk30 = true := by
  change (entryOK root (Entry.rest ⟨11887,4194304⟩) && good root chunk14 && good root chunk29) = true
  rw [good_chunk14,good_chunk29]
  decide
theorem good_chunk31 : good root chunk31 = true := by decide
theorem good_chunk32 : good root chunk32 = true := by decide
theorem good_chunk33 : good root chunk33 = true := by
  change (entryOK root (Entry.paid Selector370Batch2.route125 Selector370Batch2.bank125) && good root chunk31 && good root chunk32) = true
  rw [good_chunk31,good_chunk32]
  decide
theorem good_chunk34 : good root chunk34 = true := by decide
theorem good_chunk35 : good root chunk35 = true := by decide
theorem good_chunk36 : good root chunk36 = true := by
  change (entryOK root (Entry.rest ⟨196374,221184⟩) && good root chunk34 && good root chunk35) = true
  rw [good_chunk34,good_chunk35]
  decide
theorem good_chunk37 : good root chunk37 = true := by
  change (entryOK root (Entry.rest ⟨154400,294912⟩) && good root chunk33 && good root chunk36) = true
  rw [good_chunk33,good_chunk36]
  decide
theorem good_chunk38 : good root chunk38 = true := by decide
theorem good_chunk39 : good root chunk39 = true := by decide
theorem good_chunk40 : good root chunk40 = true := by
  change (entryOK root (Entry.rest ⟨293920,15925248⟩) && good root chunk38 && good root chunk39) = true
  rw [good_chunk38,good_chunk39]
  decide
theorem good_chunk41 : good root chunk41 = true := by decide
theorem good_chunk42 : good root chunk42 = true := by decide
theorem good_chunk43 : good root chunk43 = true := by
  change (entryOK root (Entry.rest ⟨441926,589824⟩) && good root chunk41 && good root chunk42) = true
  rw [good_chunk41,good_chunk42]
  decide
theorem good_chunk44 : good root chunk44 = true := by
  change (entryOK root (Entry.rest ⟨359232,3145728⟩) && good root chunk40 && good root chunk43) = true
  rw [good_chunk40,good_chunk43]
  decide
theorem good_chunk45 : good root chunk45 = true := by
  change (entryOK root (Entry.rest ⟨233280,373248⟩) && good root chunk37 && good root chunk44) = true
  rw [good_chunk37,good_chunk44]
  decide
theorem good_chunk46 : good root chunk46 = true := by decide
theorem good_chunk47 : good root chunk47 = true := by decide
theorem good_chunk48 : good root chunk48 = true := by
  change (entryOK root (Entry.rest ⟨650498,3145728⟩) && good root chunk46 && good root chunk47) = true
  rw [good_chunk46,good_chunk47]
  decide
theorem good_chunk49 : good root chunk49 = true := by decide
theorem good_chunk50 : good root chunk50 = true := by decide
theorem good_chunk51 : good root chunk51 = true := by
  change (entryOK root (Entry.rest ⟨908977,3981312⟩) && good root chunk49 && good root chunk50) = true
  rw [good_chunk49,good_chunk50]
  decide
theorem good_chunk52 : good root chunk52 = true := by
  change (entryOK root (Entry.rest ⟨755134,1572864⟩) && good root chunk48 && good root chunk51) = true
  rw [good_chunk48,good_chunk51]
  decide
theorem good_chunk53 : good root chunk53 = true := by decide
theorem good_chunk54 : good root chunk54 = true := by decide
theorem good_chunk55 : good root chunk55 = true := by
  change (entryOK root (Entry.paid Selector370Batch4.route212 Selector370Batch4.bank212) && good root chunk53 && good root chunk54) = true
  rw [good_chunk53,good_chunk54]
  decide
theorem good_chunk56 : good root chunk56 = true := by decide
theorem good_chunk57 : good root chunk57 = true := by decide
theorem good_chunk58 : good root chunk58 = true := by
  change (entryOK root (Entry.rest ⟨1837342,3538944⟩) && good root chunk56 && good root chunk57) = true
  rw [good_chunk56,good_chunk57]
  decide
theorem good_chunk59 : good root chunk59 = true := by
  change (entryOK root (Entry.rest ⟨1524806,67108864⟩) && good root chunk55 && good root chunk58) = true
  rw [good_chunk55,good_chunk58]
  decide
theorem good_chunk60 : good root chunk60 = true := by
  change (entryOK root (Entry.rest ⟨1085742,56623104⟩) && good root chunk52 && good root chunk59) = true
  rw [good_chunk52,good_chunk59]
  decide
theorem good_chunk61 : good root chunk61 = true := by
  change (entryOK root (Entry.rest ⟨538654,2097152⟩) && good root chunk45 && good root chunk60) = true
  rw [good_chunk45,good_chunk60]
  decide
theorem good_chunk62 : good root chunk62 = true := by
  change (entryOK root (Entry.rest ⟨99794,2097152⟩) && good root chunk30 && good root chunk61) = true
  rw [good_chunk30,good_chunk61]
  decide
theorem good_chunk63 : good root chunk63 = true := by decide
theorem good_chunk64 : good root chunk64 = true := by decide
theorem good_chunk65 : good root chunk65 = true := by
  change (entryOK root (Entry.rest ⟨2492330,33554432⟩) && good root chunk63 && good root chunk64) = true
  rw [good_chunk63,good_chunk64]
  decide
theorem good_chunk66 : good root chunk66 = true := by decide
theorem good_chunk67 : good root chunk67 = true := by decide
theorem good_chunk68 : good root chunk68 = true := by
  change (entryOK root (Entry.rest ⟨3482450,8388608⟩) && good root chunk66 && good root chunk67) = true
  rw [good_chunk66,good_chunk67]
  decide
theorem good_chunk69 : good root chunk69 = true := by
  change (entryOK root (Entry.rest ⟨2962572,4194304⟩) && good root chunk65 && good root chunk68) = true
  rw [good_chunk65,good_chunk68]
  decide
theorem good_chunk70 : good root chunk70 = true := by decide
theorem good_chunk71 : good root chunk71 = true := by decide
theorem good_chunk72 : good root chunk72 = true := by
  change (entryOK root (Entry.rest ⟨4713918,6291456⟩) && good root chunk70 && good root chunk71) = true
  rw [good_chunk70,good_chunk71]
  decide
theorem good_chunk73 : good root chunk73 = true := by decide
theorem good_chunk74 : good root chunk74 = true := by decide
theorem good_chunk75 : good root chunk75 = true := by
  change (entryOK root (Entry.rest ⟨6289286,6291456⟩) && good root chunk73 && good root chunk74) = true
  rw [good_chunk73,good_chunk74]
  decide
theorem good_chunk76 : good root chunk76 = true := by
  change (entryOK root (Entry.rest ⟨5476577,16777216⟩) && good root chunk72 && good root chunk75) = true
  rw [good_chunk72,good_chunk75]
  decide
theorem good_chunk77 : good root chunk77 = true := by
  change (entryOK root (Entry.rest ⟨4061542,7077888⟩) && good root chunk69 && good root chunk76) = true
  rw [good_chunk69,good_chunk76]
  decide
theorem good_chunk78 : good root chunk78 = true := by decide
theorem good_chunk79 : good root chunk79 = true := by decide
theorem good_chunk80 : good root chunk80 = true := by
  change (entryOK root (Entry.rest ⟨8565783,28311552⟩) && good root chunk78 && good root chunk79) = true
  rw [good_chunk78,good_chunk79]
  decide
theorem good_chunk81 : good root chunk81 = true := by decide
theorem good_chunk82 : good root chunk82 = true := by decide
theorem good_chunk83 : good root chunk83 = true := by
  change (entryOK root (Entry.rest ⟨11822988,17915904⟩) && good root chunk81 && good root chunk82) = true
  rw [good_chunk81,good_chunk82]
  decide
theorem good_chunk84 : good root chunk84 = true := by
  change (entryOK root (Entry.rest ⟨10309799,25165824⟩) && good root chunk80 && good root chunk83) = true
  rw [good_chunk80,good_chunk83]
  decide
theorem good_chunk85 : good root chunk85 = true := by decide
theorem good_chunk86 : good root chunk86 = true := by decide
theorem good_chunk87 : good root chunk87 = true := by
  change (entryOK root (Entry.rest ⟨15750606,37748736⟩) && good root chunk85 && good root chunk86) = true
  rw [good_chunk85,good_chunk86]
  decide
theorem good_chunk88 : good root chunk88 = true := by decide
theorem good_chunk89 : good root chunk89 = true := by decide
theorem good_chunk90 : good root chunk90 = true := by
  change (entryOK root (Entry.rest ⟨22342927,25165824⟩) && good root chunk88 && good root chunk89) = true
  rw [good_chunk88,good_chunk89]
  decide
theorem good_chunk91 : good root chunk91 = true := by
  change (entryOK root (Entry.rest ⟨18786952,28311552⟩) && good root chunk87 && good root chunk90) = true
  rw [good_chunk87,good_chunk90]
  decide
theorem good_chunk92 : good root chunk92 = true := by
  change (entryOK root (Entry.rest ⟨13816049,16777216⟩) && good root chunk84 && good root chunk91) = true
  rw [good_chunk84,good_chunk91]
  decide
theorem good_chunk93 : good root chunk93 = true := by
  change (entryOK root (Entry.rest ⟨7471752,8388608⟩) && good root chunk77 && good root chunk92) = true
  rw [good_chunk77,good_chunk92]
  decide
theorem good_chunk94 : good root chunk94 = true := by decide
theorem good_chunk95 : good root chunk95 = true := by decide
theorem good_chunk96 : good root chunk96 = true := by
  change (entryOK root (Entry.paid Selector370Batch8.route404 Selector370Batch8.bank404) && good root chunk94 && good root chunk95) = true
  rw [good_chunk94,good_chunk95]
  decide
theorem good_chunk97 : good root chunk97 = true := by decide
theorem good_chunk98 : good root chunk98 = true := by decide
theorem good_chunk99 : good root chunk99 = true := by
  change (entryOK root (Entry.rest ⟨43923867,50331648⟩) && good root chunk97 && good root chunk98) = true
  rw [good_chunk97,good_chunk98]
  decide
theorem good_chunk100 : good root chunk100 = true := by
  change (entryOK root (Entry.rest ⟨36245794,75497472⟩) && good root chunk96 && good root chunk99) = true
  rw [good_chunk96,good_chunk99]
  decide
theorem good_chunk101 : good root chunk101 = true := by decide
theorem good_chunk102 : good root chunk102 = true := by decide
theorem good_chunk103 : good root chunk103 = true := by
  change (entryOK root (Entry.rest ⟨62062591,84934656⟩) && good root chunk101 && good root chunk102) = true
  rw [good_chunk101,good_chunk102]
  decide
theorem good_chunk104 : good root chunk104 = true := by decide
theorem good_chunk105 : good root chunk105 = true := by decide
theorem good_chunk106 : good root chunk106 = true := by
  change (entryOK root (Entry.rest ⟨85406918,134217728⟩) && good root chunk104 && good root chunk105) = true
  rw [good_chunk104,good_chunk105]
  decide
theorem good_chunk107 : good root chunk107 = true := by
  change (entryOK root (Entry.rest ⟨71742278,75497472⟩) && good root chunk103 && good root chunk106) = true
  rw [good_chunk103,good_chunk106]
  decide
theorem good_chunk108 : good root chunk108 = true := by
  change (entryOK root (Entry.rest ⟨53092384,201326592⟩) && good root chunk100 && good root chunk107) = true
  rw [good_chunk100,good_chunk107]
  decide
theorem good_chunk109 : good root chunk109 = true := by decide
theorem good_chunk110 : good root chunk110 = true := by decide
theorem good_chunk111 : good root chunk111 = true := by
  change (entryOK root (Entry.rest ⟨123849953,134217728⟩) && good root chunk109 && good root chunk110) = true
  rw [good_chunk109,good_chunk110]
  decide
theorem good_chunk112 : good root chunk112 = true := by decide
theorem good_chunk113 : good root chunk113 = true := by decide
theorem good_chunk114 : good root chunk114 = true := by
  change (entryOK root (Entry.rest ⟨197580734,452984832⟩) && good root chunk112 && good root chunk113) = true
  rw [good_chunk112,good_chunk113]
  decide
theorem good_chunk115 : good root chunk115 = true := by
  change (entryOK root (Entry.rest ⟨156786568,301989888⟩) && good root chunk111 && good root chunk114) = true
  rw [good_chunk111,good_chunk114]
  decide
theorem good_chunk116 : good root chunk116 = true := by decide
theorem good_chunk117 : good root chunk117 = true := by decide
theorem good_chunk118 : good root chunk118 = true := by
  change (entryOK root (Entry.paid Selector370Batch8.route413 Selector370Batch8.bank413) && good root chunk116 && good root chunk117) = true
  rw [good_chunk116,good_chunk117]
  decide
theorem good_chunk119 : good root chunk119 = true := by decide
theorem good_chunk120 : good root chunk120 = true := by decide
theorem good_chunk121 : good root chunk121 = true := by
  change (entryOK root (Entry.rest ⟨1591833250,2147483648⟩) && good root chunk119 && good root chunk120) = true
  rw [good_chunk119,good_chunk120]
  decide
theorem good_chunk122 : good root chunk122 = true := by
  change (entryOK root (Entry.rest ⟨596937471,805306368⟩) && good root chunk118 && good root chunk121) = true
  rw [good_chunk118,good_chunk121]
  decide
theorem good_chunk123 : good root chunk123 = true := by
  change (entryOK root (Entry.rest ⟨254806196,536870912⟩) && good root chunk115 && good root chunk122) = true
  rw [good_chunk115,good_chunk122]
  decide
theorem good_chunk124 : good root chunk124 = true := by
  change (entryOK root (Entry.rest ⟨101135558,268435456⟩) && good root chunk108 && good root chunk123) = true
  rw [good_chunk108,good_chunk123]
  decide
theorem good_chunk125 : good root chunk125 = true := by
  change (entryOK root (Entry.rest ⟨25321166,50331648⟩) && good root chunk93 && good root chunk124) = true
  rw [good_chunk93,good_chunk124]
  decide
theorem good_chunk126 : good root chunk126 = true := by
  change (entryOK root (Entry.rest ⟨2095230,2097152⟩) && good root chunk62 && good root chunk125) = true
  rw [good_chunk62,good_chunk125]
  decide
theorem rootGood : good root root = true := good_chunk126
end Selector370Good
