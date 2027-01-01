import ShadowRank2AtlasR8P1
namespace ShadowRank2AtlasNonrecursive
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem bounded (i : Nat) (rank : i%8=2) (ternary : (i+1)%3≠0) (cut : (3*i+2)%8192≠0) : BoundedClean (2^196) i := by
  have phases : i%96=10 ∨ i%96=18 ∨ i%96=34 ∨ i%96=42 ∨ i%96=58 ∨ i%96=66 ∨ i%96=82 ∨ i%96=90 := by omega
  rcases phases with h|h|h|h|h|h|h|h
  ·
    have split96 : i%192=10 ∨ i%192=106 := by omega
    rcases split96 with h192|h192
    ·
      have split192 : i%384=10 ∨ i%384=202 := by omega
      rcases split192 with h384|h384
      ·
        have split384 : i%768=10 ∨ i%768=394 := by omega
        rcases split384 with h768|h768
        ·
          rw [show i=10+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^180) (2^196) _ (by decide) (ShadowRank2AtlasR4P1.row10_768 (i/768))
        ·
          rw [show i=394+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^156) (2^196) _ (by decide) (ShadowRank2AtlasR1P2.row394_768 (i/768))
      ·
        have split384 : i%768=202 ∨ i%768=586 := by omega
        rcases split384 with h768|h768
        ·
          rw [show i=202+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^170) (2^196) _ (by decide) (ShadowRank2AtlasR2P1.row202_768 (i/768))
        ·
          rw [show i=586+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^180) (2^196) _ (by decide) (ShadowRank2AtlasR4P1.row586_768 (i/768))
    ·
      have split192 : i%384=106 ∨ i%384=298 := by omega
      rcases split192 with h384|h384
      ·
        have split384 : i%768=106 ∨ i%768=490 := by omega
        rcases split384 with h768|h768
        ·
          rw [show i=106+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^170) (2^196) _ (by decide) (ShadowRank2AtlasR2P1.row106_768 (i/768))
        ·
          rw [show i=490+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^174) (2^196) _ (by decide) (ShadowRank2AtlasR2P1.row490_768 (i/768))
      ·
        have split384 : i%768=298 ∨ i%768=682 := by omega
        rcases split384 with h768|h768
        ·
          rw [show i=298+768*(i/768) by omega]
          exact ShadowRank1AtlasComplete.mono (2^181) (2^196) _ (by decide) (ShadowRank2AtlasR5P1.row298_768 (i/768))
        ·
          have split768 : i%1536=682 ∨ i%1536=1450 := by omega
          rcases split768 with h1536|h1536
          ·
            have split1536 : i%3072=682 ∨ i%3072=2218 := by omega
            rcases split1536 with h3072|h3072
            ·
              have split3072 : i%6144=682 ∨ i%6144=3754 := by omega
              rcases split3072 with h6144|h6144
              ·
                have split6144 : i%12288=682 ∨ i%12288=6826 := by omega
                rcases split6144 with h12288|h12288
                ·
                  have split12288 : i%24576=682 ∨ i%24576=12970 := by omega
                  rcases split12288 with h24576|h24576
                  ·
                    rw [show i=682+24576*(i/24576) by omega]
                    exact ShadowRank1AtlasComplete.mono (2^186) (2^196) _ (by decide) (ShadowRank2AtlasR6P1.row682_24576 (i/24576))
                  ·
                    rw [show i=12970+24576*(i/24576) by omega]
                    exact ShadowRank1AtlasComplete.mono (2^195) (2^196) _ (by decide) (ShadowRank2AtlasR8P1.row12970_24576 (i/24576))
                ·
                  have split12288 : i%24576=6826 ∨ i%24576=19114 := by omega
                  rcases split12288 with h24576|h24576
                  ·
                    rw [show i=6826+24576*(i/24576) by omega]
                    exact ShadowRank1AtlasComplete.mono (2^187) (2^196) _ (by decide) (ShadowRank2AtlasR7P1.row6826_24576 (i/24576))
                  ·
                    exfalso
                    exact cut (by omega)
              ·
                rw [show i=3754+6144*(i/6144) by omega]
                exact ShadowRank1AtlasComplete.mono (2^163) (2^196) _ (by decide) (ShadowRank2AtlasR4P1.row3754_6144 (i/6144))
            ·
              have split3072 : i%6144=2218 ∨ i%6144=5290 := by omega
              rcases split3072 with h6144|h6144
              ·
                rw [show i=2218+6144*(i/6144) by omega]
                exact ShadowRank1AtlasComplete.mono (2^176) (2^196) _ (by decide) (ShadowRank2AtlasR4P1.row2218_6144 (i/6144))
              ·
                rw [show i=5290+6144*(i/6144) by omega]
                exact ShadowRank1AtlasComplete.mono (2^162) (2^196) _ (by decide) (ShadowRank2AtlasR4P1.row5290_6144 (i/6144))
          ·
            rw [show i=1450+1536*(i/1536) by omega]
            exact ShadowRank1AtlasComplete.mono (2^184) (2^196) _ (by decide) (ShadowRank2AtlasR5P1.row1450_1536 (i/1536))
  ·
    rw [show i=18+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^186) (2^196) _ (by decide) (ShadowRank2AtlasR7P1.row18_96 (i/96))
  ·
    rw [show i=34+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^176) (2^196) _ (by decide) (ShadowRank2AtlasR2P1.row34_96 (i/96))
  ·
    have split96 : i%192=42 ∨ i%192=138 := by omega
    rcases split96 with h192|h192
    ·
      have split192 : i%384=42 ∨ i%384=234 := by omega
      rcases split192 with h384|h384
      ·
        have split384 : i%768=42 ∨ i%768=426 := by omega
        rcases split384 with h768|h768
        ·
          have split768 : i%1536=42 ∨ i%1536=810 := by omega
          rcases split768 with h1536|h1536
          ·
            rw [show i=42+1536*(i/1536) by omega]
            exact ShadowRank1AtlasComplete.mono (2^186) (2^196) _ (by decide) (ShadowRank2AtlasR5P1.row42_1536 (i/1536))
          ·
            rw [show i=810+1536*(i/1536) by omega]
            exact ShadowRank1AtlasComplete.mono (2^195) (2^196) _ (by decide) (ShadowRank2AtlasR7P1.row810_1536 (i/1536))
        ·
          have split768 : i%1536=426 ∨ i%1536=1194 := by omega
          rcases split768 with h1536|h1536
          ·
            rw [show i=426+1536*(i/1536) by omega]
            exact ShadowRank1AtlasComplete.mono (2^187) (2^196) _ (by decide) (ShadowRank2AtlasR6P1.row426_1536 (i/1536))
          ·
            have split1536 : i%3072=1194 ∨ i%3072=2730 := by omega
            rcases split1536 with h3072|h3072
            ·
              rw [show i=1194+3072*(i/3072) by omega]
              exact ShadowRank1AtlasComplete.mono (2^181) (2^196) _ (by decide) (ShadowRank2AtlasR6P1.row1194_3072 (i/3072))
            ·
              have split3072 : i%6144=2730 ∨ i%6144=5802 := by omega
              rcases split3072 with h6144|h6144
              ·
                have split6144 : i%12288=2730 ∨ i%12288=8874 := by omega
                rcases split6144 with h12288|h12288
                ·
                  have split12288 : i%24576=2730 ∨ i%24576=15018 := by omega
                  rcases split12288 with h24576|h24576
                  ·
                    exfalso
                    exact cut (by omega)
                  ·
                    rw [show i=15018+24576*(i/24576) by omega]
                    exact ShadowRank1AtlasComplete.mono (2^163) (2^196) _ (by decide) (ShadowRank2AtlasR5P1.row15018_24576 (i/24576))
                ·
                  have split12288 : i%24576=8874 ∨ i%24576=21162 := by omega
                  rcases split12288 with h24576|h24576
                  ·
                    rw [show i=8874+24576*(i/24576) by omega]
                    exact ShadowRank1AtlasComplete.mono (2^176) (2^196) _ (by decide) (ShadowRank2AtlasR5P1.row8874_24576 (i/24576))
                  ·
                    rw [show i=21162+24576*(i/24576) by omega]
                    exact ShadowRank1AtlasComplete.mono (2^171) (2^196) _ (by decide) (ShadowRank2AtlasR5P2.row21162_24576 (i/24576))
              ·
                rw [show i=5802+6144*(i/6144) by omega]
                exact ShadowRank1AtlasComplete.mono (2^184) (2^196) _ (by decide) (ShadowRank2AtlasR6P1.row5802_6144 (i/6144))
      ·
        rw [show i=234+384*(i/384) by omega]
        exact ShadowRank1AtlasComplete.mono (2^163) (2^196) _ (by decide) (ShadowRank2AtlasR3P1.row234_384 (i/384))
    ·
      have split192 : i%384=138 ∨ i%384=330 := by omega
      rcases split192 with h384|h384
      ·
        rw [show i=138+384*(i/384) by omega]
        exact ShadowRank1AtlasComplete.mono (2^176) (2^196) _ (by decide) (ShadowRank2AtlasR3P1.row138_384 (i/384))
      ·
        rw [show i=330+384*(i/384) by omega]
        exact ShadowRank1AtlasComplete.mono (2^162) (2^196) _ (by decide) (ShadowRank2AtlasR3P1.row330_384 (i/384))
  ·
    rw [show i=58+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^163) (2^196) _ (by decide) (ShadowRank2AtlasR2P1.row58_96 (i/96))
  ·
    rw [show i=66+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^162) (2^196) _ (by decide) (ShadowRank2AtlasR1P1.row66_96 (i/96))
  ·
    rw [show i=82+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^162) (2^196) _ (by decide) (ShadowRank2AtlasR2P1.row82_96 (i/96))
  ·
    rw [show i=90+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^174) (2^196) _ (by decide) (ShadowRank2AtlasR3P1.row90_96 (i/96))
end ShadowRank2AtlasNonrecursive
