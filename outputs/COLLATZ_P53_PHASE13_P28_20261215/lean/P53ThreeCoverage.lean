import P53ThreeRows

namespace P53Three

set_option maxHeartbeats 3000000

theorem coverG (n : Nat) :
    n%2=1 ∨
    n%4=0 ∨
    n%4=2 := by
  have hroot : n%1=0 := by omega
  have h0_0 : n%2=0 ∨ n%2=1 := by omega
  rcases h0_0 with hl0_0 | hu0_0
  ·
    have h1_0 : n%4=0 ∨ n%4=2 := by omega
    rcases h1_0 with hl1_0 | hu1_0
    ·
      exact Or.inr (Or.inl hl1_0)
    ·
      exact Or.inr (Or.inr (hu1_0))
  ·
    exact Or.inl hu0_0

theorem coverD (n : Nat) :
    n%4=2 ∨
    n%8=0 ∨
    n%8=4 ∨
    n%8=3 ∨
    n%8=7 ∨
    n%16=5 ∨
    n%16=13 ∨
    n%32=1 ∨
    n%32=9 ∨
    n%32=25 ∨
    n%64=17 ∨
    n%64=49 := by
  have hroot : n%1=0 := by omega
  have h0_0 : n%2=0 ∨ n%2=1 := by omega
  rcases h0_0 with hl0_0 | hu0_0
  ·
    have h1_0 : n%4=0 ∨ n%4=2 := by omega
    rcases h1_0 with hl1_0 | hu1_0
    ·
      have h2_0 : n%8=0 ∨ n%8=4 := by omega
      rcases h2_0 with hl2_0 | hu2_0
      ·
        exact Or.inr (Or.inl hl2_0)
      ·
        exact Or.inr (Or.inr (Or.inl hu2_0))
    ·
      exact Or.inl hu1_0
  ·
    have h1_1 : n%4=1 ∨ n%4=3 := by omega
    rcases h1_1 with hl1_1 | hu1_1
    ·
      have h2_1 : n%8=1 ∨ n%8=5 := by omega
      rcases h2_1 with hl2_1 | hu2_1
      ·
        have h3_1 : n%16=1 ∨ n%16=9 := by omega
        rcases h3_1 with hl3_1 | hu3_1
        ·
          have h4_1 : n%32=1 ∨ n%32=17 := by omega
          rcases h4_1 with hl4_1 | hu4_1
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl4_1)))))))
          ·
            have h5_17 : n%64=17 ∨ n%64=49 := by omega
            rcases h5_17 with hl5_17 | hu5_17
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl5_17))))))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hu5_17)))))))))))
        ·
          have h4_9 : n%32=9 ∨ n%32=25 := by omega
          rcases h4_9 with hl4_9 | hu4_9
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl4_9))))))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu4_9)))))))))
      ·
        have h3_5 : n%16=5 ∨ n%16=13 := by omega
        rcases h3_5 with hl3_5 | hu3_5
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl3_5)))))
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu3_5))))))
    ·
      have h2_3 : n%8=3 ∨ n%8=7 := by omega
      rcases h2_3 with hl2_3 | hu2_3
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inl hl2_3)))
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu2_3))))

theorem coverA (n : Nat) :
    n%8=1 ∨
    n%8=5 ∨
    n%8=6 ∨
    n%8=7 ∨
    n%16=0 ∨
    n%16=10 ∨
    n%16=11 ∨
    n%16=12 ∨
    n%32=8 ∨
    n%32=19 ∨
    n%32=20 ∨
    n%64=3 ∨
    n%64=18 ∨
    n%64=24 ∨
    n%64=34 ∨
    n%64=35 ∨
    n%64=36 ∨
    n%128=50 ∨
    n%128=56 ∨
    n%128=66 ∨
    n%128=68 ∨
    n%256=2 ∨
    n%256=4 ∨
    n%256=120 ∨
    n%256=132 ∨
    n%256=242 ∨
    n%256=248 ∨
    n%512=114 ∨
    n%512=386 ∨
    n%1024=130 ∨
    n%1024=642 ∨
    n%1024=882 ∨
    n%2048=1394 ∨
    n%4096=370 ∨
    n%8192=2418 ∨
    n%8192=6514 := by
  have hroot : n%1=0 := by omega
  have h0_0 : n%2=0 ∨ n%2=1 := by omega
  rcases h0_0 with hl0_0 | hu0_0
  ·
    have h1_0 : n%4=0 ∨ n%4=2 := by omega
    rcases h1_0 with hl1_0 | hu1_0
    ·
      have h2_0 : n%8=0 ∨ n%8=4 := by omega
      rcases h2_0 with hl2_0 | hu2_0
      ·
        have h3_0 : n%16=0 ∨ n%16=8 := by omega
        rcases h3_0 with hl3_0 | hu3_0
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl3_0))))
        ·
          have h4_8 : n%32=8 ∨ n%32=24 := by omega
          rcases h4_8 with hl4_8 | hu4_8
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl4_8))))))))
          ·
            have h5_24 : n%64=24 ∨ n%64=56 := by omega
            rcases h5_24 with hl5_24 | hu5_24
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl5_24)))))))))))))
            ·
              have h6_56 : n%128=56 ∨ n%128=120 := by omega
              rcases h6_56 with hl6_56 | hu6_56
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl6_56))))))))))))))))))
              ·
                have h7_120 : n%256=120 ∨ n%256=248 := by omega
                rcases h7_120 with hl7_120 | hu7_120
                ·
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl7_120)))))))))))))))))))))))
                ·
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu7_120))))))))))))))))))))))))))
      ·
        have h3_4 : n%16=4 ∨ n%16=12 := by omega
        rcases h3_4 with hl3_4 | hu3_4
        ·
          have h4_4 : n%32=4 ∨ n%32=20 := by omega
          rcases h4_4 with hl4_4 | hu4_4
          ·
            have h5_4 : n%64=4 ∨ n%64=36 := by omega
            rcases h5_4 with hl5_4 | hu5_4
            ·
              have h6_4 : n%128=4 ∨ n%128=68 := by omega
              rcases h6_4 with hl6_4 | hu6_4
              ·
                have h7_4 : n%256=4 ∨ n%256=132 := by omega
                rcases h7_4 with hl7_4 | hu7_4
                ·
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl7_4))))))))))))))))))))))
                ·
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu7_4))))))))))))))))))))))))
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu6_4))))))))))))))))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu5_4))))))))))))))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu4_4))))))))))
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu3_4)))))))
    ·
      have h2_2 : n%8=2 ∨ n%8=6 := by omega
      rcases h2_2 with hl2_2 | hu2_2
      ·
        have h3_2 : n%16=2 ∨ n%16=10 := by omega
        rcases h3_2 with hl3_2 | hu3_2
        ·
          have h4_2 : n%32=2 ∨ n%32=18 := by omega
          rcases h4_2 with hl4_2 | hu4_2
          ·
            have h5_2 : n%64=2 ∨ n%64=34 := by omega
            rcases h5_2 with hl5_2 | hu5_2
            ·
              have h6_2 : n%128=2 ∨ n%128=66 := by omega
              rcases h6_2 with hl6_2 | hu6_2
              ·
                have h7_2 : n%256=2 ∨ n%256=130 := by omega
                rcases h7_2 with hl7_2 | hu7_2
                ·
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl7_2)))))))))))))))))))))
                ·
                  have h8_130 : n%512=130 ∨ n%512=386 := by omega
                  rcases h8_130 with hl8_130 | hu8_130
                  ·
                    have h9_130 : n%1024=130 ∨ n%1024=642 := by omega
                    rcases h9_130 with hl9_130 | hu9_130
                    ·
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl9_130)))))))))))))))))))))))))))))
                    ·
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu9_130))))))))))))))))))))))))))))))
                  ·
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu8_130))))))))))))))))))))))))))))
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu6_2)))))))))))))))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu5_2))))))))))))))
          ·
            have h5_18 : n%64=18 ∨ n%64=50 := by omega
            rcases h5_18 with hl5_18 | hu5_18
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl5_18))))))))))))
            ·
              have h6_50 : n%128=50 ∨ n%128=114 := by omega
              rcases h6_50 with hl6_50 | hu6_50
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl6_50)))))))))))))))))
              ·
                have h7_114 : n%256=114 ∨ n%256=242 := by omega
                rcases h7_114 with hl7_114 | hu7_114
                ·
                  have h8_114 : n%512=114 ∨ n%512=370 := by omega
                  rcases h8_114 with hl8_114 | hu8_114
                  ·
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl8_114)))))))))))))))))))))))))))
                  ·
                    have h9_370 : n%1024=370 ∨ n%1024=882 := by omega
                    rcases h9_370 with hl9_370 | hu9_370
                    ·
                      have h10_370 : n%2048=370 ∨ n%2048=1394 := by omega
                      rcases h10_370 with hl10_370 | hu10_370
                      ·
                        have h11_370 : n%4096=370 ∨ n%4096=2418 := by omega
                        rcases h11_370 with hl11_370 | hu11_370
                        ·
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl11_370)))))))))))))))))))))))))))))))))
                        ·
                          have h12_2418 : n%8192=2418 ∨ n%8192=6514 := by omega
                          rcases h12_2418 with hl12_2418 | hu12_2418
                          ·
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl12_2418))))))))))))))))))))))))))))))))))
                          ·
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hu12_2418)))))))))))))))))))))))))))))))))))
                      ·
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu10_370))))))))))))))))))))))))))))))))
                    ·
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu9_370)))))))))))))))))))))))))))))))
                ·
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu7_114)))))))))))))))))))))))))
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu3_2)))))
      ·
        exact Or.inr (Or.inr (Or.inl hu2_2))
  ·
    have h1_1 : n%4=1 ∨ n%4=3 := by omega
    rcases h1_1 with hl1_1 | hu1_1
    ·
      have h2_1 : n%8=1 ∨ n%8=5 := by omega
      rcases h2_1 with hl2_1 | hu2_1
      ·
        exact Or.inl hl2_1
      ·
        exact Or.inr (Or.inl hu2_1)
    ·
      have h2_3 : n%8=3 ∨ n%8=7 := by omega
      rcases h2_3 with hl2_3 | hu2_3
      ·
        have h3_3 : n%16=3 ∨ n%16=11 := by omega
        rcases h3_3 with hl3_3 | hu3_3
        ·
          have h4_3 : n%32=3 ∨ n%32=19 := by omega
          rcases h4_3 with hl4_3 | hu4_3
          ·
            have h5_3 : n%64=3 ∨ n%64=35 := by omega
            rcases h5_3 with hl5_3 | hu5_3
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl5_3)))))))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu5_3)))))))))))))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu4_3)))))))))
        ·
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu3_3))))))
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inl hu2_3)))

theorem coverE (n : Nat) (h27 : n%27=2) :
    n%729=2 ∨
    n%729=83 ∨
    n%729=164 ∨
    n%729=245 ∨
    n%729=326 ∨
    n%729=407 ∨
    n%729=488 ∨
    n%729=569 ∨
    n%729=650 ∨
    n%81=29 ∨
    n%81=56 := by
  have h3_2 : n%81=2 ∨ n%81=29 ∨ n%81=56 := by omega
  rcases h3_2 with hc3_2_0 | hc3_2_1 | hc3_2_2
  ·
    have h4_2 : n%243=2 ∨ n%243=83 ∨ n%243=164 := by omega
    rcases h4_2 with hc4_2_0 | hc4_2_1 | hc4_2_2
    ·
      have h5_2 : n%729=2 ∨ n%729=245 ∨ n%729=488 := by omega
      rcases h5_2 with hc5_2_0 | hc5_2_1 | hc5_2_2
      ·
        exact Or.inl hc5_2_0
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inl hc5_2_1)))
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5_2_2))))))
    ·
      have h5_83 : n%729=83 ∨ n%729=326 ∨ n%729=569 := by omega
      rcases h5_83 with hc5_83_0 | hc5_83_1 | hc5_83_2
      ·
        exact Or.inr (Or.inl hc5_83_0)
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5_83_1))))
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5_83_2)))))))
    ·
      have h5_164 : n%729=164 ∨ n%729=407 ∨ n%729=650 := by omega
      rcases h5_164 with hc5_164_0 | hc5_164_1 | hc5_164_2
      ·
        exact Or.inr (Or.inr (Or.inl hc5_164_0))
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5_164_1)))))
      ·
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5_164_2))))))))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc3_2_1)))))))))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hc3_2_2))))))))))

end P53Three
