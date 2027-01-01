import ShadowTernaryReserveRows3
namespace ShadowTernaryReserveOne
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem bounded (u : Nat) (tern : u%3=2) (one : u%9≠8)
    (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*u+1) → Transfer i)
    (base65 : u%81=65 → Transfer u) : Transfer u := by
  have cut := ShadowTernaryUniformCut.all u (by omega)
    (fun i nz h => pay i nz (Nat.le_trans h (by omega)))
  have split : u%9=2 ∨ u%9=5 := by omega
  rcases split with h|h
  ·
    have split9 : u%27=2 ∨ u%27=11 ∨ u%27=20 := by omega
    rcases split9 with h27|h27|h27
    ·
      have split27 : u%81=2 ∨ u%81=29 ∨ u%81=56 := by omega
      rcases split27 with h81|h81|h81
      ·
        have eq : u=2+81*(u/81) := by omega
        rw [eq] at pay cut ⊢
        exact ShadowTernaryReserveRows1.row2_81 (u/81) pay cut
      ·
        have split81 : u%243=29 ∨ u%243=110 ∨ u%243=191 := by omega
        rcases split81 with h243|h243|h243
        ·
          have eq : u=29+243*(u/243) := by omega
          rw [eq] at pay cut ⊢
          exact ShadowTernaryReserveRows2.row29_243 (u/243) pay cut
        ·
          have eq : u=110+243*(u/243) := by omega
          rw [eq] at pay cut ⊢
          exact ShadowTernaryReserveRows2.row110_243 (u/243) pay cut
        ·
          have split243 : u%729=191 ∨ u%729=434 ∨ u%729=677 := by omega
          rcases split243 with h729|h729|h729
          ·
            have eq : u=191+729*(u/729) := by omega
            rw [eq] at pay cut ⊢
            exact ShadowTernaryReserveRows2.row191_729 (u/729) pay cut
          ·
            have eq : u=434+729*(u/729) := by omega
            rw [eq] at pay cut ⊢
            exact ShadowTernaryReserveRows2.row434_729 (u/729) pay cut
          ·
            have split729 : u%2187=677 ∨ u%2187=1406 ∨ u%2187=2135 := by omega
            rcases split729 with h2187|h2187|h2187
            ·
              have eq : u=677+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows2.row677_2187 (u/2187) pay cut
            ·
              have eq : u=1406+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows2.row1406_2187 (u/2187) pay cut
            ·
              have split2187 : u%6561=2135 ∨ u%6561=4322 ∨ u%6561=6509 := by omega
              rcases split2187 with h6561|h6561|h6561
              ·
                have eq : u=2135+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows2.row2135_6561 (u/6561) pay cut
              ·
                have split6561 : u%19683=4322 ∨ u%19683=10883 ∨ u%19683=17444 := by omega
                rcases split6561 with h19683|h19683|h19683
                ·
                  have eq : u=4322+19683*(u/19683) := by omega
                  rw [eq] at pay cut ⊢
                  exact ShadowTernaryReserveRows2.row4322_19683 (u/19683) pay cut
                ·
                  have eq : u=10883+19683*(u/19683) := by omega
                  rw [eq] at pay cut ⊢
                  exact ShadowTernaryReserveRows2.row10883_19683 (u/19683) pay cut
                ·
                  have split19683 : u%59049=17444 ∨ u%59049=37127 ∨ u%59049=56810 := by omega
                  rcases split19683 with h59049|h59049|h59049
                  ·
                    have eq : u=17444+59049*(u/59049) := by omega
                    rw [eq] at pay cut ⊢
                    exact ShadowTernaryReserveRows2.row17444_59049 (u/59049) pay cut
                  ·
                    have eq : u=37127+59049*(u/59049) := by omega
                    rw [eq] at pay cut ⊢
                    exact ShadowTernaryReserveRows2.row37127_59049 (u/59049) pay cut
                  ·
                    have eq : u=56810+59049*(u/59049) := by omega
                    rw [eq] at pay cut ⊢
                    exact ShadowTernaryReserveRows2.row56810_59049 (u/59049) pay cut
              ·
                have eq : u=6509+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows2.row6509_6561 (u/6561) pay cut
      ·
        have eq : u=56+81*(u/81) := by omega
        rw [eq] at pay cut ⊢
        exact ShadowTernaryReserveRows1.row56_81 (u/81) pay cut
    ·
      have split27 : u%81=11 ∨ u%81=38 ∨ u%81=65 := by omega
      rcases split27 with h81|h81|h81
      ·
        have eq : u=11+81*(u/81) := by omega
        rw [eq] at pay cut ⊢
        exact ShadowTernaryReserveRows1.row11_81 (u/81) pay cut
      ·
        have eq : u=38+81*(u/81) := by omega
        rw [eq] at pay cut ⊢
        exact ShadowTernaryReserveRows1.row38_81 (u/81) pay cut
      ·
        exact base65 (by omega)
    ·
      have split27 : u%81=20 ∨ u%81=47 ∨ u%81=74 := by omega
      rcases split27 with h81|h81|h81
      ·
        have eq : u=20+81*(u/81) := by omega
        rw [eq] at pay cut ⊢
        exact ShadowTernaryReserveRows1.row20_81 (u/81) pay cut
      ·
        have eq : u=47+81*(u/81) := by omega
        rw [eq] at pay cut ⊢
        exact ShadowTernaryReserveRows1.row47_81 (u/81) pay cut
      ·
        have split81 : u%243=74 ∨ u%243=155 ∨ u%243=236 := by omega
        rcases split81 with h243|h243|h243
        ·
          have eq : u=74+243*(u/243) := by omega
          rw [eq] at pay cut ⊢
          exact ShadowTernaryReserveRows3.row74_243 (u/243) pay cut
        ·
          have eq : u=155+243*(u/243) := by omega
          rw [eq] at pay cut ⊢
          exact ShadowTernaryReserveRows3.row155_243 (u/243) pay cut
        ·
          have split243 : u%729=236 ∨ u%729=479 ∨ u%729=722 := by omega
          rcases split243 with h729|h729|h729
          ·
            have split729 : u%2187=236 ∨ u%2187=965 ∨ u%2187=1694 := by omega
            rcases split729 with h2187|h2187|h2187
            ·
              have eq : u=236+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row236_2187 (u/2187) pay cut
            ·
              have eq : u=965+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row965_2187 (u/2187) pay cut
            ·
              have split2187 : u%6561=1694 ∨ u%6561=3881 ∨ u%6561=6068 := by omega
              rcases split2187 with h6561|h6561|h6561
              ·
                have split6561 : u%19683=1694 ∨ u%19683=8255 ∨ u%19683=14816 := by omega
                rcases split6561 with h19683|h19683|h19683
                ·
                  have eq : u=1694+19683*(u/19683) := by omega
                  rw [eq] at pay cut ⊢
                  exact ShadowTernaryReserveRows3.row1694_19683 (u/19683) pay cut
                ·
                  have eq : u=8255+19683*(u/19683) := by omega
                  rw [eq] at pay cut ⊢
                  exact ShadowTernaryReserveRows3.row8255_19683 (u/19683) pay cut
                ·
                  have eq : u=14816+19683*(u/19683) := by omega
                  rw [eq] at pay cut ⊢
                  exact ShadowTernaryReserveRows3.row14816_19683 (u/19683) pay cut
              ·
                have eq : u=3881+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows3.row3881_6561 (u/6561) pay cut
              ·
                have eq : u=6068+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows3.row6068_6561 (u/6561) pay cut
          ·
            have split729 : u%2187=479 ∨ u%2187=1208 ∨ u%2187=1937 := by omega
            rcases split729 with h2187|h2187|h2187
            ·
              have eq : u=479+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row479_2187 (u/2187) pay cut
            ·
              have eq : u=1208+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row1208_2187 (u/2187) pay cut
            ·
              have eq : u=1937+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row1937_2187 (u/2187) pay cut
          ·
            have split729 : u%2187=722 ∨ u%2187=1451 ∨ u%2187=2180 := by omega
            rcases split729 with h2187|h2187|h2187
            ·
              have split2187 : u%6561=722 ∨ u%6561=2909 ∨ u%6561=5096 := by omega
              rcases split2187 with h6561|h6561|h6561
              ·
                have eq : u=722+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows3.row722_6561 (u/6561) pay cut
              ·
                have eq : u=2909+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows3.row2909_6561 (u/6561) pay cut
              ·
                have eq : u=5096+6561*(u/6561) := by omega
                rw [eq] at pay cut ⊢
                exact ShadowTernaryReserveRows3.row5096_6561 (u/6561) pay cut
            ·
              have eq : u=1451+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row1451_2187 (u/2187) pay cut
            ·
              have eq : u=2180+2187*(u/2187) := by omega
              rw [eq] at pay cut ⊢
              exact ShadowTernaryReserveRows3.row2180_2187 (u/2187) pay cut
  ·
    have split9 : u%27=5 ∨ u%27=14 ∨ u%27=23 := by omega
    rcases split9 with h27|h27|h27
    ·
      have eq : u=5+27*(u/27) := by omega
      rw [eq] at pay cut ⊢
      exact ShadowTernaryReserveRows1.row5_27 (u/27) pay cut
    ·
      have eq : u=14+27*(u/27) := by omega
      rw [eq] at pay cut ⊢
      exact ShadowTernaryReserveRows1.row14_27 (u/27) pay cut
    ·
      have eq : u=23+27*(u/27) := by omega
      rw [eq] at pay cut ⊢
      exact ShadowTernaryReserveRows1.row23_27 (u/27) pay cut
end ShadowTernaryReserveOne
