import ShadowBase65LowRows2
namespace ShadowBase65Bounded
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem param (j : Nat)
    (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(65+81*j)+1) → Transfer i) : Transfer (65+81*j) := by
  have split0 : j%2=0 ∨ j%2=1 := by omega
  rcases split0 with h0|h0
  ·
    have split1 : j%4=0 ∨ j%4=2 := by omega
    rcases split1 with h1|h1
    ·
      have split2 : j%8=0 ∨ j%8=4 := by omega
      rcases split2 with h2|h2
      ·
        have small : j%8=0 := by omega
        have eq : 65+81*j=65+648*(j/8) := by omega
        rw [eq] at pay ⊢
        exact ShadowBase65LowRows1.row1 (j/8) pay
      ·
        have small : j%8=4 := by omega
        have eq : 65+81*j=389+648*(j/8) := by omega
        rw [eq] at pay ⊢
        exact ShadowBase65LowRows1.row5 (j/8) pay
    ·
      have split2 : j%8=2 ∨ j%8=6 := by omega
      rcases split2 with h2|h2
      ·
        have split3 : j%16=2 ∨ j%16=10 := by omega
        rcases split3 with h3|h3
        ·
          have small : j%16=2 := by omega
          have eq : 65+81*j=227+1296*(j/16) := by omega
          rw [eq] at pay ⊢
          exact ShadowBase65LowRows2.row41 (j/16) pay
        ·
          have small : j%16=10 := by omega
          have eq : 65+81*j=875+1296*(j/16) := by omega
          rw [eq] at pay ⊢
          exact ShadowBase65LowRows2.row40 (j/16) pay
      ·
        apply ShadowTernaryHighTwoSources.high (65+81*j) (by exact ⟨(66+81*j)/24,by omega⟩)
        intro i nz size
        exact pay i nz (Nat.le_trans size (by omega))
  ·
    have split1 : j%4=1 ∨ j%4=3 := by omega
    rcases split1 with h1|h1
    ·
      have split2 : j%8=1 ∨ j%8=5 := by omega
      rcases split2 with h2|h2
      ·
        have split3 : j%16=1 ∨ j%16=9 := by omega
        rcases split3 with h3|h3
        ·
          have split4 : j%32=1 ∨ j%32=17 := by omega
          rcases split4 with h4|h4
          ·
            have small : j%32=1 := by omega
            have eq : 65+81*j=146+2592*(j/32) := by omega
            rw [eq] at pay ⊢
            exact ShadowBase65LowRows2.row39 (j/32) pay
          ·
            have split5 : j%64=17 ∨ j%64=49 := by omega
            rcases split5 with h5|h5
            ·
              have small : j%64=17 := by omega
              have eq : 65+81*j=1442+5184*(j/64) := by omega
              rw [eq] at pay ⊢
              exact ShadowBase65LowRows1.row8 (j/64) pay
            ·
              have small : j%64=49 := by omega
              have eq : 65+81*j=4034+5184*(j/64) := by omega
              rw [eq] at pay ⊢
              exact ShadowBase65LowRows1.row2 (j/64) pay
        ·
          have small : j%16=9 := by omega
          have eq : 65+81*j=794+1296*(j/16) := by omega
          rw [eq] at pay ⊢
          exact ShadowBase65LowRows2.row38 (j/16) pay
      ·
        have split3 : j%16=5 ∨ j%16=13 := by omega
        rcases split3 with h3|h3
        ·
          have split4 : j%32=5 ∨ j%32=21 := by omega
          rcases split4 with h4|h4
          ·
            have split5 : j%64=5 ∨ j%64=37 := by omega
            rcases split5 with h5|h5
            ·
              have small : j%64=5 := by omega
              have eq : 65+81*j=470+5184*(j/64) := by omega
              rw [eq] at pay ⊢
              exact ShadowBase65LowRows2.row18 (j/64) pay
            ·
              have split6 : j%128=37 ∨ j%128=101 := by omega
              rcases split6 with h6|h6
              ·
                have small : j%128=37 := by omega
                have eq : 65+81*j=3062+10368*(j/128) := by omega
                rw [eq] at pay ⊢
                exact ShadowBase65LowRows2.row23 (j/128) pay
              ·
                have small : j%128=101 := by omega
                have eq : 65+81*j=8246+10368*(j/128) := by omega
                rw [eq] at pay ⊢
                exact ShadowBase65LowRows2.row21 (j/128) pay
          ·
            have small : j%32=21 := by omega
            have eq : 65+81*j=1766+2592*(j/32) := by omega
            rw [eq] at pay ⊢
            exact ShadowBase65LowRows2.row42 (j/32) pay
        ·
          have split4 : j%32=13 ∨ j%32=29 := by omega
          rcases split4 with h4|h4
          ·
            have small : j%32=13 := by omega
            have eq : 65+81*j=1118+2592*(j/32) := by omega
            rw [eq] at pay ⊢
            exact ShadowBase65LowRows2.row19 (j/32) pay
          ·
            have small : j%32=29 := by omega
            have eq : 65+81*j=2414+2592*(j/32) := by omega
            rw [eq] at pay ⊢
            exact ShadowBase65LowRows1.row17 (j/32) pay
    ·
      have split2 : j%8=3 ∨ j%8=7 := by omega
      rcases split2 with h2|h2
      ·
        have split3 : j%16=3 ∨ j%16=11 := by omega
        rcases split3 with h3|h3
        ·
          have small : j%16=3 := by omega
          have eq : 65+81*j=308+1296*(j/16) := by omega
          rw [eq] at pay ⊢
          exact ShadowBase65LowRows1.row4 (j/16) pay
        ·
          have small : j%16=11 := by omega
          have eq : 65+81*j=956+1296*(j/16) := by omega
          rw [eq] at pay ⊢
          exact ShadowBase65LowRows1.row16 (j/16) pay
      ·
        have small : j%8=7 := by omega
        have eq : 65+81*j=632+648*(j/8) := by omega
        rw [eq] at pay ⊢
        exact ShadowBase65LowRows1.row0 (j/8) pay
theorem bounded (u : Nat) (phase : u%81=65)
    (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*u+1) → Transfer i) : Transfer u := by
  have eq : u=65+81*(u/81) := by omega
  rw [eq] at pay ⊢
  exact param (u/81) pay
end ShadowBase65Bounded
