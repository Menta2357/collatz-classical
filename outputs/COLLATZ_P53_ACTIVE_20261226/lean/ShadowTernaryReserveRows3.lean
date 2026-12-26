import ShadowTernaryReserveRows2
namespace ShadowTernaryReserveRows3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem row74_243 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(74+243*j)+1) → Transfer i)
    (cut : Converges (X (74+243*j)) → Converges (9*(74+243*j)+8)) : Transfer (74+243*j) := by
  have A := meet_sound ⟨5666,18432⟩ 11 ⟨674,2187⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨50996,165888⟩ 11 ⟨2018,6561⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (1888+6144*j)) 11 = orbit (9*(74+243*j)+8) 0 := by
    rw [show X (1888+6144*j) = 5666+18432*j by unfold X; omega,
        show 9*(74+243*j)+8 = 674+2187*j by omega]
    exact A
  have Hy : orbit (Y (1888+6144*j)) 11 = orbit (Y (74+243*j)) 0 := by
    rw [show Y (1888+6144*j) = 50996+165888*j by unfold Y; omega,
        show Y (74+243*j) = 2018+6561*j by unfold Y; omega]
    exact B
  have paid : Transfer (1888+6144*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row155_243 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(155+243*j)+1) → Transfer i)
    (cut : Converges (X (155+243*j)) → Converges (9*(155+243*j)+8)) : Transfer (155+243*j) := by
  have A := meet_sound ⟨11810,18432⟩ 11 ⟨1403,2187⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨106292,165888⟩ 11 ⟨4205,6561⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (3936+6144*j)) 11 = orbit (9*(155+243*j)+8) 0 := by
    rw [show X (3936+6144*j) = 11810+18432*j by unfold X; omega,
        show 9*(155+243*j)+8 = 1403+2187*j by omega]
    exact A
  have Hy : orbit (Y (3936+6144*j)) 11 = orbit (Y (155+243*j)) 0 := by
    rw [show Y (3936+6144*j) = 106292+165888*j by unfold Y; omega,
        show Y (155+243*j) = 4205+6561*j by unfold Y; omega]
    exact B
  have paid : Transfer (3936+6144*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row236_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(236+2187*j)+1) → Transfer i)
    (cut : Converges (X (236+2187*j)) → Converges (9*(236+2187*j)+8)) : Transfer (236+2187*j) := by
  have A := meet_sound ⟨7979,73728⟩ 13 ⟨2132,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨71813,663552⟩ 13 ⟨6392,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (2659+24576*j)) 13 = orbit (9*(236+2187*j)+8) 0 := by
    rw [show X (2659+24576*j) = 7979+73728*j by unfold X; omega,
        show 9*(236+2187*j)+8 = 2132+19683*j by omega]
    exact A
  have Hy : orbit (Y (2659+24576*j)) 13 = orbit (Y (236+2187*j)) 0 := by
    rw [show Y (2659+24576*j) = 71813+663552*j by unfold Y; omega,
        show Y (236+2187*j) = 6392+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (2659+24576*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row479_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(479+2187*j)+1) → Transfer i)
    (cut : Converges (X (479+2187*j)) → Converges (9*(479+2187*j)+8)) : Transfer (479+2187*j) := by
  have A := meet_sound ⟨32342,147456⟩ 14 ⟨4319,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨291080,1327104⟩ 14 ⟨12953,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (10780+49152*j)) 14 = orbit (9*(479+2187*j)+8) 0 := by
    rw [show X (10780+49152*j) = 32342+147456*j by unfold X; omega,
        show 9*(479+2187*j)+8 = 4319+19683*j by omega]
    exact A
  have Hy : orbit (Y (10780+49152*j)) 14 = orbit (Y (479+2187*j)) 0 := by
    rw [show Y (10780+49152*j) = 291080+1327104*j by unfold Y; omega,
        show Y (479+2187*j) = 12953+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (10780+49152*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row965_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(965+2187*j)+1) → Transfer i)
    (cut : Converges (X (965+2187*j)) → Converges (9*(965+2187*j)+8)) : Transfer (965+2187*j) := by
  have A := meet_sound ⟨32555,73728⟩ 13 ⟨8693,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨292997,663552⟩ 13 ⟨26075,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (10851+24576*j)) 13 = orbit (9*(965+2187*j)+8) 0 := by
    rw [show X (10851+24576*j) = 32555+73728*j by unfold X; omega,
        show 9*(965+2187*j)+8 = 8693+19683*j by omega]
    exact A
  have Hy : orbit (Y (10851+24576*j)) 13 = orbit (Y (965+2187*j)) 0 := by
    rw [show Y (10851+24576*j) = 292997+663552*j by unfold Y; omega,
        show Y (965+2187*j) = 26075+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (10851+24576*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row1208_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(1208+2187*j)+1) → Transfer i)
    (cut : Converges (X (1208+2187*j)) → Converges (9*(1208+2187*j)+8)) : Transfer (1208+2187*j) := by
  have A := meet_sound ⟨325976,589824⟩ 16 ⟨10880,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨2933786,5308416⟩ 16 ⟨32636,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (108658+196608*j)) 16 = orbit (9*(1208+2187*j)+8) 0 := by
    rw [show X (108658+196608*j) = 325976+589824*j by unfold X; omega,
        show 9*(1208+2187*j)+8 = 10880+19683*j by omega]
    exact A
  have Hy : orbit (Y (108658+196608*j)) 16 = orbit (Y (1208+2187*j)) 0 := by
    rw [show Y (108658+196608*j) = 2933786+5308416*j by unfold Y; omega,
        show Y (1208+2187*j) = 32636+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (108658+196608*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row1451_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(1451+2187*j)+1) → Transfer i)
    (cut : Converges (X (1451+2187*j)) → Converges (9*(1451+2187*j)+8)) : Transfer (1451+2187*j) := by
  have A := meet_sound ⟨1566056,2359296⟩ 18 ⟨13067,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨14094506,21233664⟩ 18 ⟨39197,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (522018+786432*j)) 18 = orbit (9*(1451+2187*j)+8) 0 := by
    rw [show X (522018+786432*j) = 1566056+2359296*j by unfold X; omega,
        show 9*(1451+2187*j)+8 = 13067+19683*j by omega]
    exact A
  have Hy : orbit (Y (522018+786432*j)) 18 = orbit (Y (1451+2187*j)) 0 := by
    rw [show Y (522018+786432*j) = 14094506+21233664*j by unfold Y; omega,
        show Y (1451+2187*j) = 39197+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (522018+786432*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row1937_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(1937+2187*j)+1) → Transfer i)
    (cut : Converges (X (1937+2187*j)) → Converges (9*(1937+2187*j)+8)) : Transfer (1937+2187*j) := by
  have A := meet_sound ⟨130646,147456⟩ 14 ⟨17441,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1175816,1327104⟩ 14 ⟨52319,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (43548+49152*j)) 14 = orbit (9*(1937+2187*j)+8) 0 := by
    rw [show X (43548+49152*j) = 130646+147456*j by unfold X; omega,
        show 9*(1937+2187*j)+8 = 17441+19683*j by omega]
    exact A
  have Hy : orbit (Y (43548+49152*j)) 14 = orbit (Y (1937+2187*j)) 0 := by
    rw [show Y (43548+49152*j) = 1175816+1327104*j by unfold Y; omega,
        show Y (1937+2187*j) = 52319+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (43548+49152*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row2180_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(2180+2187*j)+1) → Transfer i)
    (cut : Converges (X (2180+2187*j)) → Converges (9*(2180+2187*j)+8)) : Transfer (2180+2187*j) := by
  have A := meet_sound ⟨2352488,2359296⟩ 18 ⟨19628,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨21172394,21233664⟩ 18 ⟨58880,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (784162+786432*j)) 18 = orbit (9*(2180+2187*j)+8) 0 := by
    rw [show X (784162+786432*j) = 2352488+2359296*j by unfold X; omega,
        show 9*(2180+2187*j)+8 = 19628+19683*j by omega]
    exact A
  have Hy : orbit (Y (784162+786432*j)) 18 = orbit (Y (2180+2187*j)) 0 := by
    rw [show Y (784162+786432*j) = 21172394+21233664*j by unfold Y; omega,
        show Y (2180+2187*j) = 58880+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (784162+786432*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row722_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(722+6561*j)+1) → Transfer i)
    (cut : Converges (X (722+6561*j)) → Converges (9*(722+6561*j)+8)) : Transfer (722+6561*j) := by
  have A := meet_sound ⟨519752,4718592⟩ 19 ⟨6506,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨4677770,42467328⟩ 19 ⟨19514,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (173250+1572864*j)) 19 = orbit (9*(722+6561*j)+8) 0 := by
    rw [show X (173250+1572864*j) = 519752+4718592*j by unfold X; omega,
        show 9*(722+6561*j)+8 = 6506+59049*j by omega]
    exact A
  have Hy : orbit (Y (173250+1572864*j)) 19 = orbit (Y (722+6561*j)) 0 := by
    rw [show Y (173250+1572864*j) = 4677770+42467328*j by unfold Y; omega,
        show Y (722+6561*j) = 19514+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (173250+1572864*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row2909_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(2909+6561*j)+1) → Transfer i)
    (cut : Converges (X (2909+6561*j)) → Converges (9*(2909+6561*j)+8)) : Transfer (2909+6561*j) := by
  have A := meet_sound ⟨1046306,2359296⟩ 18 ⟨26189,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨9416756,21233664⟩ 18 ⟨78563,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (348768+786432*j)) 18 = orbit (9*(2909+6561*j)+8) 0 := by
    rw [show X (348768+786432*j) = 1046306+2359296*j by unfold X; omega,
        show 9*(2909+6561*j)+8 = 26189+59049*j by omega]
    exact A
  have Hy : orbit (Y (348768+786432*j)) 18 = orbit (Y (2909+6561*j)) 0 := by
    rw [show Y (348768+786432*j) = 9416756+21233664*j by unfold Y; omega,
        show Y (2909+6561*j) = 78563+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (348768+786432*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row5096_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(5096+6561*j)+1) → Transfer i)
    (cut : Converges (X (5096+6561*j)) → Converges (9*(5096+6561*j)+8)) : Transfer (5096+6561*j) := by
  have A := meet_sound ⟨1832738,2359296⟩ 18 ⟨45872,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨16494644,21233664⟩ 18 ⟨137612,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (610912+786432*j)) 18 = orbit (9*(5096+6561*j)+8) 0 := by
    rw [show X (610912+786432*j) = 1832738+2359296*j by unfold X; omega,
        show 9*(5096+6561*j)+8 = 45872+59049*j by omega]
    exact A
  have Hy : orbit (Y (610912+786432*j)) 18 = orbit (Y (5096+6561*j)) 0 := by
    rw [show Y (610912+786432*j) = 16494644+21233664*j by unfold Y; omega,
        show Y (5096+6561*j) = 137612+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (610912+786432*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row3881_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(3881+6561*j)+1) → Transfer i)
    (cut : Converges (X (3881+6561*j)) → Converges (9*(3881+6561*j)+8)) : Transfer (3881+6561*j) := by
  have A := meet_sound ⟨87239,147456⟩ 14 ⟨34937,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨785153,1327104⟩ 14 ⟨104807,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (29079+49152*j)) 14 = orbit (9*(3881+6561*j)+8) 0 := by
    rw [show X (29079+49152*j) = 87239+147456*j by unfold X; omega,
        show 9*(3881+6561*j)+8 = 34937+59049*j by omega]
    exact A
  have Hy : orbit (Y (29079+49152*j)) 14 = orbit (Y (3881+6561*j)) 0 := by
    rw [show Y (29079+49152*j) = 785153+1327104*j by unfold Y; omega,
        show Y (3881+6561*j) = 104807+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (29079+49152*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row6068_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(6068+6561*j)+1) → Transfer i)
    (cut : Converges (X (6068+6561*j)) → Converges (9*(6068+6561*j)+8)) : Transfer (6068+6561*j) := by
  have A := meet_sound ⟨136391,147456⟩ 14 ⟨54620,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1227521,1327104⟩ 14 ⟨163856,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (45463+49152*j)) 14 = orbit (9*(6068+6561*j)+8) 0 := by
    rw [show X (45463+49152*j) = 136391+147456*j by unfold X; omega,
        show 9*(6068+6561*j)+8 = 54620+59049*j by omega]
    exact A
  have Hy : orbit (Y (45463+49152*j)) 14 = orbit (Y (6068+6561*j)) 0 := by
    rw [show Y (45463+49152*j) = 1227521+1327104*j by unfold Y; omega,
        show Y (6068+6561*j) = 163856+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (45463+49152*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row1694_19683 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(1694+19683*j)+1) → Transfer i)
    (cut : Converges (X (1694+19683*j)) → Converges (9*(1694+19683*j)+8)) : Transfer (1694+19683*j) := by
  have A := meet_sound ⟨50783,589824⟩ 16 ⟨15254,177147⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨457049,5308416⟩ 16 ⟨45758,531441⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (16927+196608*j)) 16 = orbit (9*(1694+19683*j)+8) 0 := by
    rw [show X (16927+196608*j) = 50783+589824*j by unfold X; omega,
        show 9*(1694+19683*j)+8 = 15254+177147*j by omega]
    exact A
  have Hy : orbit (Y (16927+196608*j)) 16 = orbit (Y (1694+19683*j)) 0 := by
    rw [show Y (16927+196608*j) = 457049+5308416*j by unfold Y; omega,
        show Y (1694+19683*j) = 45758+531441*j by unfold Y; omega]
    exact B
  have paid : Transfer (16927+196608*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row8255_19683 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(8255+19683*j)+1) → Transfer i)
    (cut : Converges (X (8255+19683*j)) → Converges (9*(8255+19683*j)+8)) : Transfer (8255+19683*j) := by
  have A := meet_sound ⟨63332273,150994944⟩ 24 ⟨74303,177147⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨569990459,1358954496⟩ 24 ⟨222905,531441⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (21110757+50331648*j)) 24 = orbit (9*(8255+19683*j)+8) 0 := by
    rw [show X (21110757+50331648*j) = 63332273+150994944*j by unfold X; omega,
        show 9*(8255+19683*j)+8 = 74303+177147*j by omega]
    exact A
  have Hy : orbit (Y (21110757+50331648*j)) 24 = orbit (Y (8255+19683*j)) 0 := by
    rw [show Y (21110757+50331648*j) = 569990459+1358954496*j by unfold Y; omega,
        show Y (8255+19683*j) = 222905+531441*j by unfold Y; omega]
    exact B
  have paid : Transfer (21110757+50331648*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row14816_19683 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(14816+19683*j)+1) → Transfer i)
    (cut : Converges (X (14816+19683*j)) → Converges (9*(14816+19683*j)+8)) : Transfer (14816+19683*j) := by
  have A := meet_sound ⟨443999,589824⟩ 16 ⟨133352,177147⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨3995993,5308416⟩ 16 ⟨400052,531441⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (147999+196608*j)) 16 = orbit (9*(14816+19683*j)+8) 0 := by
    rw [show X (147999+196608*j) = 443999+589824*j by unfold X; omega,
        show 9*(14816+19683*j)+8 = 133352+177147*j by omega]
    exact A
  have Hy : orbit (Y (147999+196608*j)) 16 = orbit (Y (14816+19683*j)) 0 := by
    rw [show Y (147999+196608*j) = 3995993+5308416*j by unfold Y; omega,
        show Y (14816+19683*j) = 400052+531441*j by unfold Y; omega]
    exact B
  have paid : Transfer (147999+196608*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
end ShadowTernaryReserveRows3
