import ShadowTernaryReserveRows1
namespace ShadowTernaryReserveRows2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem row29_243 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(29+243*j)+1) → Transfer i)
    (cut : Converges (X (29+243*j)) → Converges (9*(29+243*j)+8)) : Transfer (29+243*j) := by
  have A := meet_sound ⟨563,4608⟩ 9 ⟨269,2187⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨5069,41472⟩ 9 ⟨803,6561⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (187+1536*j)) 9 = orbit (9*(29+243*j)+8) 0 := by
    rw [show X (187+1536*j) = 563+4608*j by unfold X; omega,
        show 9*(29+243*j)+8 = 269+2187*j by omega]
    exact A
  have Hy : orbit (Y (187+1536*j)) 9 = orbit (Y (29+243*j)) 0 := by
    rw [show Y (187+1536*j) = 5069+41472*j by unfold Y; omega,
        show Y (29+243*j) = 803+6561*j by unfold Y; omega]
    exact B
  have paid : Transfer (187+1536*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row110_243 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(110+243*j)+1) → Transfer i)
    (cut : Converges (X (110+243*j)) → Converges (9*(110+243*j)+8)) : Transfer (110+243*j) := by
  have A := meet_sound ⟨2099,4608⟩ 9 ⟨998,2187⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨18893,41472⟩ 9 ⟨2990,6561⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (699+1536*j)) 9 = orbit (9*(110+243*j)+8) 0 := by
    rw [show X (699+1536*j) = 2099+4608*j by unfold X; omega,
        show 9*(110+243*j)+8 = 998+2187*j by omega]
    exact A
  have Hy : orbit (Y (699+1536*j)) 9 = orbit (Y (110+243*j)) 0 := by
    rw [show Y (699+1536*j) = 18893+41472*j by unfold Y; omega,
        show Y (110+243*j) = 2990+6561*j by unfold Y; omega]
    exact B
  have paid : Transfer (699+1536*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row677_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(677+2187*j)+1) → Transfer i)
    (cut : Converges (X (677+2187*j)) → Converges (9*(677+2187*j)+8)) : Transfer (677+2187*j) := by
  have A := meet_sound ⟨93577856,301989888⟩ 25 ⟨6101,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨842200706,2717908992⟩ 25 ⟨18299,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (31192618+100663296*j)) 25 = orbit (9*(677+2187*j)+8) 0 := by
    rw [show X (31192618+100663296*j) = 93577856+301989888*j by unfold X; omega,
        show 9*(677+2187*j)+8 = 6101+19683*j by omega]
    exact A
  have Hy : orbit (Y (31192618+100663296*j)) 25 = orbit (Y (677+2187*j)) 0 := by
    rw [show Y (31192618+100663296*j) = 842200706+2717908992*j by unfold Y; omega,
        show Y (677+2187*j) = 18299+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (31192618+100663296*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row1406_2187 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(1406+2187*j)+1) → Transfer i)
    (cut : Converges (X (1406+2187*j)) → Converges (9*(1406+2187*j)+8)) : Transfer (1406+2187*j) := by
  have A := meet_sound ⟨194241152,301989888⟩ 25 ⟨12662,19683⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1748170370,2717908992⟩ 25 ⟨37982,59049⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (64747050+100663296*j)) 25 = orbit (9*(1406+2187*j)+8) 0 := by
    rw [show X (64747050+100663296*j) = 194241152+301989888*j by unfold X; omega,
        show 9*(1406+2187*j)+8 = 12662+19683*j by omega]
    exact A
  have Hy : orbit (Y (64747050+100663296*j)) 25 = orbit (Y (1406+2187*j)) 0 := by
    rw [show Y (64747050+100663296*j) = 1748170370+2717908992*j by unfold Y; omega,
        show Y (1406+2187*j) = 37982+59049*j by unfold Y; omega]
    exact B
  have paid : Transfer (64747050+100663296*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row2135_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(2135+6561*j)+1) → Transfer i)
    (cut : Converges (X (2135+6561*j)) → Converges (9*(2135+6561*j)+8)) : Transfer (2135+6561*j) := by
  have A := meet_sound ⟨3071921,9437184⟩ 20 ⟨19223,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨27647291,84934656⟩ 20 ⟨57665,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (1023973+3145728*j)) 20 = orbit (9*(2135+6561*j)+8) 0 := by
    rw [show X (1023973+3145728*j) = 3071921+9437184*j by unfold X; omega,
        show 9*(2135+6561*j)+8 = 19223+59049*j by omega]
    exact A
  have Hy : orbit (Y (1023973+3145728*j)) 20 = orbit (Y (2135+6561*j)) 0 := by
    rw [show Y (1023973+3145728*j) = 27647291+84934656*j by unfold Y; omega,
        show Y (2135+6561*j) = 57665+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (1023973+3145728*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row6509_6561 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(6509+6561*j)+1) → Transfer i)
    (cut : Converges (X (6509+6561*j)) → Converges (9*(6509+6561*j)+8)) : Transfer (6509+6561*j) := by
  have A := meet_sound ⟨9363377,9437184⟩ 20 ⟨58589,59049⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨84270395,84934656⟩ 20 ⟨175763,177147⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (3121125+3145728*j)) 20 = orbit (9*(6509+6561*j)+8) 0 := by
    rw [show X (3121125+3145728*j) = 9363377+9437184*j by unfold X; omega,
        show 9*(6509+6561*j)+8 = 58589+59049*j by omega]
    exact A
  have Hy : orbit (Y (3121125+3145728*j)) 20 = orbit (Y (6509+6561*j)) 0 := by
    rw [show Y (3121125+3145728*j) = 84270395+84934656*j by unfold Y; omega,
        show Y (6509+6561*j) = 175763+177147*j by unfold Y; omega]
    exact B
  have paid : Transfer (3121125+3145728*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row4322_19683 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(4322+19683*j)+1) → Transfer i)
    (cut : Converges (X (4322+19683*j)) → Converges (9*(4322+19683*j)+8)) : Transfer (4322+19683*j) := by
  have A := meet_sound ⟨67913310848,309237645312⟩ 35 ⟨38906,177147⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨611219797634,2783138807808⟩ 35 ⟨116714,531441⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (22637770282+103079215104*j)) 35 = orbit (9*(4322+19683*j)+8) 0 := by
    rw [show X (22637770282+103079215104*j) = 67913310848+309237645312*j by unfold X; omega,
        show 9*(4322+19683*j)+8 = 38906+177147*j by omega]
    exact A
  have Hy : orbit (Y (22637770282+103079215104*j)) 35 = orbit (Y (4322+19683*j)) 0 := by
    rw [show Y (22637770282+103079215104*j) = 611219797634+2783138807808*j by unfold Y; omega,
        show Y (4322+19683*j) = 116714+531441*j by unfold Y; omega]
    exact B
  have paid : Transfer (22637770282+103079215104*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row10883_19683 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(10883+19683*j)+1) → Transfer i)
    (cut : Converges (X (10883+19683*j)) → Converges (9*(10883+19683*j)+8)) : Transfer (10883+19683*j) := by
  have A := meet_sound ⟨170992525952,309237645312⟩ 35 ⟨97955,177147⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1538932733570,2783138807808⟩ 35 ⟨293861,531441⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (56997508650+103079215104*j)) 35 = orbit (9*(10883+19683*j)+8) 0 := by
    rw [show X (56997508650+103079215104*j) = 170992525952+309237645312*j by unfold X; omega,
        show 9*(10883+19683*j)+8 = 97955+177147*j by omega]
    exact A
  have Hy : orbit (Y (56997508650+103079215104*j)) 35 = orbit (Y (10883+19683*j)) 0 := by
    rw [show Y (56997508650+103079215104*j) = 1538932733570+2783138807808*j by unfold Y; omega,
        show Y (10883+19683*j) = 293861+531441*j by unfold Y; omega]
    exact B
  have paid : Transfer (56997508650+103079215104*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row17444_59049 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(17444+59049*j)+1) → Transfer i)
    (cut : Converges (X (17444+59049*j)) → Converges (9*(17444+59049*j)+8)) : Transfer (17444+59049*j) := by
  have A := meet_sound ⟨11151995,37748736⟩ 22 ⟨157004,531441⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨100367957,339738624⟩ 22 ⟨471008,1594323⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (3717331+12582912*j)) 22 = orbit (9*(17444+59049*j)+8) 0 := by
    rw [show X (3717331+12582912*j) = 11151995+37748736*j by unfold X; omega,
        show 9*(17444+59049*j)+8 = 157004+531441*j by omega]
    exact A
  have Hy : orbit (Y (3717331+12582912*j)) 22 = orbit (Y (17444+59049*j)) 0 := by
    rw [show Y (3717331+12582912*j) = 100367957+339738624*j by unfold Y; omega,
        show Y (17444+59049*j) = 471008+1594323*j by unfold Y; omega]
    exact B
  have paid : Transfer (3717331+12582912*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row56810_59049 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(56810+59049*j)+1) → Transfer i)
    (cut : Converges (X (56810+59049*j)) → Converges (9*(56810+59049*j)+8)) : Transfer (56810+59049*j) := by
  have A := meet_sound ⟨36317819,37748736⟩ 22 ⟨511298,531441⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨326860373,339738624⟩ 22 ⟨1533890,1594323⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (12105939+12582912*j)) 22 = orbit (9*(56810+59049*j)+8) 0 := by
    rw [show X (12105939+12582912*j) = 36317819+37748736*j by unfold X; omega,
        show 9*(56810+59049*j)+8 = 511298+531441*j by omega]
    exact A
  have Hy : orbit (Y (12105939+12582912*j)) 22 = orbit (Y (56810+59049*j)) 0 := by
    rw [show Y (12105939+12582912*j) = 326860373+339738624*j by unfold Y; omega,
        show Y (56810+59049*j) = 1533890+1594323*j by unfold Y; omega]
    exact B
  have paid : Transfer (12105939+12582912*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row37127_59049 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(37127+59049*j)+1) → Transfer i)
    (cut : Converges (X (37127+59049*j)) → Converges (9*(37127+59049*j)+8)) : Transfer (37127+59049*j) := by
  have A := meet_sound ⟨47469839,75497472⟩ 23 ⟨334151,531441⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨427228553,679477248⟩ 23 ⟨1002449,1594323⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (15823279+25165824*j)) 23 = orbit (9*(37127+59049*j)+8) 0 := by
    rw [show X (15823279+25165824*j) = 47469839+75497472*j by unfold X; omega,
        show 9*(37127+59049*j)+8 = 334151+531441*j by omega]
    exact A
  have Hy : orbit (Y (15823279+25165824*j)) 23 = orbit (Y (37127+59049*j)) 0 := by
    rw [show Y (15823279+25165824*j) = 427228553+679477248*j by unfold Y; omega,
        show Y (37127+59049*j) = 1002449+1594323*j by unfold Y; omega]
    exact B
  have paid : Transfer (15823279+25165824*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row191_729 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(191+729*j)+1) → Transfer i)
    (cut : Converges (X (191+729*j)) → Converges (9*(191+729*j)+8)) : Transfer (191+729*j) := by
  have A := meet_sound ⟨2423,9216⟩ 10 ⟨1727,6561⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨21809,82944⟩ 10 ⟨5177,19683⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (807+3072*j)) 10 = orbit (9*(191+729*j)+8) 0 := by
    rw [show X (807+3072*j) = 2423+9216*j by unfold X; omega,
        show 9*(191+729*j)+8 = 1727+6561*j by omega]
    exact A
  have Hy : orbit (Y (807+3072*j)) 10 = orbit (Y (191+729*j)) 0 := by
    rw [show Y (807+3072*j) = 21809+82944*j by unfold Y; omega,
        show Y (191+729*j) = 5177+19683*j by unfold Y; omega]
    exact B
  have paid : Transfer (807+3072*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row434_729 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(434+729*j)+1) → Transfer i)
    (cut : Converges (X (434+729*j)) → Converges (9*(434+729*j)+8)) : Transfer (434+729*j) := by
  have A := meet_sound ⟨5495,9216⟩ 10 ⟨3914,6561⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨49457,82944⟩ 10 ⟨11738,19683⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (1831+3072*j)) 10 = orbit (9*(434+729*j)+8) 0 := by
    rw [show X (1831+3072*j) = 5495+9216*j by unfold X; omega,
        show 9*(434+729*j)+8 = 3914+6561*j by omega]
    exact A
  have Hy : orbit (Y (1831+3072*j)) 10 = orbit (Y (434+729*j)) 0 := by
    rw [show Y (1831+3072*j) = 49457+82944*j by unfold Y; omega,
        show Y (434+729*j) = 11738+19683*j by unfold Y; omega]
    exact B
  have paid : Transfer (1831+3072*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
end ShadowTernaryReserveRows2
