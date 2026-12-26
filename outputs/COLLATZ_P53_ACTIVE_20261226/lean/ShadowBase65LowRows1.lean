import ShadowTernaryHighTwoSources
namespace ShadowBase65LowRows1
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem row0 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(632+648*j)+1) → Transfer i) : Transfer (632+648*j) := by
  have p0 : Transfer (843+864*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (3796+3888*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨1898,1944⟩ 2 ⟨2531,2592⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (632+648*j)) 2 = orbit (X (843+864*j)) 4 := by
    rw [show X (632+648*j) = 1898+1944*j by unfold X; omega,
        show X (843+864*j) = 2531+2592*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨22781,23328⟩ 3 ⟨11390,11664⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (843+864*j)) 3 = orbit (X (3796+3888*j)) 2 := by
    rw [show Y (843+864*j) = 22781+23328*j by unfold Y; omega,
        show X (3796+3888*j) = 11390+11664*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨102512,104976⟩ 4 ⟨17084,17496⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (3796+3888*j)) 4 = orbit (Y (632+648*j)) 3 := by
    rw [show Y (3796+3888*j) = 102512+104976*j by unfold Y; omega,
        show Y (632+648*j) = 17084+17496*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row1 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(65+648*j)+1) → Transfer i) : Transfer (65+648*j) := by
  have p0 : Transfer (8418+82944*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (16834+165888*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨197,1944⟩ 1 ⟨25256,248832⟩ 8 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (65+648*j)) 1 = orbit (X (8418+82944*j)) 8 := by
    rw [show X (65+648*j) = 197+1944*j by unfold X; omega,
        show X (8418+82944*j) = 25256+248832*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨227306,2239488⟩ 6 ⟨50504,497664⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (8418+82944*j)) 6 = orbit (X (16834+165888*j)) 7 := by
    rw [show Y (8418+82944*j) = 227306+2239488*j by unfold Y; omega,
        show X (16834+165888*j) = 50504+497664*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨454538,4478976⟩ 10 ⟨1775,17496⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (16834+165888*j)) 10 = orbit (Y (65+648*j)) 2 := by
    rw [show Y (16834+165888*j) = 454538+4478976*j by unfold Y; omega,
        show Y (65+648*j) = 1775+17496*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row2 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(4034+5184*j)+1) → Transfer i) : Transfer (4034+5184*j) := by
  have p0 : Transfer (1008+1296*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (5379+6912*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨12104,15552⟩ 2 ⟨3026,3888⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (4034+5184*j)) 2 = orbit (X (1008+1296*j)) 0 := by
    rw [show X (4034+5184*j) = 12104+15552*j by unfold X; omega,
        show X (1008+1296*j) = 3026+3888*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨27236,34992⟩ 0 ⟨16139,20736⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (1008+1296*j)) 0 = orbit (X (5379+6912*j)) 4 := by
    rw [show Y (1008+1296*j) = 27236+34992*j by unfold Y; omega,
        show X (5379+6912*j) = 16139+20736*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨145253,186624⟩ 8 ⟨108938,139968⟩ 6 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (5379+6912*j)) 8 = orbit (Y (4034+5184*j)) 6 := by
    rw [show Y (5379+6912*j) = 145253+186624*j by unfold Y; omega,
        show Y (4034+5184*j) = 108938+139968*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row4 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(308+1296*j)+1) → Transfer i) : Transfer (308+1296*j) := by
  have p0 : Transfer (4386+18432*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨926,3888⟩ 0 ⟨13160,55296⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (308+1296*j)) 0 = orbit (X (4386+18432*j)) 7 := by
    rw [show X (308+1296*j) = 926+3888*j by unfold X; omega,
        show X (4386+18432*j) = 13160+55296*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨118442,497664⟩ 11 ⟨8336,34992⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (4386+18432*j)) 11 = orbit (Y (308+1296*j)) 4 := by
    rw [show Y (4386+18432*j) = 118442+497664*j by unfold Y; omega,
        show Y (308+1296*j) = 8336+34992*j by unfold Y; omega]
    exact T1
  intro hx
  have h0 := p0 (transport H0 hx)
  exact transport H1 h0
theorem row5 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(389+648*j)+1) → Transfer i) : Transfer (389+648*j) := by
  have p0 : Transfer (49890+82944*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (99778+165888*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨1169,1944⟩ 1 ⟨149672,248832⟩ 8 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (389+648*j)) 1 = orbit (X (49890+82944*j)) 8 := by
    rw [show X (389+648*j) = 1169+1944*j by unfold X; omega,
        show X (49890+82944*j) = 149672+248832*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨1347050,2239488⟩ 6 ⟨299336,497664⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (49890+82944*j)) 6 = orbit (X (99778+165888*j)) 7 := by
    rw [show Y (49890+82944*j) = 1347050+2239488*j by unfold Y; omega,
        show X (99778+165888*j) = 299336+497664*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨2694026,4478976⟩ 10 ⟨10523,17496⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (99778+165888*j)) 10 = orbit (Y (389+648*j)) 2 := by
    rw [show Y (99778+165888*j) = 2694026+4478976*j by unfold Y; omega,
        show Y (389+648*j) = 10523+17496*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row8 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(1442+5184*j)+1) → Transfer i) : Transfer (1442+5184*j) := by
  have p0 : Transfer (480+1728*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨4328,15552⟩ 2 ⟨1442,5184⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (1442+5184*j)) 2 = orbit (X (480+1728*j)) 2 := by
    rw [show X (1442+5184*j) = 4328+15552*j by unfold X; omega,
        show X (480+1728*j) = 1442+5184*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨12980,46656⟩ 6 ⟨38954,139968⟩ 6 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (480+1728*j)) 6 = orbit (Y (1442+5184*j)) 6 := by
    rw [show Y (480+1728*j) = 12980+46656*j by unfold Y; omega,
        show Y (1442+5184*j) = 38954+139968*j by unfold Y; omega]
    exact T1
  intro hx
  have h0 := p0 (transport H0 hx)
  exact transport H1 h0
theorem row16 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(956+1296*j)+1) → Transfer i) : Transfer (956+1296*j) := by
  have p0 : Transfer (1275+1728*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨2870,3888⟩ 2 ⟨3827,5184⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (956+1296*j)) 2 = orbit (X (1275+1728*j)) 4 := by
    rw [show X (956+1296*j) = 2870+3888*j by unfold X; omega,
        show X (1275+1728*j) = 3827+5184*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨34445,46656⟩ 6 ⟨25832,34992⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (1275+1728*j)) 6 = orbit (Y (956+1296*j)) 4 := by
    rw [show Y (1275+1728*j) = 34445+46656*j by unfold Y; omega,
        show Y (956+1296*j) = 25832+34992*j by unfold Y; omega]
    exact T1
  intro hx
  have h0 := p0 (transport H0 hx)
  exact transport H1 h0
theorem row17 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(2414+2592*j)+1) → Transfer i) : Transfer (2414+2592*j) := by
  have p0 : Transfer (603+648*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (57954+62208*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨7244,7776⟩ 2 ⟨1811,1944⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (2414+2592*j)) 2 = orbit (X (603+648*j)) 0 := by
    rw [show X (2414+2592*j) = 7244+7776*j by unfold X; omega,
        show X (603+648*j) = 1811+1944*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨16301,17496⟩ 3 ⟨173864,186624⟩ 8 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (603+648*j)) 3 = orbit (X (57954+62208*j)) 8 := by
    rw [show Y (603+648*j) = 16301+17496*j by unfold Y; omega,
        show X (57954+62208*j) = 173864+186624*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨1564778,1679616⟩ 6 ⟨65198,69984⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (57954+62208*j)) 6 = orbit (Y (2414+2592*j)) 3 := by
    rw [show Y (57954+62208*j) = 1564778+1679616*j by unfold Y; omega,
        show Y (2414+2592*j) = 65198+69984*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
end ShadowBase65LowRows1
