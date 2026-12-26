import ShadowBase65LowRows1
namespace ShadowBase65LowRows2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem row18 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(470+5184*j)+1) → Transfer i) : Transfer (470+5184*j) := by
  have p0 : Transfer (156+1728*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (11298+124416*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨1412,15552⟩ 2 ⟨470,5184⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (470+5184*j)) 2 = orbit (X (156+1728*j)) 2 := by
    rw [show X (470+5184*j) = 1412+15552*j by unfold X; omega,
        show X (156+1728*j) = 470+5184*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨4232,46656⟩ 6 ⟨33896,373248⟩ 9 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (156+1728*j)) 6 = orbit (X (11298+124416*j)) 9 := by
    rw [show Y (156+1728*j) = 4232+46656*j by unfold Y; omega,
        show X (11298+124416*j) = 33896+373248*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨305066,3359232⟩ 6 ⟨12710,139968⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (11298+124416*j)) 6 = orbit (Y (470+5184*j)) 3 := by
    rw [show Y (11298+124416*j) = 305066+3359232*j by unfold Y; omega,
        show Y (470+5184*j) = 12710+139968*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row19 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(1118+2592*j)+1) → Transfer i) : Transfer (1118+2592*j) := by
  have p0 : Transfer (372+864*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (26850+62208*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨3356,7776⟩ 2 ⟨1118,2592⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (1118+2592*j)) 2 = orbit (X (372+864*j)) 2 := by
    rw [show X (1118+2592*j) = 3356+7776*j by unfold X; omega,
        show X (372+864*j) = 1118+2592*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨10064,23328⟩ 5 ⟨80552,186624⟩ 8 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (372+864*j)) 5 = orbit (X (26850+62208*j)) 8 := by
    rw [show Y (372+864*j) = 10064+23328*j by unfold Y; omega,
        show X (26850+62208*j) = 80552+186624*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨724970,1679616⟩ 6 ⟨30206,69984⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (26850+62208*j)) 6 = orbit (Y (1118+2592*j)) 3 := by
    rw [show Y (26850+62208*j) = 724970+1679616*j by unfold Y; omega,
        show Y (1118+2592*j) = 30206+69984*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row21 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(8246+10368*j)+1) → Transfer i) : Transfer (8246+10368*j) := by
  have p0 : Transfer (49482+62208*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (197922+248832*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨24740,31104⟩ 3 ⟨148448,186624⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (8246+10368*j)) 3 = orbit (X (49482+62208*j)) 4 := by
    rw [show X (8246+10368*j) = 24740+31104*j by unfold X; omega,
        show X (49482+62208*j) = 148448+186624*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨1336034,1679616⟩ 8 ⟨593768,746496⟩ 10 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (49482+62208*j)) 8 = orbit (X (197922+248832*j)) 10 := by
    rw [show Y (49482+62208*j) = 1336034+1679616*j by unfold Y; omega,
        show X (197922+248832*j) = 593768+746496*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨5343914,6718464⟩ 6 ⟨222662,279936⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (197922+248832*j)) 6 = orbit (Y (8246+10368*j)) 3 := by
    rw [show Y (197922+248832*j) = 5343914+6718464*j by unfold Y; omega,
        show Y (8246+10368*j) = 222662+279936*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row23 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(3062+10368*j)+1) → Transfer i) : Transfer (3062+10368*j) := by
  have p0 : Transfer (765+2592*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (24502+82944*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨9188,31104⟩ 2 ⟨2297,7776⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (3062+10368*j)) 2 = orbit (X (765+2592*j)) 0 := by
    rw [show X (3062+10368*j) = 9188+31104*j by unfold X; omega,
        show X (765+2592*j) = 2297+7776*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨20675,69984⟩ 0 ⟨73508,248832⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (765+2592*j)) 0 = orbit (X (24502+82944*j)) 5 := by
    rw [show Y (765+2592*j) = 20675+69984*j by unfold Y; omega,
        show X (24502+82944*j) = 73508+248832*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨661574,2239488⟩ 10 ⟨82694,279936⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (24502+82944*j)) 10 = orbit (Y (3062+10368*j)) 7 := by
    rw [show Y (24502+82944*j) = 661574+2239488*j by unfold Y; omega,
        show Y (3062+10368*j) = 82694+279936*j by unfold Y; omega]
    exact T2
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  exact transport H2 h1
theorem row38 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(794+1296*j)+1) → Transfer i) : Transfer (794+1296*j) := by
  have p0 : Transfer (198+324*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (1059+1728*j) := pay _ (by omega) (by omega)
  have p2 : Transfer (4768+7776*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨2384,3888⟩ 2 ⟨596,972⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (794+1296*j)) 2 = orbit (X (198+324*j)) 0 := by
    rw [show X (794+1296*j) = 2384+3888*j by unfold X; omega,
        show X (198+324*j) = 596+972*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨5366,8748⟩ 0 ⟨3179,5184⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (198+324*j)) 0 = orbit (X (1059+1728*j)) 4 := by
    rw [show Y (198+324*j) = 5366+8748*j by unfold Y; omega,
        show X (1059+1728*j) = 3179+5184*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨28613,46656⟩ 3 ⟨14306,23328⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (1059+1728*j)) 3 = orbit (X (4768+7776*j)) 2 := by
    rw [show Y (1059+1728*j) = 28613+46656*j by unfold Y; omega,
        show X (4768+7776*j) = 14306+23328*j by unfold X; omega]
    exact T2
  have T3 := meet_sound ⟨128756,209952⟩ 5 ⟨21458,34992⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T3
  have H3 : orbit (Y (4768+7776*j)) 5 = orbit (Y (794+1296*j)) 4 := by
    rw [show Y (4768+7776*j) = 128756+209952*j by unfold Y; omega,
        show Y (794+1296*j) = 21458+34992*j by unfold Y; omega]
    exact T3
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  have h2 := p2 (transport H2 h1)
  exact transport H3 h2
theorem row39 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(146+2592*j)+1) → Transfer i) : Transfer (146+2592*j) := by
  have p0 : Transfer (36+648*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (195+3456*j) := pay _ (by omega) (by omega)
  have p2 : Transfer (660+11664*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨440,7776⟩ 2 ⟨110,1944⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (146+2592*j)) 2 = orbit (X (36+648*j)) 0 := by
    rw [show X (146+2592*j) = 440+7776*j by unfold X; omega,
        show X (36+648*j) = 110+1944*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨992,17496⟩ 0 ⟨587,10368⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (36+648*j)) 0 = orbit (X (195+3456*j)) 4 := by
    rw [show Y (36+648*j) = 992+17496*j by unfold Y; omega,
        show X (195+3456*j) = 587+10368*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨5285,93312⟩ 3 ⟨1982,34992⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (195+3456*j)) 3 = orbit (X (660+11664*j)) 0 := by
    rw [show Y (195+3456*j) = 5285+93312*j by unfold Y; omega,
        show X (660+11664*j) = 1982+34992*j by unfold X; omega]
    exact T2
  have T3 := meet_sound ⟨17840,314928⟩ 4 ⟨3962,69984⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at T3
  have H3 : orbit (Y (660+11664*j)) 4 = orbit (Y (146+2592*j)) 5 := by
    rw [show Y (660+11664*j) = 17840+314928*j by unfold Y; omega,
        show Y (146+2592*j) = 3962+69984*j by unfold Y; omega]
    exact T3
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  have h2 := p2 (transport H2 h1)
  exact transport H3 h2
theorem row40 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(875+1296*j)+1) → Transfer i) : Transfer (875+1296*j) := by
  have p0 : Transfer (168162+248832*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (336322+497664*j) := pay _ (by omega) (by omega)
  have p2 : Transfer (37366+55296*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨2627,3888⟩ 2 ⟨504488,746496⟩ 8 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (875+1296*j)) 2 = orbit (X (168162+248832*j)) 8 := by
    rw [show X (875+1296*j) = 2627+3888*j by unfold X; omega,
        show X (168162+248832*j) = 504488+746496*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨4540394,6718464⟩ 6 ⟨1008968,1492992⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (168162+248832*j)) 6 = orbit (X (336322+497664*j)) 7 := by
    rw [show Y (168162+248832*j) = 4540394+6718464*j by unfold Y; omega,
        show X (336322+497664*j) = 1008968+1492992*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨9080714,13436928⟩ 10 ⟨112100,165888⟩ 10 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (336322+497664*j)) 10 = orbit (X (37366+55296*j)) 10 := by
    rw [show Y (336322+497664*j) = 9080714+13436928*j by unfold Y; omega,
        show X (37366+55296*j) = 112100+165888*j by unfold X; omega]
    exact T2
  have T3 := meet_sound ⟨1008902,1492992⟩ 11 ⟨23645,34992⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T3
  have H3 : orbit (Y (37366+55296*j)) 11 = orbit (Y (875+1296*j)) 4 := by
    rw [show Y (37366+55296*j) = 1008902+1492992*j by unfold Y; omega,
        show Y (875+1296*j) = 23645+34992*j by unfold Y; omega]
    exact T3
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  have h2 := p2 (transport H2 h1)
  exact transport H3 h2
theorem row41 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(227+1296*j)+1) → Transfer i) : Transfer (227+1296*j) := by
  have p0 : Transfer (4858+27648*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (77739+442368*j) := pay _ (by omega) (by omega)
  have p2 : Transfer (349828+1990656*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨683,3888⟩ 4 ⟨14576,82944⟩ 10 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (227+1296*j)) 4 = orbit (X (4858+27648*j)) 10 := by
    rw [show X (227+1296*j) = 683+3888*j by unfold X; omega,
        show X (4858+27648*j) = 14576+82944*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨131186,746496⟩ 0 ⟨233219,1327104⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (4858+27648*j)) 0 = orbit (X (77739+442368*j)) 4 := by
    rw [show Y (4858+27648*j) = 131186+746496*j by unfold Y; omega,
        show X (77739+442368*j) = 233219+1327104*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨2098973,11943936⟩ 3 ⟨1049486,5971968⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (77739+442368*j)) 3 = orbit (X (349828+1990656*j)) 2 := by
    rw [show Y (77739+442368*j) = 2098973+11943936*j by unfold Y; omega,
        show X (349828+1990656*j) = 1049486+5971968*j by unfold X; omega]
    exact T2
  have T3 := meet_sound ⟨9445376,53747712⟩ 10 ⟨6149,34992⟩ 1 (by decide +kernel) j
  dsimp only [Prog.at] at T3
  have H3 : orbit (Y (349828+1990656*j)) 10 = orbit (Y (227+1296*j)) 1 := by
    rw [show Y (349828+1990656*j) = 9445376+53747712*j by unfold Y; omega,
        show Y (227+1296*j) = 6149+34992*j by unfold Y; omega]
    exact T3
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  have h2 := p2 (transport H2 h1)
  exact transport H3 h2
theorem row42 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2048*(2*(1766+2592*j)+1) → Transfer i) : Transfer (1766+2592*j) := by
  have p0 : Transfer (441+648*j) := pay _ (by omega) (by omega)
  have p1 : Transfer (2355+3456*j) := pay _ (by omega) (by omega)
  have p2 : Transfer (10600+15552*j) := pay _ (by omega) (by omega)
  have T0 := meet_sound ⟨5300,7776⟩ 2 ⟨1325,1944⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at T0
  have H0 : orbit (X (1766+2592*j)) 2 = orbit (X (441+648*j)) 0 := by
    rw [show X (1766+2592*j) = 5300+7776*j by unfold X; omega,
        show X (441+648*j) = 1325+1944*j by unfold X; omega]
    exact T0
  have T1 := meet_sound ⟨11927,17496⟩ 0 ⟨7067,10368⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at T1
  have H1 : orbit (Y (441+648*j)) 0 = orbit (X (2355+3456*j)) 4 := by
    rw [show Y (441+648*j) = 11927+17496*j by unfold Y; omega,
        show X (2355+3456*j) = 7067+10368*j by unfold X; omega]
    exact T1
  have T2 := meet_sound ⟨63605,93312⟩ 3 ⟨31802,46656⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at T2
  have H2 : orbit (Y (2355+3456*j)) 3 = orbit (X (10600+15552*j)) 2 := by
    rw [show Y (2355+3456*j) = 63605+93312*j by unfold Y; omega,
        show X (10600+15552*j) = 31802+46656*j by unfold X; omega]
    exact T2
  have T3 := meet_sound ⟨286220,419904⟩ 6 ⟨47702,69984⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at T3
  have H3 : orbit (Y (10600+15552*j)) 6 = orbit (Y (1766+2592*j)) 5 := by
    rw [show Y (10600+15552*j) = 286220+419904*j by unfold Y; omega,
        show Y (1766+2592*j) = 47702+69984*j by unfold Y; omega]
    exact T3
  intro hx
  have h0 := p0 (transport H0 hx)
  have h1 := p1 (transport H1 h0)
  have h2 := p2 (transport H2 h1)
  exact transport H3 h2
end ShadowBase65LowRows2
