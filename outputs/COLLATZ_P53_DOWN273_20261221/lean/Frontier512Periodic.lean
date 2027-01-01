import Frontier512Union
namespace Frontier512Periodic
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet)
open CentralBridge (Below)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def origin6261 (t : Nat) := 334960602705843283+438244169232678912*t
theorem core6261 (t : Nat) (ih : Below (origin6261 t))
    (q0 : Transfer (41306519555190783+54043195528445952*t))
    (q1 : Transfer (2357851103446165+3084883683803136*t))
    (q2 : Transfer (22355921573415495+29249267520503808*t))
    (q3 : Transfer (442097081896155+578415690713088*t))
    (q4 : Transfer (19871930287480435+25999348907114496*t))
    (q5 : Transfer (6623976762493509+8666449635704832*t))
    (q6 : Transfer (5163314944398847+6755399441055744*t)) : Transfer (origin6261 t) := by
  have p0 := q0
  have eqX0 : X (41306519555190783+54043195528445952*t) = 123919558665572351+162129586585337856*t := by unfold X; omega
  have eqY0 : Y (41306519555190783+54043195528445952*t) = 1115276027990151161+1459166279268040704*t := by unfold Y; omega
  change Converges (X (41306519555190783+54043195528445952*t)) → Converges (Y (41306519555190783+54043195528445952*t)) at p0
  rw [eqX0,eqY0] at p0
  have p1 := q1
  have eqX1 : X (2357851103446165+3084883683803136*t) = 7073553310338497+9254651051409408*t := by unfold X; omega
  have eqY1 : Y (2357851103446165+3084883683803136*t) = 63661979793046475+83291859462684672*t := by unfold Y; omega
  change Converges (X (2357851103446165+3084883683803136*t)) → Converges (Y (2357851103446165+3084883683803136*t)) at p1
  rw [eqX1,eqY1] at p1
  have p2 := q2
  have eqX2 : X (22355921573415495+29249267520503808*t) = 67067764720246487+87747802561511424*t := by unfold X; omega
  have eqY2 : Y (22355921573415495+29249267520503808*t) = 603609882482218385+789730223053602816*t := by unfold Y; omega
  change Converges (X (22355921573415495+29249267520503808*t)) → Converges (Y (22355921573415495+29249267520503808*t)) at p2
  rw [eqX2,eqY2] at p2
  have p3 := q3
  have eqX3 : X (442097081896155+578415690713088*t) = 1326291245688467+1735247072139264*t := by unfold X; omega
  have eqY3 : Y (442097081896155+578415690713088*t) = 11936621211196205+15617223649253376*t := by unfold Y; omega
  change Converges (X (442097081896155+578415690713088*t)) → Converges (Y (442097081896155+578415690713088*t)) at p3
  rw [eqX3,eqY3] at p3
  have p4 := q4
  have eqX4 : X (19871930287480435+25999348907114496*t) = 59615790862441307+77998046721343488*t := by unfold X; omega
  have eqY4 : Y (19871930287480435+25999348907114496*t) = 536542117761971765+701982420492091392*t := by unfold Y; omega
  change Converges (X (19871930287480435+25999348907114496*t)) → Converges (Y (19871930287480435+25999348907114496*t)) at p4
  rw [eqX4,eqY4] at p4
  have p5 := q5
  have eqX5 : X (6623976762493509+8666449635704832*t) = 19871930287480529+25999348907114496*t := by unfold X; omega
  have eqY5 : Y (6623976762493509+8666449635704832*t) = 178847372587324763+233994140164030464*t := by unfold Y; omega
  change Converges (X (6623976762493509+8666449635704832*t)) → Converges (Y (6623976762493509+8666449635704832*t)) at p5
  rw [eqX5,eqY5] at p5
  have p6 := q6
  have eqX6 : X (5163314944398847+6755399441055744*t) = 15489944833196543+20266198323167232*t := by unfold X; omega
  have eqY6 : Y (5163314944398847+6755399441055744*t) = 139409503498768889+182395784908505088*t := by unfold Y; omega
  change Converges (X (5163314944398847+6755399441055744*t)) → Converges (Y (5163314944398847+6755399441055744*t)) at p6
  rw [eqX6,eqY6] at p6
  have m0 := shift_meet ⟨1004881808117529851,1314732507698036736⟩ 0 ⟨123919558665572351,162129586585337856⟩ 16 (by decide +kernel) t
  change Converges (1004881808117529851+1314732507698036736*t) → Converges (123919558665572351+162129586585337856*t) at m0
  have m1 := shift_meet ⟨1115276027990151161,1459166279268040704⟩ 41 ⟨47746484844784874,62468894597013504⟩ 0 (by decide +kernel) t
  change Converges (1115276027990151161+1459166279268040704*t) → Converges (47746484844784874+62468894597013504*t) at m1
  have m2 := shift_meet ⟨47746484844784874,62468894597013504⟩ 11 ⟨7073553310338497,9254651051409408⟩ 13 (by decide +kernel) t
  change Converges (47746484844784874+62468894597013504*t) → Converges (7073553310338497+9254651051409408*t) at m2
  have m3 := shift_meet ⟨63661979793046475,83291859462684672⟩ 15 ⟨67067764720246487,87747802561511424⟩ 23 (by decide +kernel) t
  change Converges (63661979793046475+83291859462684672*t) → Converges (67067764720246487+87747802561511424*t) at m3
  have m4 := shift_meet ⟨603609882482218385,789730223053602816⟩ 23 ⟨1326291245688467,1735247072139264⟩ 11 (by decide +kernel) t
  change Converges (603609882482218385+789730223053602816*t) → Converges (1326291245688467+1735247072139264*t) at m4
  have m5 := shift_meet ⟨11936621211196205,15617223649253376⟩ 11 ⟨59615790862441307,77998046721343488⟩ 26 (by decide +kernel) t
  change Converges (11936621211196205+15617223649253376*t) → Converges (59615790862441307+77998046721343488*t) at m5
  have m6 := shift_meet ⟨536542117761971765,701982420492091392⟩ 24 ⟨19871930287480529,25999348907114496⟩ 24 (by decide +kernel) t
  change Converges (536542117761971765+701982420492091392*t) → Converges (19871930287480529+25999348907114496*t) at m6
  have m7 := shift_meet ⟨178847372587324763,233994140164030464⟩ 24 ⟨589462775861543,771220920950784⟩ 11 (by decide +kernel) t
  change Converges (178847372587324763+233994140164030464*t) → Converges (589462775861543+771220920950784*t) at m7
  have m8 := shift_meet ⟨589462775861543,771220920950784⟩ 0 ⟨15489944833196543,20266198323167232⟩ 38 (by decide +kernel) t
  change Converges (589462775861543+771220920950784*t) → Converges (15489944833196543+20266198323167232*t) at m8
  have m9 := shift_meet ⟨139409503498768889,182395784908505088⟩ 37 ⟨8831969016657977,11555266180939776⟩ 14 (by decide +kernel) t
  change Converges (139409503498768889+182395784908505088*t) → Converges (8831969016657977+11555266180939776*t) at m9
  let z := 53240553968+69657034752*t
  have ha : Salida545875.a z = origin6261 t := by unfold Salida545875.a z origin6261; omega
  have hb : Salida545875.b z = 2943989672219325+3851755393646592*t := by unfold Salida545875.b z; omega
  have hh := CentralBridge.below _ ih
  rw [←ha] at hh ⊢
  apply Salida545875.viaExit z hh
  intro hx
  rw [ha] at hx
  have he : X (origin6261 t) = 1004881808117529851+1314732507698036736*t := by unfold origin6261 X; omega
  rw [he] at hx
  rw [hb]
  have hf : X (2943989672219325+3851755393646592*t) = 8831969016657977+11555266180939776*t := by unfold X; omega
  rw [hf]
  have h0 := p0 (m0 hx)
  have h1 := p1 (m2 (m1 h0))
  have h2 := p2 (m3 h1)
  have h3 := p3 (m4 h2)
  have h4 := p4 (m5 h3)
  have h5 := p5 (m6 h4)
  exact m9 (p6 (m8 (m7 h5)))

theorem gate6261 : ∀ r : Fin 27, r.val%9≠6 →
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (41306519555190783+54043195528445952*r.val) (54043195528445952*27)=true ∧
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (2357851103446165+3084883683803136*r.val) (3084883683803136*27)=true ∧
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (22355921573415495+29249267520503808*r.val) (29249267520503808*27)=true ∧
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (442097081896155+578415690713088*r.val) (578415690713088*27)=true ∧
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (19871930287480435+25999348907114496*r.val) (25999348907114496*27)=true ∧
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (6623976762493509+8666449635704832*r.val) (8666449635704832*27)=true ∧
    GapSkewFast103.good (origin6261 r.val) (438244169232678912*27) (5163314944398847+6755399441055744*r.val) (6755399441055744*27)=true := by decide +kernel
theorem pay6261 (t : Nat) (ok : t%9≠6) (ih : Below (origin6261 t)) : Transfer (origin6261 t) := by
  let r := t%27
  let v := t/27
  have e : r+27*v=t := Nat.mod_add_div t 27
  have nz : r%9≠6 := by
    have eq : r%9=t%9 := Nat.mod_mod_of_dvd t (by decide : 9 ∣ 27)
    exact fun hh => ok (eq.symm.trans hh)
  obtain ⟨g0,g1,g2,g3,g4,g5,g6⟩ := gate6261 ⟨r,Nat.mod_lt _ (by decide)⟩ nz
  have h := CentralBridge.below _ ih
  have hA : origin6261 r+(438244169232678912*27)*v=origin6261 t := by unfold origin6261; rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [←hA] at h

  have ph0 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g0
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he0 : (41306519555190783+54043195528445952*r)+(54043195528445952*27)*v=41306519555190783+54043195528445952*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he0] at ph0
  have ph1 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g1
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he1 : (2357851103446165+3084883683803136*r)+(3084883683803136*27)*v=2357851103446165+3084883683803136*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he1] at ph1
  have ph2 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g2
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he2 : (22355921573415495+29249267520503808*r)+(29249267520503808*27)*v=22355921573415495+29249267520503808*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he2] at ph2
  have ph3 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g3
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he3 : (442097081896155+578415690713088*r)+(578415690713088*27)*v=442097081896155+578415690713088*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he3] at ph3
  have ph4 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g4
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he4 : (19871930287480435+25999348907114496*r)+(25999348907114496*27)*v=19871930287480435+25999348907114496*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he4] at ph4
  have ph5 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g5
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he5 : (6623976762493509+8666449635704832*r)+(8666449635704832*27)*v=6623976762493509+8666449635704832*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he5] at ph5
  have ph6 := GapSkewFast103.paid (origin6261 r) _ _ _ v h g6
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he6 : (5163314944398847+6755399441055744*r)+(6755399441055744*27)*v=5163314944398847+6755399441055744*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he6] at ph6
  exact core6261 t ih ph0 ph1 ph2 ph3 ph4 ph5 ph6
#print axioms pay6261

def origin9333 (t : Nat) := 499302166168097875+876488338465357824*t
theorem core9333 (t : Nat) (ih : Below (origin9333 t))
    (q0 : Transfer (61572717878358015+108086391056891904*t))
    (q1 : Transfer (3514682484872341+6169767367606272*t))
    (q2 : Transfer (33324396893604423+58498535041007616*t))
    (q3 : Transfer (370689168326379+650717652052224*t))
    (q4 : Transfer (29621686127648371+51998697814228992*t))
    (q5 : Transfer (9873895375882821+17332899271409664*t))
    (q6 : Transfer (7696589734794751+13510798882111488*t)) : Transfer (origin9333 t) := by
  have p0 := q0
  have eqX0 : X (61572717878358015+108086391056891904*t) = 184718153635074047+324259173170675712*t := by unfold X; omega
  have eqY0 : Y (61572717878358015+108086391056891904*t) = 1662463382715666425+2918332558536081408*t := by unfold Y; omega
  change Converges (X (61572717878358015+108086391056891904*t)) → Converges (Y (61572717878358015+108086391056891904*t)) at p0
  rw [eqX0,eqY0] at p0
  have p1 := q1
  have eqX1 : X (3514682484872341+6169767367606272*t) = 10544047454617025+18509302102818816*t := by unfold X; omega
  have eqY1 : Y (3514682484872341+6169767367606272*t) = 94896427091553227+166583718925369344*t := by unfold Y; omega
  change Converges (X (3514682484872341+6169767367606272*t)) → Converges (Y (3514682484872341+6169767367606272*t)) at p1
  rw [eqX1,eqY1] at p1
  have p2 := q2
  have eqX2 : X (33324396893604423+58498535041007616*t) = 99973190680813271+175495605123022848*t := by unfold X; omega
  have eqY2 : Y (33324396893604423+58498535041007616*t) = 899758716127319441+1579460446107205632*t := by unfold Y; omega
  change Converges (X (33324396893604423+58498535041007616*t)) → Converges (Y (33324396893604423+58498535041007616*t)) at p2
  rw [eqX2,eqY2] at p2
  have p3 := q3
  have eqX3 : X (370689168326379+650717652052224*t) = 1112067504979139+1952152956156672*t := by unfold X; omega
  have eqY3 : Y (370689168326379+650717652052224*t) = 10008607544812253+17569376605410048*t := by unfold Y; omega
  change Converges (X (370689168326379+650717652052224*t)) → Converges (Y (370689168326379+650717652052224*t)) at p3
  rw [eqX3,eqY3] at p3
  have p4 := q4
  have eqX4 : X (29621686127648371+51998697814228992*t) = 88865058382945115+155996093442686976*t := by unfold X; omega
  have eqY4 : Y (29621686127648371+51998697814228992*t) = 799785525446506037+1403964840984182784*t := by unfold Y; omega
  change Converges (X (29621686127648371+51998697814228992*t)) → Converges (Y (29621686127648371+51998697814228992*t)) at p4
  rw [eqX4,eqY4] at p4
  have p5 := q5
  have eqX5 : X (9873895375882821+17332899271409664*t) = 29621686127648465+51998697814228992*t := by unfold X; omega
  have eqY5 : Y (9873895375882821+17332899271409664*t) = 266595175148836187+467988280328060928*t := by unfold Y; omega
  change Converges (X (9873895375882821+17332899271409664*t)) → Converges (Y (9873895375882821+17332899271409664*t)) at p5
  rw [eqX5,eqY5] at p5
  have p6 := q6
  have eqX6 : X (7696589734794751+13510798882111488*t) = 23089769204384255+40532396646334464*t := by unfold X; omega
  have eqY6 : Y (7696589734794751+13510798882111488*t) = 207807922839458297+364791569817010176*t := by unfold Y; omega
  change Converges (X (7696589734794751+13510798882111488*t)) → Converges (Y (7696589734794751+13510798882111488*t)) at p6
  rw [eqX6,eqY6] at p6
  have m0 := shift_meet ⟨1497906498504293627,2629465015396073472⟩ 0 ⟨184718153635074047,324259173170675712⟩ 16 (by decide +kernel) t
  change Converges (1497906498504293627+2629465015396073472*t) → Converges (184718153635074047+324259173170675712*t) at m0
  have m1 := shift_meet ⟨1662463382715666425,2918332558536081408⟩ 41 ⟨71172320318664938,124937789194027008⟩ 0 (by decide +kernel) t
  change Converges (1662463382715666425+2918332558536081408*t) → Converges (71172320318664938+124937789194027008*t) at m1
  have m2 := shift_meet ⟨71172320318664938,124937789194027008⟩ 11 ⟨10544047454617025,18509302102818816⟩ 13 (by decide +kernel) t
  change Converges (71172320318664938+124937789194027008*t) → Converges (10544047454617025+18509302102818816*t) at m2
  have m3 := shift_meet ⟨94896427091553227,166583718925369344⟩ 16 ⟨99973190680813271,175495605123022848⟩ 24 (by decide +kernel) t
  change Converges (94896427091553227+166583718925369344*t) → Converges (99973190680813271+175495605123022848*t) at m3
  have m4 := shift_meet ⟨899758716127319441,1579460446107205632⟩ 24 ⟨1112067504979139,1952152956156672⟩ 8 (by decide +kernel) t
  change Converges (899758716127319441+1579460446107205632*t) → Converges (1112067504979139+1952152956156672*t) at m4
  have m5 := shift_meet ⟨10008607544812253,17569376605410048⟩ 8 ⟨88865058382945115,155996093442686976⟩ 27 (by decide +kernel) t
  change Converges (10008607544812253+17569376605410048*t) → Converges (88865058382945115+155996093442686976*t) at m5
  have m6 := shift_meet ⟨799785525446506037,1403964840984182784⟩ 24 ⟨29621686127648465,51998697814228992⟩ 24 (by decide +kernel) t
  change Converges (799785525446506037+1403964840984182784*t) → Converges (29621686127648465+51998697814228992*t) at m6
  have m7 := shift_meet ⟨266595175148836187,467988280328060928⟩ 24 ⟨878670621218087,1542441841901568⟩ 11 (by decide +kernel) t
  change Converges (266595175148836187+467988280328060928*t) → Converges (878670621218087+1542441841901568*t) at m7
  have m8 := shift_meet ⟨878670621218087,1542441841901568⟩ 0 ⟨23089769204384255,40532396646334464⟩ 38 (by decide +kernel) t
  change Converges (878670621218087+1542441841901568*t) → Converges (23089769204384255+40532396646334464*t) at m8
  have m9 := shift_meet ⟨207807922839458297,364791569817010176⟩ 37 ⟨13165193834510393,23110532361879552⟩ 14 (by decide +kernel) t
  change Converges (207807922839458297+364791569817010176*t) → Converges (13165193834510393+23110532361879552*t) at m9
  let z := 79361942000+139314069504*t
  have ha : Salida545875.a z = origin9333 t := by unfold Salida545875.a z origin9333; omega
  have hb : Salida545875.b z = 4388397944836797+7703510787293184*t := by unfold Salida545875.b z; omega
  have hh := CentralBridge.below _ ih
  rw [←ha] at hh ⊢
  apply Salida545875.viaExit z hh
  intro hx
  rw [ha] at hx
  have he : X (origin9333 t) = 1497906498504293627+2629465015396073472*t := by unfold origin9333 X; omega
  rw [he] at hx
  rw [hb]
  have hf : X (4388397944836797+7703510787293184*t) = 13165193834510393+23110532361879552*t := by unfold X; omega
  rw [hf]
  have h0 := p0 (m0 hx)
  have h1 := p1 (m2 (m1 h0))
  have h2 := p2 (m3 h1)
  have h3 := p3 (m4 h2)
  have h4 := p4 (m5 h3)
  have h5 := p5 (m6 h4)
  exact m9 (p6 (m8 (m7 h5)))

theorem gate9333 : ∀ r : Fin 27, r.val%9≠0 →
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (61572717878358015+108086391056891904*r.val) (108086391056891904*27)=true ∧
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (3514682484872341+6169767367606272*r.val) (6169767367606272*27)=true ∧
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (33324396893604423+58498535041007616*r.val) (58498535041007616*27)=true ∧
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (370689168326379+650717652052224*r.val) (650717652052224*27)=true ∧
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (29621686127648371+51998697814228992*r.val) (51998697814228992*27)=true ∧
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (9873895375882821+17332899271409664*r.val) (17332899271409664*27)=true ∧
    GapSkewFast103.good (origin9333 r.val) (876488338465357824*27) (7696589734794751+13510798882111488*r.val) (13510798882111488*27)=true := by decide +kernel
theorem pay9333 (t : Nat) (ok : t%9≠0) (ih : Below (origin9333 t)) : Transfer (origin9333 t) := by
  let r := t%27
  let v := t/27
  have e : r+27*v=t := Nat.mod_add_div t 27
  have nz : r%9≠0 := by
    have eq : r%9=t%9 := Nat.mod_mod_of_dvd t (by decide : 9 ∣ 27)
    exact fun hh => ok (eq.symm.trans hh)
  obtain ⟨g0,g1,g2,g3,g4,g5,g6⟩ := gate9333 ⟨r,Nat.mod_lt _ (by decide)⟩ nz
  have h := CentralBridge.below _ ih
  have hA : origin9333 r+(876488338465357824*27)*v=origin9333 t := by unfold origin9333; rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [←hA] at h

  have ph0 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g0
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he0 : (61572717878358015+108086391056891904*r)+(108086391056891904*27)*v=61572717878358015+108086391056891904*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he0] at ph0
  have ph1 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g1
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he1 : (3514682484872341+6169767367606272*r)+(6169767367606272*27)*v=3514682484872341+6169767367606272*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he1] at ph1
  have ph2 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g2
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he2 : (33324396893604423+58498535041007616*r)+(58498535041007616*27)*v=33324396893604423+58498535041007616*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he2] at ph2
  have ph3 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g3
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he3 : (370689168326379+650717652052224*r)+(650717652052224*27)*v=370689168326379+650717652052224*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he3] at ph3
  have ph4 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g4
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he4 : (29621686127648371+51998697814228992*r)+(51998697814228992*27)*v=29621686127648371+51998697814228992*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he4] at ph4
  have ph5 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g5
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he5 : (9873895375882821+17332899271409664*r)+(17332899271409664*27)*v=9873895375882821+17332899271409664*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he5] at ph5
  have ph6 := GapSkewFast103.paid (origin9333 r) _ _ _ v h g6
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he6 : (7696589734794751+13510798882111488*r)+(13510798882111488*27)*v=7696589734794751+13510798882111488*t := by rw [←e]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he6] at ph6
  exact core9333 t ih ph0 ph1 ph2 ph3 ph4 ph5 ph6
#print axioms pay9333

end Frontier512Periodic
