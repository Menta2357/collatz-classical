import K2Cone10
namespace K2Admit70
open K2Period CentralBridge
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
def rows : List (Nat × Nat × Nat) := [(16, 0, 166083962585820174169), (47, 3, 71060240405068975345), (70, 6, 72495729325380907467), (121, 9, 131826238145137392241), (122, 10, 161571484317450165297), (129, 11, 447569598918461944305), (131, 13, 233072132096388888177), (141, 15, 273340604709424865521), (151, 20, 288664516382272793073), (158, 24, 18664753116546012529), (172, 28, 310642429209278600433), (174, 30, 162931228611904953019), (193, 34, 384640963144253118945), (200, 35, 86826810570783323377), (221, 39, 394731904546419876849), (223, 43, 415325022644361452673), (235, 47, 409459875923100697329), (291, 48, 451528775605785599473), (316, 53, 232865992548437590513), (330, 59, 248142248725612976971), (382, 65, 358634002414238213415), (417, 68, 68248985279634126561), (419, 70, 359081300869279065777), (423, 74, 118910970682617335433), (426, 76, 288881631304111146277), (444, 77, 240593854314916848369), (446, 79, 12825866959941099201), (465, 81, 79126141714604327283), (470, 84, 234830487248292871921), (487, 86, 72799082461299345169), (524, 88, 177799695595991793393), (529, 94, 177818439982217568241), (552, 96, 190174352224389476721), (554, 97, 186790625463779118357), (558, 98, 60879615622951000965), (559, 100, 442838732819103334633), (579, 102, 256263223244148516753), (580, 108, 400157515057318838761), (582, 111, 306365885719836885393), (587, 121, 395247386079515074161), (604, 124, 315820860015570110065), (620, 127, 437711451565301278833), (625, 128, 201250197994541465073), (654, 131, 312421949335971556977), (658, 134, 9434894071370342949), (673, 137, 154638263832378019737), (683, 139, 87245440343803877193), (694, 144, 451506579739248039537), (704, 145, 370269975476909346529), (735, 148, 13236628791225622257), (743, 149, 15804565179939295825), (758, 156, 56171269511516380657), (766, 163, 285967260973879434145), (775, 167, 304308414338215121265), (780, 169, 256034961221292717841), (781, 171, 93305532041575049841), (785, 175, 110124177121406240653), (786, 178, 400592559750798761449), (800, 183, 149064385478646992283), (807, 186, 117131022443031956923), (813, 188, 336140669787596273905), (818, 189, 59439508681952999665)]
def prefixes : List (Nat × Nat) := [(19, 32), (20, 32), (35, 128), (64, 128), (103, 128), (159, 256), (251, 256), (16, 512), (87, 512), (93, 512), (167, 512), (205, 512), (256, 512), (332, 512), (483, 512), (31, 1024), (61, 1024), (96, 1024), (259, 1024), (260, 1024), (290, 1024), (488, 1024), (503, 1024), (731, 1024), (752, 1024), (891, 1024), (967, 1024)]
def avoid (x : Nat) := prefixes.all (fun p => decide (x%p.2≠p.1))
theorem ndAvoid (j : Nat) (ok : avoid j=true) : ¬ Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,_,_,_⟩
  have off : ∀ a b : Nat, (a,b) ∈ prefixes → j%b≠a := by
    intro a b mem
    exact of_decide_eq_true (List.all_eq_true.mp ok (a,b) mem)
  clear ok
  cases pre
  · exact off 19 32 (by decide +kernel) (by omega)
  · exact off 20 32 (by decide +kernel) (by omega)
  · exact off 35 128 (by decide +kernel) (by omega)
  · exact off 64 128 (by decide +kernel) (by omega)
  · exact off 103 128 (by decide +kernel) (by omega)
  · exact off 159 256 (by decide +kernel) (by omega)
  · exact off 251 256 (by decide +kernel) (by omega)
  · exact off 16 512 (by decide +kernel) (by omega)
  · exact off 87 512 (by decide +kernel) (by omega)
  · exact off 93 512 (by decide +kernel) (by omega)
  · exact off 167 512 (by decide +kernel) (by omega)
  · exact off 205 512 (by decide +kernel) (by omega)
  · exact off 256 512 (by decide +kernel) (by omega)
  · exact off 332 512 (by decide +kernel) (by omega)
  · exact off 483 512 (by decide +kernel) (by omega)
  · exact off 31 1024 (by decide +kernel) (by omega)
  · exact off 61 1024 (by decide +kernel) (by omega)
  · exact off 96 1024 (by decide +kernel) (by omega)
  · exact off 259 1024 (by decide +kernel) (by omega)
  · exact off 260 1024 (by decide +kernel) (by omega)
  · exact off 290 1024 (by decide +kernel) (by omega)
  · exact off 488 1024 (by decide +kernel) (by omega)
  · exact off 503 1024 (by decide +kernel) (by omega)
  · exact off 731 1024 (by decide +kernel) (by omega)
  · exact off 752 1024 (by decide +kernel) (by omega)
  · exact off 891 1024 (by decide +kernel) (by omega)
  · exact off 967 1024 (by decide +kernel) (by omega)

theorem nd81 (j : Nat) (hj : j%65536=33139) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply K2Cone108.bad h c (s+1) entry odd' ph
  clear entry odd' ph
  right; left
  cases pre <;> omega
def ok (p : Nat × Nat × Nat) : Bool :=
  let x := p.2.2
  K2Cone108.liveCheck (x%2048) && decide (x%3≠2 ∧ x%54≠9) &&
    K2Fine.test x && (avoid (x%65536) || decide (x%65536=33139))
theorem count : rows.length=62 ∧ (rows.map Prod.fst).Nodup ∧
    (rows.map (fun p => p.2.1)).Nodup := by decide +kernel
theorem book : rows.all ok=true := by decide +kernel
theorem nd (j : Nat) (h : avoid (j%65536)=true) : ¬Base0Direct27.Direct j := by
  apply ndAvoid
  unfold avoid at *
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ mem
  have dd : prefixes.all (fun p => decide (p.2 ∣ 65536))=true := by decide +kernel
  have div : b ∣ 65536 := of_decide_eq_true (List.all_eq_true.mp dd (a,b) mem)
  have no : (j%65536)%b≠a := of_decide_eq_true (List.all_eq_true.mp h (a,b) mem)
  rw [Nat.mod_mod_of_dvd j div] at no
  exact decide_eq_true no
theorem admitRows (n id x : Nat) (mem : (n,id,x) ∈ rows) (j : Nat) (e : j%Q=x) :
    LiveNow j ∧ ¬K17FirstTwo.Candidate j := by
  have h := List.all_eq_true.mp book (n,id,x) mem
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨live,tri⟩,fine⟩,no⟩ := h
  refine ⟨K2Cone108.admission e live tri ?_,K2Fine.fresh _ ?_⟩
  · have eq : j%65536=x%65536 := by rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
    rw [←eq] at no
    exact no.elim (nd j) (nd81 j)
  · unfold K2Fine.Fine
    rw [e]
    exact fine
end K2Admit70
