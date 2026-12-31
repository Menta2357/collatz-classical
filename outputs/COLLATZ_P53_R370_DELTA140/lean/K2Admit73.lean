import K2Cone10
namespace K2Admit73
open K2Period CentralBridge
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
def rows : List (Nat × Nat × Nat) := [(88, 0, 54064896338337517377), (115, 2, 342242684665707093783), (206, 7, 208476486871755799825), (213, 9, 234876427418452777569), (333, 10, 457848640502563593597), (535, 16, 88710596232272422411), (675, 21, 497465859300056369473), (712, 23, 200953145737269920517), (718, 26, 164967442875951332629), (782, 34, 364075339805665887751), (804, 36, 149073596854510710745), (805, 37, 305138665633933862259), (806, 38, 299240643407226215701), (812, 51, 315340637375265339153)]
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

theorem nd37 (j : Nat) (hj : j%65536=42355) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply K2Cone108.bad h c (s+1) entry odd' ph
  clear entry odd' ph
  right; left
  cases pre <;> omega
def ok (p : Nat × Nat × Nat) : Bool :=
  let x := p.2.2
  K2Cone108.liveCheck (x%2048) && decide (x%3≠2 ∧ x%54≠9) &&
    K2Fine.test x && (avoid (x%65536) || decide (x%65536=42355))
theorem count : rows.length=14 ∧ (rows.map Prod.fst).Nodup ∧
    (rows.map (fun p => p.2.1)).Nodup := by decide +kernel
theorem separate : ((rows.map Prod.fst) ++ ([16, 47, 70, 121, 122, 129, 131, 141, 151, 158, 172, 174, 193, 200, 221, 223, 235, 291, 316, 330, 382, 417, 419, 423, 426, 444, 446, 465, 470, 487, 524, 529, 552, 554, 558, 559, 579, 580, 582, 587, 604, 620, 625, 654, 658, 673, 683, 694, 704, 735, 743, 758, 766, 775, 780, 781, 785, 786, 800, 807, 813, 818] : List Nat)).Nodup := by decide +kernel
theorem stop821 : ([1365, 3, 3, 3, 3] : List Nat).all (fun b => !K2Cone108.liveCheck b)=true := by decide +kernel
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
    exact no.elim (nd j) (nd37 j)
  · unfold K2Fine.Fine
    rw [e]
    exact fine
end K2Admit73
