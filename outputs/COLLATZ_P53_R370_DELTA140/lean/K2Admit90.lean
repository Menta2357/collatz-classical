import K2Cone10
namespace K2Admit90
open K2Period CentralBridge
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
def rows : List (Nat × Nat × Nat × Nat) := [(2, 0, 683212743470724133, 498062089990157893627), (5, 0, 405145156878139411417, 498062089990157893627), (8, 0, 165337483919915240409, 498062089990157893627), (9, 0, 62172359655835896177, 498062089990157893611), (11, 0, 222044141627985343525, 498062089990157893627), (14, 0, 183784227993624792025, 498062089990157893627), (17, 0, 101798698777137895953, 498062089990157893611), (20, 0, 443405070512499962917, 498062089990157893627), (23, 0, 460485389099268066265, 498062089990157893627), (26, 0, 220677716141043895257, 498062089990157893627), (29, 0, 166703909406856688677, 498062089990157893627), (32, 0, 239124460214753446873, 498062089990157893627), (35, 0, 497378877246687169497, 498062089990157893627), (36, 0, 228193056319221860721, 498062089990157893611), (38, 0, 388064838291371308069, 498062089990157893627), (41, 0, 17763531330238827481, 498062089990157893627), (44, 0, 276017948362172550105, 498062089990157893627), (47, 0, 111363677185728033829, 498062089990157893627), (50, 0, 294464692435882101721, 498062089990157893627), (53, 0, 54657019477657930713, 498062089990157893627), (56, 0, 332724606070242653221, 498062089990157893627), (59, 0, 73103763551367482329, 498062089990157893627), (62, 0, 331358180583301204953, 498062089990157893627), (63, 0, 394213752982607825265, 498062089990157893611), (65, 0, 56023444964599378981, 498062089990157893627), (68, 0, 349804924657010756569, 498062089990157893627), (71, 0, 109997251698786585561, 498062089990157893627), (74, 0, 277384373849113998373, 498062089990157893627), (77, 0, 128443995772496137177, 498062089990157893627), (80, 0, 386698412804429859801, 498062089990157893627)]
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

theorem nd251 (j : Nat) (hj : j%65536=65531) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply K2Cone108.bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
def ok (x : Nat) : Bool :=
  K2Cone108.liveCheck (x%2048) && decide (x%3≠2 ∧ x%54≠9) &&
    K2Fine.test x && (avoid (x%65536) || decide (x%65536=65531))
def both (p : Nat × Nat × Nat × Nat) : Bool := ok p.2.2.1 && ok p.2.2.2
theorem count : rows.length=30 ∧ (rows.map Prod.fst).Nodup ∧
    rows.all (fun p => decide (p.2.1=0))=true := by decide +kernel
theorem book : rows.all both=true := by decide +kernel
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
theorem component (x : Nat) (h : ok x=true) (j : Nat) (e : j%Q=x) :
    LiveNow j ∧ ¬K17FirstTwo.Candidate j := by
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨live,tri⟩,fine⟩,no⟩ := h
  refine ⟨K2Cone108.admission e live tri ?_,K2Fine.fresh _ ?_⟩
  · have eq : j%65536=x%65536 := by rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
    rw [←eq] at no
    exact no.elim (nd j) (nd251 j)
  · unfold K2Fine.Fine
    rw [e]
    exact fine
theorem admitRows (n id x y : Nat) (mem : (n,id,x,y) ∈ rows) (j k : Nat) (e : j%Q=x) (f : k%Q=y) :
    (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k) := by
  have h := List.all_eq_true.mp book (n,id,x,y) mem
  simp only [both,Bool.and_eq_true] at h
  exact ⟨component x h.1 j e,component y h.2 k f⟩
end K2Admit90
