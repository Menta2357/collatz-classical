import K2Cone10
namespace K2Admit77
open K2Period CentralBridge
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
def rows : List (Nat × Nat × Nat × Nat) := [(65, 8, 359053136169056536651, 305741123980796996601), (107, 21, 136621231481118368011, 145268507802946735275), (214, 91, 463081261030379535205, 368710875883878132561), (401, 99, 342689725250733238873, 495814250575243119441), (644, 145, 4667304928160830465, 69015458781383008021), (816, 178, 446315050716171565725, 31381863806745127057), (821, 195, 357210613407224284837, 226522980724071201747)]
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

theorem nd195 (j : Nat) (hj : j%65536=64467) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply K2Cone108.bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
def ok (x : Nat) : Bool :=
  K2Cone108.liveCheck (x%2048) && decide (x%3≠2 ∧ x%54≠9) &&
    K2Fine.test x && (avoid (x%65536) || decide (x%65536=64467))
def both (p : Nat × Nat × Nat × Nat) : Bool := ok p.2.2.1 && ok p.2.2.2
theorem count : rows.length=7 ∧ (rows.map Prod.fst).Nodup ∧
    (rows.map (fun p => p.2.1)).Nodup := by decide +kernel
theorem remaining : (rows.map Prod.fst) ++ [824] = [65, 107, 214, 401, 644, 816, 821, 824] := by decide +kernel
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
    exact no.elim (nd j) (nd195 j)
  · unfold K2Fine.Fine
    rw [e]
    exact fine
theorem admitRows (n id x y : Nat) (mem : (n,id,x,y) ∈ rows) (j k : Nat) (e : j%Q=x) (f : k%Q=y) :
    (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k) := by
  have h := List.all_eq_true.mp book (n,id,x,y) mem
  simp only [both,Bool.and_eq_true] at h
  exact ⟨component x h.1 j e,component y h.2 k f⟩
end K2Admit77
