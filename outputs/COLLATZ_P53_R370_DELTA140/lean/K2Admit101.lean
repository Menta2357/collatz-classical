import K2Admit96
namespace K2Admit101
open K2Period CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted VecinosResiduals
set_option maxHeartbeats 96000000
set_option maxRecDepth 65536

def Q16 : Nat := 27*2^16
def project (p : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (p.1,0,p.2.2.1%Q16,p.2.2.2%Q16)
def rows : List (Nat × Nat × Nat × Nat) := K2Admit96.rows.map project
theorem count : rows.length=144 ∧ rows.Nodup ∧
    rows.all (fun p => decide (p.2.1=0))=true := by decide +kernel

def skips (x : Nat) (p : Nat × Nat) :=
  decide (x%Nat.gcd Q16 p.2 ≠ p.1%Nat.gcd Q16 p.2)
def test (x : Nat) := (PortNightSeparation.oldRows.all (skips x) && K2Fine.extraRows.all (skips x)) &&
    K2Fine.excluded.all (fun a => decide (x%2048≠a))

theorem liftSkips (x y : Nat) (e : y%Q16=x) (p : Nat × Nat)
    (h : skips x p=true) : K2Fine.skips y p=true := by
  have div : Nat.gcd Q16 p.2 ∣ Nat.gcd Q p.2 :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (by decide : Q16 ∣ Q))
      (Nat.gcd_dvd_right _ _)
  unfold K2Fine.skips
  apply decide_eq_true
  intro eq
  have E := congrArg (fun t : Nat => t%Nat.gcd Q16 p.2) eq
  change y % Nat.gcd Q p.2 % Nat.gcd Q16 p.2 = p.1 % Nat.gcd Q p.2 % Nat.gcd Q16 p.2 at E
  rw [Nat.mod_mod_of_dvd _ div, Nat.mod_mod_of_dvd _ div] at E
  unfold skips at h
  apply of_decide_eq_true h
  rw [←e,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left Q16 p.2)]
  exact E

theorem liftFine (x y : Nat) (e : y%Q16=x) (h : test x=true) : K2Fine.test y=true := by
  unfold test at h
  unfold K2Fine.test
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩
  · intro p mem
    exact liftSkips x y e p (List.all_eq_true.mp h.1.1 p mem)
  · intro p mem
    exact liftSkips x y e p (List.all_eq_true.mp h.1.2 p mem)
  · intro a mem
    have eq : y%2048=x%2048 := by rw [←e,Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ Q16)]
    rw [eq]
    exact List.all_eq_true.mp h.2 a mem

def ok (x : Nat) : Bool :=
  K2Cone108.liveCheck (x%2048) && decide (x%3≠2 ∧ x%54≠9) &&
    test x && (K2Admit90.avoid (x%65536) || decide (x%65536=65531 ∨ x%65536=43687))
def both (p : Nat × Nat × Nat × Nat) : Bool := ok p.2.2.1 && ok p.2.2.2
theorem book : rows.all both=true := by decide +kernel

theorem liftOk (x y : Nat) (e : y%Q16=x) (h : ok x=true) : K2Admit96.ok y=true := by
  have lift : ∀ b : Nat, b ∣ Q16 → y%b=x%b := by
    intro b hb
    rw [←e,Nat.mod_mod_of_dvd _ hb]
  unfold ok at h
  unfold K2Admit96.ok
  simp only [Bool.and_eq_true] at h ⊢
  rw [lift 2048 (by decide),lift 3 (by decide),lift 54 (by decide),lift 65536 (by decide)]
  exact ⟨⟨h.1.1,liftFine x y e h.1.2⟩,h.2⟩

theorem component (x : Nat) (h : ok x=true) (j : Nat) (e : j%Q16=x) :
    LiveNow j ∧ ¬K17FirstTwo.Candidate j := by
  have red : j%Q%Q16=x := by rw [Nat.mod_mod_of_dvd _ (by decide : Q16 ∣ Q),e]
  exact K2Admit96.component _ (liftOk x (j%Q) red h) j rfl
theorem admitRows (n id x y : Nat) (mem : (n,id,x,y) ∈ rows) (j k : Nat) (e : j%Q16=x) (f : k%Q16=y) :
    (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k) := by
  have h := List.all_eq_true.mp book (n,id,x,y) mem
  simp only [both,Bool.and_eq_true] at h
  exact ⟨component x h.1 j e,component y h.2 k f⟩
end K2Admit101
