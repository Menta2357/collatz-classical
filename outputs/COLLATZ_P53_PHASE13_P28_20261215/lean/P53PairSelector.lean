import P53PairRoutes
namespace P53Pair
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem cover1075 (q : Nat) :
    q%3=1 ∨
    q%9=0 ∨
    q%9=3 ∨
    q%27=6 ∨
    q%27=15 ∨
    q%27=24 ∨
    q%9=2 ∨
    q%9=8 ∨
    q%27=14 ∨
    q%27=23 ∨
    q%81=5 ∨
    q%81=32 ∨
    q%81=59 := by
  have residues : ∀ x : Fin 81,
    x.val%3=1 ∨
    x.val%9=0 ∨
    x.val%9=3 ∨
    x.val%27=6 ∨
    x.val%27=15 ∨
    x.val%27=24 ∨
    x.val%9=2 ∨
    x.val%9=8 ∨
    x.val%27=14 ∨
    x.val%27=23 ∨
    x.val%81=5 ∨
    x.val%81=32 ∨
    x.val%81=59 := by
    decide +kernel
  have h := residues ⟨q%81, Nat.mod_lt _ (by decide)⟩
  change (q%81)%3=1 ∨
    (q%81)%9=0 ∨
    (q%81)%9=3 ∨
    (q%81)%27=6 ∨
    (q%81)%27=15 ∨
    (q%81)%27=24 ∨
    (q%81)%9=2 ∨
    (q%81)%9=8 ∨
    (q%81)%27=14 ∨
    (q%81)%27=23 ∨
    (q%81)%81=5 ∨
    (q%81)%81=32 ∨
    (q%81)%81=59 at h
  rw [Nat.mod_mod_of_dvd q (show 3 ∣ 81 by decide),
      Nat.mod_mod_of_dvd q (show 9 ∣ 81 by decide),
      Nat.mod_mod_of_dvd q (show 27 ∣ 81 by decide),
      Nat.mod_mod_of_dvd q (show 81 ∣ 81 by decide)] at h
  exact h

theorem all1075 (q : Nat) (ih : Local (1075+2048*q)) :
    Transfer (1075+2048*q) := by
  rcases cover1075 q with h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 1075+2048*q=3123+6144*(q/3) := by omega
    rw [eq] at ih ⊢
    exact row1mod3 (q/3) ih
  · have eq : 1075+2048*q=1075+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row0mod9 (q/9) ih
  · have eq : 1075+2048*q=7219+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row3mod9 (q/9) ih
  · have eq : 1075+2048*q=13363+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row6mod27 (q/27) ih
  · have eq : 1075+2048*q=31795+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row15mod27 (q/27) ih
  · have eq : 1075+2048*q=50227+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row24mod27 (q/27) ih
  · have eq : 1075+2048*q=5171+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row2mod9 (q/9) ih
  · have eq : 1075+2048*q=17459+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row8mod9 (q/9) ih
  · have eq : 1075+2048*q=29747+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row14mod27 (q/27) ih
  · have eq : 1075+2048*q=48179+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row23mod27 (q/27) ih
  · have eq : 1075+2048*q=11315+165888*(q/81) := by omega
    rw [eq] at ih ⊢
    exact row5mod81 (q/81) ih
  · have eq : 1075+2048*q=66611+165888*(q/81) := by omega
    rw [eq] at ih ⊢
    exact row32mod81 (q/81) ih
  · have eq : 1075+2048*q=121907+165888*(q/81) := by omega
    rw [eq] at ih ⊢
    exact row59mod81 (q/81) ih

theorem transfer1075 (i : Nat) (phase : i%2048=1075) (ih : Local i) :
    Transfer i := by
  have eq : i = 1075+2048*(i/2048) := by omega
  rw [eq] at ih ⊢
  exact all1075 (i/2048) ih

theorem cover341 (q : Nat) :
    q%6=0 ∨
    q%6=2 ∨
    q%4=3 ∨
    q%8=5 ∨
    q%16=1 ∨
    q%96=9 ∨
    q%96=41 ∨
    q%96=73 ∨
    q%96=25 ∨
    q%96=57 ∨
    q%288=89 ∨
    q%288=185 ∨
    q%288=281 ∨
    q%12=4 ∨
    q%12=10 := by
  have residues : ∀ x : Fin 288,
    x.val%6=0 ∨
    x.val%6=2 ∨
    x.val%4=3 ∨
    x.val%8=5 ∨
    x.val%16=1 ∨
    x.val%96=9 ∨
    x.val%96=41 ∨
    x.val%96=73 ∨
    x.val%96=25 ∨
    x.val%96=57 ∨
    x.val%288=89 ∨
    x.val%288=185 ∨
    x.val%288=281 ∨
    x.val%12=4 ∨
    x.val%12=10 := by
    decide +kernel
  have h := residues ⟨q%288, Nat.mod_lt _ (by decide)⟩
  change (q%288)%6=0 ∨
    (q%288)%6=2 ∨
    (q%288)%4=3 ∨
    (q%288)%8=5 ∨
    (q%288)%16=1 ∨
    (q%288)%96=9 ∨
    (q%288)%96=41 ∨
    (q%288)%96=73 ∨
    (q%288)%96=25 ∨
    (q%288)%96=57 ∨
    (q%288)%288=89 ∨
    (q%288)%288=185 ∨
    (q%288)%288=281 ∨
    (q%288)%12=4 ∨
    (q%288)%12=10 at h
  rw [Nat.mod_mod_of_dvd q (show 6 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 4 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 8 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 16 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 96 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 288 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 12 ∣ 288 by decide)] at h
  exact h

theorem all341 (q : Nat) (ih : Local (341+2048*q)) :
    Transfer (341+2048*q) := by
  rcases cover341 q with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 341+2048*q=341+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row0mod6 (q/6) ih
  · have eq : 341+2048*q=4437+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row2mod6 (q/6) ih
  · have eq : 341+2048*q=6485+8192*(q/4) := by omega
    rw [eq] at ih ⊢
    exact row3mod4 (q/4) ih
  · have eq : 341+2048*q=10581+16384*(q/8) := by omega
    rw [eq] at ih ⊢
    exact row5mod8 (q/8) ih
  · have eq : 341+2048*q=2389+32768*(q/16) := by omega
    rw [eq] at ih ⊢
    exact row1mod16 (q/16) ih
  · have eq : 341+2048*q=18773+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row9mod96 (q/96) ih
  · have eq : 341+2048*q=84309+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row41mod96 (q/96) ih
  · have eq : 341+2048*q=149845+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row73mod96 (q/96) ih
  · have eq : 341+2048*q=51541+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row25mod96 (q/96) ih
  · have eq : 341+2048*q=117077+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row57mod96 (q/96) ih
  · have eq : 341+2048*q=182613+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row89mod288 (q/288) ih
  · have eq : 341+2048*q=379221+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row185mod288 (q/288) ih
  · have eq : 341+2048*q=575829+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row281mod288 (q/288) ih
  · have eq : 341+2048*q=8533+24576*(q/12) := by omega
    rw [eq] at ih ⊢
    exact row4mod12 (q/12) ih
  · have eq : 341+2048*q=20821+24576*(q/12) := by omega
    rw [eq] at ih ⊢
    exact row10mod12 (q/12) ih

theorem transfer341 (i : Nat) (phase : i%2048=341) (ih : Local i) :
    Transfer i := by
  have eq : i = 341+2048*(i/2048) := by omega
  rw [eq] at ih ⊢
  exact all341 (i/2048) ih

theorem transferBoth (i : Nat) (h : Inside i) (ih : Local i) : Transfer i :=
  h.elim (fun h => transfer341 i h ih) (fun h => transfer1075 i h ih)

theorem fromSources (src : Sources) (i : Nat) (h : Inside i) : Transfer i :=
  transferBoth i h (ofSources src i)

theorem fromExterior
    (ext : ∀ j, U j → j%32≠3 → ¬Inside j → Transfer j)
    (i : Nat) (h : Inside i) : Transfer i :=
  transferBoth i h (fun j hj h3 out _ => ext j hj h3 out)

theorem phase1075 (src : Sources) (i : Nat) (h : i%2048=1075) : Transfer i :=
  fromSources src i (.inr h)

def Step (i : Nat) : Prop :=
  (∀ j, U j → j%32≠3 → Down i j → Transfer j) → Transfer i

/-- All other sectors still require a producer in the same fixed rank. -/
theorem completeOff3 (others : ∀ i, U i → i%32≠3 → ¬Inside i → Step i) :
    ∀ i, U i → i%32≠3 → Transfer i := by
  intro i
  induction i using (measure rank).wf.induction with
  | h i smaller =>
    intro hu n3
    have ih : ∀ j, U j → j%32≠3 → Down i j → Transfer j :=
      fun j hj off down => smaller j (lower down) hj off
    by_cases inside : Inside i
    · exact transferBoth i inside (fun j hj off _ down => ih j hj off down)
    · exact others i hu n3 inside ih

end P53Pair
