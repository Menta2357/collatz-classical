import TernaryBridge
namespace ExitSeven65
open Nexo701 TernaryBridge

def D (z : Nat) := (3*z+1)/8
def T8 (h : Nat) := 4655+52488*h
def T5 (h : Nat) := 551+648*h
def A8 (h : Nat) := (256*T8 h-89)/81
def A5 (h : Nat) := (32*T5 h-10)/9
def v8 (h : Nat) := (A8 h-2)/3
def v5 (h : Nat) := (A5 h-2)/3

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

theorem source8 (h : Nat) : X (v8 h) = A8 h ∧ A8 h % 9 = 5 ∧ ¬3 ∣ (v8 h+1) := by
  unfold X v8 A8 T8; omega

-- OOOEEOEE
theorem X8 (h : Nat) : run 8 (X (v8 h)) = T8 h ∧ trace 8 (X (v8 h)) = [1,1,1,0,0,1,0,0] := by
  have h0 : run 0 (X (v8 h)) = 14711+165888*h := by unfold run X v8 A8 T8; omega
  have p0 : run 0 (X (v8 h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (v8 h)) = 22067+248832*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (v8 h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (v8 h)) = 33101+373248*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (v8 h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (v8 h)) = 49652+559872*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (v8 h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (v8 h)) = 24826+279936*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (v8 h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (v8 h)) = 12413+139968*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (v8 h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (v8 h)) = 18620+209952*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (v8 h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (v8 h)) = 9310+104976*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (v8 h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (v8 h)) = 4655+52488*h := by rw [run,h7]; unfold F; split <;> omega
  exact ⟨by rw [h8]; unfold T8; omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7] <;> rfl⟩

-- OEOEEEOO
theorem Y8 (h : Nat) : run 8 (Y (v8 h)) = 9*T8 h-1 ∧ trace 8 (Y (v8 h)) = [1,0,1,0,0,0,1,1] := by
  have h0 : run 0 (Y (v8 h)) = 132401+1492992*h := by unfold run Y v8 A8 T8; omega
  have p0 : run 0 (Y (v8 h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (v8 h)) = 198602+2239488*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (v8 h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (v8 h)) = 99301+1119744*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (v8 h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (v8 h)) = 148952+1679616*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (v8 h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (v8 h)) = 74476+839808*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (v8 h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (v8 h)) = 37238+419904*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (v8 h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (v8 h)) = 18619+209952*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (v8 h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (v8 h)) = 27929+314928*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (v8 h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (v8 h)) = 41894+472392*h := by rw [run,h7]; unfold F; split <;> omega
  exact ⟨by rw [h8]; unfold T8; omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7] <;> rfl⟩

theorem oriented8 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat)
    (pv : P C (v8 h)) : C (T8 h) → C (9*T8 h-1) := by
  rw [← (Y8 h).1, ← (X8 h).1]
  exact fun hc => (along stable _ _).mp (pv ((along stable _ _).mpr hc))

theorem source5 (h : Nat) : X (v5 h) = A5 h ∧ A5 h % 9 = 5 ∧ ¬3 ∣ (v5 h+1) := by
  unfold X v5 A5 T5; omega

-- EOOEE
theorem X5 (h : Nat) : run 5 (X (v5 h)) = T5 h ∧ trace 5 (X (v5 h)) = [0,1,1,0,0] := by
  have h0 : run 0 (X (v5 h)) = 1958+2304*h := by unfold run X v5 A5 T5; omega
  have p0 : run 0 (X (v5 h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (v5 h)) = 979+1152*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (v5 h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (v5 h)) = 1469+1728*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (v5 h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (v5 h)) = 2204+2592*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (v5 h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (v5 h)) = 1102+1296*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (v5 h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (v5 h)) = 551+648*h := by rw [run,h4]; unfold F; split <;> omega
  exact ⟨by rw [h5]; unfold T5; omega, by simp only [trace,p0,p1,p2,p3,p4] <;> rfl⟩

-- EEEOO
theorem Y5 (h : Nat) : run 5 (Y (v5 h)) = 9*T5 h-1 ∧ trace 5 (Y (v5 h)) = [0,0,0,1,1] := by
  have h0 : run 0 (Y (v5 h)) = 17624+20736*h := by unfold run Y v5 A5 T5; omega
  have p0 : run 0 (Y (v5 h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (v5 h)) = 8812+10368*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (v5 h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (v5 h)) = 4406+5184*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (v5 h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (v5 h)) = 2203+2592*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (v5 h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (v5 h)) = 3305+3888*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (v5 h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (v5 h)) = 4958+5832*h := by rw [run,h4]; unfold F; split <;> omega
  exact ⟨by rw [h5]; unfold T5; omega, by simp only [trace,p0,p1,p2,p3,p4] <;> rfl⟩

theorem oriented5 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat)
    (pv : P C (v5 h)) : C (T5 h) → C (9*T5 h-1) := by
  rw [← (Y5 h).1, ← (X5 h).1]
  exact fun hc => (along stable _ _).mp (pv ((along stable _ _).mpr hc))

theorem initial (t : Nat) :
    let u := 65+162*t
    let z := 296+729*t
    F (X u) = z ∧ F (Y u) = 9*z-1 ∧ X u % 2 = 1 ∧ Y u % 2 = 1 := by
  dsimp only
  unfold X Y F
  split <;> split <;> omega

theorem renewal (z : Nat) (hg : z%8=5) :
    run 3 z = D z ∧ run 3 (9*z-1) = 9*D z-1 ∧
    trace 3 z = [1,0,0] ∧ trace 3 (9*z-1) = [0,0,1] ∧
    8*(5*D z-1) = 3*(5*z-1) := by
  have a : F z = (3*z+1)/2 := by unfold F; split <;> omega
  have b : F ((3*z+1)/2) = (3*z+1)/4 := by unfold F; split <;> omega
  have c : F (9*z-1) = (9*z-1)/2 := by unfold F; split <;> omega
  have e : F ((9*z-1)/2) = (9*z-1)/4 := by unfold F; split <;> omega
  simp only [trace,run,a,b,c,e,List.nil_append,List.cons_append]
  unfold D F
  simp only [List.cons.injEq, and_true]
  split <;> split <;> omega

def Valid : Nat → Nat → Prop
  | 0, _ => True
  | k+1, z => Valid k z ∧ (iterateD k z)%8=5
where
  iterateD : Nat → Nat → Nat
    | 0, z => z
    | k+1, z => D (iterateD k z)

theorem historicalGuards (t : Nat) :
    let z := 296+729*t
    (Valid 2 z → Valid.iterateD 2 z = (9*z+11)/64 ∧ Valid.iterateD 2 z % 6561 = 4655) ∧
    (∀ k, Valid (k+3) z → Valid.iterateD (k+3) z % 81 = 65) := by
  dsimp only
  have two : Valid 2 (296+729*t) → Valid.iterateD 2 (296+729*t) = (9*(296+729*t)+11)/64 ∧ Valid.iterateD 2 (296+729*t)%6561=4655 := by
    simp only [Valid,Valid.iterateD,D]; omega
  refine ⟨two, ?_⟩
  · intro k
    induction k with
    | zero =>
      intro hv
      obtain ⟨prev,hg⟩ := hv
      change Valid.iterateD 2 (296+729*t)%8=5 at hg
      have ht := (two prev).2
      let z := Valid.iterateD 2 (296+729*t)
      change z%6561=4655 at ht
      change z%8=5 at hg
      have eq : z=4655+6561*(z/6561) := by omega
      have rem : (z/6561)%8=6 := by omega
      have form : z=44021+52488*((z/6561)/8) := by omega
      change D (Valid.iterateD 2 _) % 81 = 65
      change ((3*z+1)/8)%81=65
      generalize (z/6561/8) = j at form
      rw [form]
      omega
    | succ k ih =>
      intro hv
      obtain ⟨prev,hg⟩ := hv
      have ht := ih prev
      change D (Valid.iterateD (k+3) _) % 81 = 65
      unfold D
      omega

theorem exitGuards (T : Nat) (exit7 : T%8=7) :
    (T%6561=4655 ↔ ∃ h, T=T8 h) ∧ (T%81=65 ↔ ∃ h, T=T5 h) := by
  unfold T8 T5
  constructor <;> constructor
  · intro h; exact ⟨T/52488,by omega⟩
  · rintro ⟨h,rfl⟩; omega
  · intro h; exact ⟨T/648,by omega⟩
  · rintro ⟨h,rfl⟩; omega
end ExitSeven65
