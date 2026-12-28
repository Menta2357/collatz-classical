import MinY1175Double
namespace MinY1175Signed
open MinYWeight1075 MinYWeight1075Bank MinY1175Full MinY1175Double
def Z (u : Nat) := 203111276998+282429536481*u
theorem pathX (u : Nat) : iter 19 (5410191799751+7522959753216*u)=Z u := by
  unfold Z
  have S0 : F (5410191799751+7522959753216*u)=8115287699627+11284439629824*u := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (8115287699627+11284439629824*u)=12172931549441+16926659444736*u := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (12172931549441+16926659444736*u)=18259397324162+25389989167104*u := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (18259397324162+25389989167104*u)=9129698662081+12694994583552*u := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (9129698662081+12694994583552*u)=13694547993122+19042491875328*u := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (13694547993122+19042491875328*u)=6847273996561+9521245937664*u := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (6847273996561+9521245937664*u)=10270910994842+14281868906496*u := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (10270910994842+14281868906496*u)=5135455497421+7140934453248*u := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (5135455497421+7140934453248*u)=7703183246132+10711401679872*u := by unfold F; rw [if_neg (by omega)]; omega
  have S9 : F (7703183246132+10711401679872*u)=3851591623066+5355700839936*u := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (3851591623066+5355700839936*u)=1925795811533+2677850419968*u := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (1925795811533+2677850419968*u)=2888693717300+4016775629952*u := by unfold F; rw [if_neg (by omega)]; omega
  have S12 : F (2888693717300+4016775629952*u)=1444346858650+2008387814976*u := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (1444346858650+2008387814976*u)=722173429325+1004193907488*u := by unfold F; rw [if_pos (by omega)]; omega
  have S14 : F (722173429325+1004193907488*u)=1083260143988+1506290861232*u := by unfold F; rw [if_neg (by omega)]; omega
  have S15 : F (1083260143988+1506290861232*u)=541630071994+753145430616*u := by unfold F; rw [if_pos (by omega)]; omega
  have S16 : F (541630071994+753145430616*u)=270815035997+376572715308*u := by unfold F; rw [if_pos (by omega)]; omega
  have S17 : F (270815035997+376572715308*u)=406222553996+564859072962*u := by unfold F; rw [if_neg (by omega)]; omega
  have S18 : F (406222553996+564859072962*u)=203111276998+282429536481*u := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13,S14,S15,S16,S17,S18]

theorem x (u : Nat) : iter 19 (X (a u))=Z u := by
  unfold X a
  rw [show 3*(1803397266583+2507653251072*u)+2=5410191799751+7522959753216*u by omega,pathX]
theorem y (u : Nat) : iter 19 (Y (a u))=3*Z u-1 := by
  unfold Y a
  rw [show 27*(1803397266583+2507653251072*u)+20=48691726197761+67706637778944*u by omega,MinY1175Full.pathL]
  unfold Z
  omega
theorem equiv (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (u : Nat) :
    (C (X (a u)) → C (Y (a u))) ↔ (C (Z u) → C (3*Z u-1)) := by
  have shift : ∀ k n,C (iter k n) ↔ C n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k h => intro n; exact (h (F n)).trans (I n)
  rw [←shift 19 (X (a u)),x,←shift 19 (Y (a u)),y]
theorem evenPair (t : Nat) :
    F (Z (2*t))=101555638499+282429536481*t ∧
    F (3*Z (2*t)-1)=9*(101555638499+282429536481*t)-1 := by
  unfold Z F
  rw [if_pos (by omega),if_neg (by omega)]
  constructor <;> omega
theorem oddPair (t : Nat) :
    F (Z (1+2*t))=728311220219+847288609443*t ∧
    F (3*Z (1+2*t)-1)=728311220218+847288609443*t := by
  unfold Z F
  rw [if_neg (by omega),if_pos (by omega)]
  constructor <;> omega
end MinY1175Signed
