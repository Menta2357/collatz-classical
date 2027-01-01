import MinY1175Full
namespace MinY1175Double
open MinYWeight1075 MinYWeight1075Bank MinY1175Full
def X (v : Nat) := 3*v+2
theorem pathL (u : Nat) : iter 14 (5410191799751+7522959753216*u)=722173429325+1004193907488*u := by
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
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem pathR (u : Nat) : iter 6 (1711818499139+2380311484416*u)=722173429325+1004193907488*u := by
  have S0 : F (1711818499139+2380311484416*u)=2567727748709+3570467226624*u := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (2567727748709+3570467226624*u)=3851591623064+5355700839936*u := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (3851591623064+5355700839936*u)=1925795811532+2677850419968*u := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (1925795811532+2677850419968*u)=962897905766+1338925209984*u := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (962897905766+1338925209984*u)=481448952883+669462604992*u := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (481448952883+669462604992*u)=722173429325+1004193907488*u := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]

theorem meetX (u : Nat) : iter 14 (X (a u))=iter 6 (X (j u)) := by
  unfold X a j
  rw [show 3*(1803397266583+2507653251072*u)+2=5410191799751+7522959753216*u by omega,
      show 3*(570606166379+793437161472*u)+2=1711818499139+2380311484416*u by omega,
      pathL,pathR]
theorem outside (u : Nat) : 3 ∣ j u+1 := by unfold j; omega
theorem equiv (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (u : Nat) :
    (C (X (a u)) → C (Y (a u))) ↔ (C (X (j u)) → C (Y (j u))) := by
  have shift : ∀ k n,C (iter k n) ↔ C n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k h => intro n; exact (h (F n)).trans (I n)
  have ex : C (X (a u)) ↔ C (X (j u)) := by
    rw [←shift 14 (X (a u)),meetX u,shift 6 (X (j u))]
  have ey : C (Y (a u)) ↔ C (Y (j u)) := by
    rw [←shift 19 (Y (a u)),meet u,shift 11 (Y (j u))]
  exact ⟨fun h x => ey.mp (h (ex.mpr x)),fun h x => ey.mpr (h (ex.mp x))⟩
end MinY1175Double
