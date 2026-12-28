import MinYWeight1075Bank
namespace MinY1175Full
set_option maxHeartbeats 400000
open MinYWeightSupport MinYWeight1075 MinYWeight1075Bank
def a (u : Nat) := 1803397266583+2507653251072*u
def j (u : Nat) := 570606166379+793437161472*u
theorem originWeight (u : Nat) : wt (a u) sectors=1 := by
  apply weightOne
  · unfold a; omega
  · unfold a; omega
  · rw [show (a u)%2048=1175 by unfold a; omega]
    decide +kernel
theorem sourceWeight (u : Nat) : wt (j u) sectors=1 := by
  apply weightOne
  · unfold j; omega
  · unfold j; omega
  · rw [show (j u)%2048=363 by unfold j; omega]
    decide +kernel
theorem rankDown (u : Nat) : 256*R (j u)<81*R (a u) := by
  unfold R
  rw [originWeight,sourceWeight]
  unfold a j
  omega
theorem notNewDown (u : Nat) : ¬4096*R (j u)<729*R (a u) := by
  unfold R
  rw [originWeight,sourceWeight]
  unfold a j
  omega
theorem pathL (u : Nat) : iter 19 (48691726197761+67706637778944*u)=609333830993+847288609443*u := by
  have S0 : F (48691726197761+67706637778944*u)=73037589296642+101559956668416*u := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (73037589296642+101559956668416*u)=36518794648321+50779978334208*u := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (36518794648321+50779978334208*u)=54778191972482+76169967501312*u := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (54778191972482+76169967501312*u)=27389095986241+38084983750656*u := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (27389095986241+38084983750656*u)=41083643979362+57127475625984*u := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (41083643979362+57127475625984*u)=20541821989681+28563737812992*u := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (20541821989681+28563737812992*u)=30812732984522+42845606719488*u := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (30812732984522+42845606719488*u)=15406366492261+21422803359744*u := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (15406366492261+21422803359744*u)=23109549738392+32134205039616*u := by unfold F; rw [if_neg (by omega)]; omega
  have S9 : F (23109549738392+32134205039616*u)=11554774869196+16067102519808*u := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (11554774869196+16067102519808*u)=5777387434598+8033551259904*u := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (5777387434598+8033551259904*u)=2888693717299+4016775629952*u := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (2888693717299+4016775629952*u)=4333040575949+6025163444928*u := by unfold F; rw [if_neg (by omega)]; omega
  have S13 : F (4333040575949+6025163444928*u)=6499560863924+9037745167392*u := by unfold F; rw [if_neg (by omega)]; omega
  have S14 : F (6499560863924+9037745167392*u)=3249780431962+4518872583696*u := by unfold F; rw [if_pos (by omega)]; omega
  have S15 : F (3249780431962+4518872583696*u)=1624890215981+2259436291848*u := by unfold F; rw [if_pos (by omega)]; omega
  have S16 : F (1624890215981+2259436291848*u)=2437335323972+3389154437772*u := by unfold F; rw [if_neg (by omega)]; omega
  have S17 : F (2437335323972+3389154437772*u)=1218667661986+1694577218886*u := by unfold F; rw [if_pos (by omega)]; omega
  have S18 : F (1218667661986+1694577218886*u)=609333830993+847288609443*u := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13,S14,S15,S16,S17,S18]
theorem pathR (u : Nat) : iter 11 (15406366492253+21422803359744*u)=609333830993+847288609443*u := by
  have S0 : F (15406366492253+21422803359744*u)=23109549738380+32134205039616*u := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (23109549738380+32134205039616*u)=11554774869190+16067102519808*u := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (11554774869190+16067102519808*u)=5777387434595+8033551259904*u := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (5777387434595+8033551259904*u)=8666081151893+12050326889856*u := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (8666081151893+12050326889856*u)=12999121727840+18075490334784*u := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (12999121727840+18075490334784*u)=6499560863920+9037745167392*u := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (6499560863920+9037745167392*u)=3249780431960+4518872583696*u := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (3249780431960+4518872583696*u)=1624890215980+2259436291848*u := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (1624890215980+2259436291848*u)=812445107990+1129718145924*u := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (812445107990+1129718145924*u)=406222553995+564859072962*u := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (406222553995+564859072962*u)=609333830993+847288609443*u := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10]

theorem meet (u : Nat) : iter 19 (Y (a u))=iter 11 (Y (j u)) := by
  unfold Y a j
  rw [show 27*(1803397266583+2507653251072*u)+20=48691726197761+67706637778944*u by omega,
      show 27*(570606166379+793437161472*u)+20=15406366492253+21422803359744*u by omega,
      pathL,pathR]
theorem close (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (u : Nat)
    (ih : ∀ v,R v<R (a u) → v%2=1 → C (Y v)) : C (Y (a u)) := by
  have K := rankDown u
  have H := ih (j u) (by omega) (by unfold j; omega)
  have shift : ∀ k n,C (iter k n) ↔ C n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k h => intro n; exact (h (F n)).trans (I n)
  have V : C (iter 11 (Y (j u))) := (shift 11 (Y (j u))).mpr H
  have W : C (iter 19 (Y (a u))) := by rw [meet u]; exact V
  exact (shift 19 (Y (a u))).mp W
end MinY1175Full
