import TailTerminalShapeReduced
namespace TailTerminalShapeReducedOuter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailTerminalNormalize (src dst)
open TailTerminalPaidActual8 (root S Z)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Exit (A x y : Nat) : Prop :=
  (x=y ∨ (x=1 ∧ y=2)) ∨
  (y=27*x-1 ∧ x<A) ∨ (x=3*y+2 ∧ y<A) ∨
  (y=9*x-10 ∧ x<A) ∨ (y=x-4 ∧ x<A)

theorem liftExit (a A x y : Nat) (h : a<A) (e : Exit a x y) : Exit A x y := by
  unfold Exit at *
  rcases e with e|e|e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1,by omega⟩)))

theorem outer (h d : Nat) (hh : 2≤h) (hd : 0<d) :
    ∃ k x y, orbit (src h d) k=x ∧ orbit (9*src h d-10) k=y ∧ 0<x ∧ 0<y ∧ Exit (src h d) x y := by
  by_cases special : h=2 ∧ d=1
  · obtain ⟨r,s⟩ := special
    subst h
    subst d
    exact ⟨8,22,188,by decide +kernel,by decide +kernel,by decide,by decide,Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))⟩
  have extra : h=2 → 2≤d := by
    intro he
    by_cases q : d=1
    · exact False.elim (special ⟨he,q⟩)
    · omega
  have ha : 2<dst h d := by
    unfold dst
    have p : 0<3^(h+1)*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    omega
  have sm := TailTerminalNormalize.smaller h d hd
  obtain ⟨k,x,y,hx,hy,hp,hq,e⟩ := TailTerminalShapeReduced.router (dst h d) ha
  have E := TailTerminalNormalize.normalize h d
  refine ⟨2+2*h+k,x,y,?_,?_,hp,hq,?_⟩
  · rw [orbit_add,E.1,hx]
  · rw [orbit_add,E.2,hy]
  unfold TailTerminalShapeReduced.Exit at e
  rcases e with e|e|e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))
  · have H : TailTerminalShapeComplete.Exit (dst h d) x y :=
      Or.inr (Or.inr (Or.inr (Or.inr e)))
    have lt := TailTerminalShapeComplete.bound h d x y hh hd extra H
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1,lt⟩)))

theorem rootExit (v : Nat) (hv : v%8=6) :
    ∃ k x y, orbit (3*root.at v+2) k=x ∧ orbit (27*root.at v+20) k=y ∧
        0<x ∧ 0<y ∧ Exit (root.at v) x y := by
  have sp : 2<S.at v := by dsimp [S,Prog.at]; omega
  have sm : S.at v%4=2 := by dsimp [S,Prog.at]; omega
  obtain ⟨h,d,hd,hn,es,_,_⟩ := TailTerminalNormalize.allEven (S.at v) sp sm
  have mod : (S.at v)%64=2 := by dsimp [S,Prog.at]; omega
  have hh : 2≤h := by
    by_cases he : h=0
    · subst h
      rw [es] at mod
      unfold src at mod
      omega
    · by_cases he' : h=1
      · subst h
        rw [es] at mod
        unfold src at mod
        omega
      · omega
  obtain ⟨k,x,y,hx,hy,hp,hq,e⟩ := outer h d hh hd
  have L := meet_sound (xp root) 13 S 0 (by decide +kernel) v
  have R := meet_sound (yp root) 13 Z 0 (by decide +kernel) v
  rw [xp_at] at L
  rw [yp_at] at R
  change orbit (3*root.at v+2) 13=S.at v at L
  change orbit (27*root.at v+20) 13=Z.at v at R
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  have lt : S.at v<root.at v := by dsimp [S,root,Prog.at]; omega
  refine ⟨13+k,x,y,?_,?_,hp,hq,liftExit (S.at v) (root.at v) x y lt (by rwa [es])⟩
  · rw [orbit_add,L,es,hx]
  · rw [orbit_add,R,ez,es,hy]
#print axioms outer
#print axioms rootExit
end TailTerminalShapeReducedOuter
