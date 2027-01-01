import MinYNeighborReverseRun
namespace MinY1175FullPhase
open MinYWeight1075 MinYNeighborTransition
open MinYNeighborHeight MinYNeighborSecondHeight MinYNeighborReverseRun
def a (t : Nat) := 1175+2048*t
def X (i : Nat) := 3*i+2
def Y (i : Nat) := 27*i+20
def Z (t : Nat) := 1256+2187*t
def n (s : Nat) := 5164+6561*s
theorem pathX (t : Nat) : iter 11 (3527+6144*t)=1256+2187*t := by
  have S0 : F (3527+6144*t)=5291+9216*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (5291+9216*t)=7937+13824*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (7937+13824*t)=11906+20736*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (11906+20736*t)=5953+10368*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (5953+10368*t)=8930+15552*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (8930+15552*t)=4465+7776*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (4465+7776*t)=6698+11664*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (6698+11664*t)=3349+5832*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (3349+5832*t)=5024+8748*t := by unfold F; rw [if_neg (by omega)]; omega
  have S9 : F (5024+8748*t)=2512+4374*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (2512+4374*t)=1256+2187*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10]
theorem pathY (t : Nat) : iter 11 (31745+55296*t)=3767+6561*t := by
  have S0 : F (31745+55296*t)=47618+82944*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (47618+82944*t)=23809+41472*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (23809+41472*t)=35714+62208*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (35714+62208*t)=17857+31104*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (17857+31104*t)=26786+46656*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (26786+46656*t)=13393+23328*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (13393+23328*t)=20090+34992*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (20090+34992*t)=10045+17496*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (10045+17496*t)=15068+26244*t := by unfold F; rw [if_neg (by omega)]; omega
  have S9 : F (15068+26244*t)=7534+13122*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (7534+13122*t)=3767+6561*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10]

theorem x (t : Nat) : iter 11 (X (a t))=Z t := by
  unfold X a Z
  rw [show 3*(1175+2048*t)+2=3527+6144*t by omega,pathX]
theorem y (t : Nat) : iter 11 (Y (a t))=3*Z t-1 := by
  unfold Y a Z
  rw [show 27*(1175+2048*t)+20=31745+55296*t by omega,pathY]
  omega
theorem oddPair (s : Nat) :
    F (Z (1+2*s))=n s+1 ∧ F (3*Z (1+2*s)-1)=n s := by
  unfold Z n F
  rw [if_neg (by omega),if_pos (by omega)]
  constructor <;> omega
theorem oddEquiv (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) :
    (C (X (a (1+2*s))) → C (Y (a (1+2*s)))) ↔ Neighbor C (n s) := by
  unfold Neighbor
  rw [←shift C I 11 (X (a (1+2*s))),x,←shift C I 11 (Y (a (1+2*s))),y,
      ←I (Z (1+2*s)),←I (3*Z (1+2*s)-1),(oddPair s).1,(oddPair s).2]
def Guard (s : Nat) : Prop :=
  ∃ h v, 0<v ∧ n s=1+4^h*v ∧
  ((3^h*v)%8=3 ∨
    (∃ w l d,1+3^h*v=8*(2+4*w) ∧ 1+3*w=4^l*d ∧ Terminal (3^l*d)) ∨
    (∃ k r u,0<u ∧ 1+3^h*v=4*k+2 ∧ 3*k+3=2^r*u ∧ (3^r*u)%4=3))
theorem close (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) (G : Guard s) :
    C (X (a (1+2*s))) → C (Y (a (1+2*s))) := by
  apply (oddEquiv C I s).mpr
  obtain ⟨h,v,V,E,H⟩:=G
  rw [E]
  rcases H with H|⟨w,l,d,A,B,D⟩|⟨k,r,u,U,A,B,D⟩
  · exact directHeight C I h v V H
  · exact secondHeight C I h v w l d V A B D
  · exact neighborReverseHeight C I h v k r u V U A B D
theorem both (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) (G : Guard s) :
    C (X (a (1+2*s))) ↔ C (Y (a (1+2*s))) := by
  classical
  refine ⟨close C I s G,?_⟩
  intro HY
  apply Classical.byContradiction
  intro HX
  exact close (fun n => ¬C n) (fun n => not_congr (I n)) s G HX HY
end MinY1175FullPhase
