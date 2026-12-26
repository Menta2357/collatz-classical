import ShadowBurdaDyadicGapEvenReturn
namespace ShadowBurdaDyadicGapMixedRouter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapReturnV2 (Gap)
set_option maxHeartbeats 5000000
def Exit (c q : Nat) : Prop :=
  (c=3 ∧ q%8≠3 ∧ q%64≠30) ∨ (∃ w, c=1 ∧ q=9*w+1) ∨ (∃ w, c=9 ∧ q=81*w+71)
def Result (p : Nat) : Prop :=
  ∃ k c q, orbit p k=q ∧ orbit (p+3) k=q+c ∧ Exit c q ∧
    (c≠9 → q≤p)
private theorem step0 (w : Nat) :
    orbit (32*w+3) 5=9*w+1 ∧ orbit (32*w+3+3) 5=9*w+1+1 := by
  have A := meet_sound ⟨3,32⟩ 5 ⟨1,9⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨6,32⟩ 5 ⟨2,9⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 32*w+3=3+32*w by omega,show 3+32*w+3=6+32*w by omega,
      show 9*w+1=1+9*w by omega,show 1+9*w+1=2+9*w by omega]
  exact ⟨A,B⟩
private theorem step1 (w : Nat) :
    orbit (32*w+11) 5=27*w+10 ∧ orbit (32*w+11+3) 5=27*w+10+3 := by
  have A := meet_sound ⟨11,32⟩ 5 ⟨10,27⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨14,32⟩ 5 ⟨13,27⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 32*w+11=11+32*w by omega,show 11+32*w+3=14+32*w by omega,
      show 27*w+10=10+27*w by omega,show 10+27*w+3=13+27*w by omega]
  exact ⟨A,B⟩
private theorem step2 (w : Nat) :
    orbit (32*w+19) 5=27*w+17 ∧ orbit (32*w+19+3) 5=27*w+17+3 := by
  have A := meet_sound ⟨19,32⟩ 5 ⟨17,27⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨22,32⟩ 5 ⟨20,27⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 32*w+19=19+32*w by omega,show 19+32*w+3=22+32*w by omega,
      show 27*w+17=17+27*w by omega,show 17+27*w+3=20+27*w by omega]
  exact ⟨A,B⟩
private theorem step3 (w : Nat) :
    orbit (32*w+27) 5=81*w+71 ∧ orbit (32*w+27+3) 5=81*w+71+9 := by
  have A := meet_sound ⟨27,32⟩ 5 ⟨71,81⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨30,32⟩ 5 ⟨80,81⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 32*w+27=27+32*w by omega,show 27+32*w+3=30+32*w by omega,
      show 81*w+71=71+81*w by omega,show 71+81*w+9=80+81*w by omega]
  exact ⟨A,B⟩
private theorem even0 (w : Nat) :
    orbit (256*w+30) 8=81*w+10 ∧ orbit (256*w+30+3) 8=81*w+10+1 := by
  have A := meet_sound ⟨30,256⟩ 8 ⟨10,81⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨33,256⟩ 8 ⟨11,81⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 256*w+30=30+256*w by omega,show 30+256*w+3=33+256*w by omega,
      show 81*w+10=10+81*w by omega,show 10+81*w+1=11+81*w by omega]
  exact ⟨A,B⟩
private theorem even1 (w : Nat) :
    orbit (256*w+94) 8=243*w+91 ∧ orbit (256*w+94+3) 8=243*w+91+3 := by
  have A := meet_sound ⟨94,256⟩ 8 ⟨91,243⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨97,256⟩ 8 ⟨94,243⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 256*w+94=94+256*w by omega,show 94+256*w+3=97+256*w by omega,
      show 243*w+91=91+243*w by omega,show 91+243*w+3=94+243*w by omega]
  exact ⟨A,B⟩
private theorem even2 (w : Nat) :
    orbit (256*w+158) 8=243*w+152 ∧ orbit (256*w+158+3) 8=243*w+152+3 := by
  have A := meet_sound ⟨158,256⟩ 8 ⟨152,243⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨161,256⟩ 8 ⟨155,243⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 256*w+158=158+256*w by omega,show 158+256*w+3=161+256*w by omega,
      show 243*w+152=152+243*w by omega,show 152+243*w+3=155+243*w by omega]
  exact ⟨A,B⟩
private theorem even3 (w : Nat) :
    orbit (256*w+222) 8=729*w+638 ∧ orbit (256*w+222+3) 8=729*w+638+9 := by
  have A := meet_sound ⟨222,256⟩ 8 ⟨638,729⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨225,256⟩ 8 ⟨647,729⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  rw [show 256*w+222=222+256*w by omega,show 222+256*w+3=225+256*w by omega,
      show 729*w+638=638+729*w by omega,show 638+729*w+9=647+729*w by omega]
  exact ⟨A,B⟩
private theorem liftResult (p t steps : Nat) (lt : t<p)
    (A : orbit p steps=t) (B : orbit (p+3) steps=t+3) (H : Result t) : Result p := by
  obtain ⟨k,c,q,L,R,E,small⟩ := H
  refine ⟨steps+k,c,q,?_,?_,E,?_⟩
  · rw [orbit_add,A,L]
  · rw [orbit_add,B,R]
  · exact fun h => Nat.le_trans (small h) (Nat.le_of_lt lt)
theorem router (p : Nat) : Result p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases H : p%8=3
    · let w := p/32
      have split : p%32=3 ∨ p%32=11 ∨ p%32=19 ∨ p%32=27 := by omega
      rcases split with A|A|A|A
      · have P : p=32*w+3 := by dsimp [w]; omega
        have E := step0 w
        rw [←P] at E
        exact ⟨5,1,9*w+1,E.1,E.2,Or.inr (Or.inl ⟨w,rfl,rfl⟩),by omega⟩
      · have P : p=32*w+11 := by dsimp [w]; omega
        have E := step1 w
        rw [←P] at E
        have lt : 27*w+10<p := by omega
        exact liftResult p (27*w+10) 5 lt E.1 E.2 (ih _ lt)
      · have P : p=32*w+19 := by dsimp [w]; omega
        have E := step2 w
        rw [←P] at E
        have lt : 27*w+17<p := by omega
        exact liftResult p (27*w+17) 5 lt E.1 E.2 (ih _ lt)
      · have P : p=32*w+27 := by dsimp [w]; omega
        have E := step3 w
        rw [←P] at E
        exact ⟨5,9,81*w+71,E.1,E.2,Or.inr (Or.inr ⟨w,rfl,rfl⟩),by simp⟩

    · by_cases J : p%64=30
      · let w := p/256
        have split : p%256=30 ∨ p%256=94 ∨ p%256=158 ∨ p%256=222 := by omega
        rcases split with A|A|A|A
        · have P : p=256*w+30 := by dsimp [w]; omega
          have E := even0 w
          rw [←P] at E
          exact ⟨8,1,81*w+10,E.1,E.2,Or.inr (Or.inl ⟨9*w+1,rfl,by omega⟩),by omega⟩
        · have P : p=256*w+94 := by dsimp [w]; omega
          have E := even1 w
          rw [←P] at E
          have lt : 243*w+91<p := by omega
          exact liftResult p (243*w+91) 8 lt E.1 E.2 (ih _ lt)
        · have P : p=256*w+158 := by dsimp [w]; omega
          have E := even2 w
          rw [←P] at E
          have lt : 243*w+152<p := by omega
          exact liftResult p (243*w+152) 8 lt E.1 E.2 (ih _ lt)
        · have P : p=256*w+222 := by dsimp [w]; omega
          have E := even3 w
          rw [←P] at E
          exact ⟨8,9,729*w+638,E.1,E.2,Or.inr (Or.inr ⟨9*w+7,rfl,by omega⟩),by simp⟩
      · exact ⟨0,3,p,rfl,rfl,Or.inl ⟨rfl,H,J⟩,by omega⟩
end ShadowBurdaDyadicGapMixedRouter
