import R370ReserveShiftedSeedActive
import NexoOddTernaryNoCut
import NexoTernaryHeightX
import R370Y58_7046
import Q19Strict

namespace R370Y58Terminal62
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock R370Y58Height
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem powNine (q : Nat) : 9^q%4=1 := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem finalPhase (m u : Nat) (hm : 1≤m) (hu : u%4=3^m%4) :
    (3^(m-1)*u)%4=3 := by
  rw [Nat.mul_mod,hu,←Nat.mul_mod]
  have E : 3^(m-1)*3^m=9^(m-1)*3 := by
    conv => lhs; rhs; rw [show m=m-1+1 by omega,Nat.pow_succ]
    rw [←Nat.mul_assoc,←Nat.mul_pow]
  rw [E,Nat.mul_mod,powNine]

theorem terminal (m u z : Nat) (hm : 2≤m) (pos : 0<u)
    (eq : z+2=2^m*u) (hu : u%4=3^m%4) :
    orbit (1+z) (m+2) = orbit (2+3*z) (m+2) := by
  let a := 3^(m-1)*u
  have ha : a%4=3 := finalPhase m u (by omega) hu
  have ea : 3^m*u=3*a := by
    dsimp [a]
    conv => lhs; lhs; rw [show m=m-1+1 by omega,Nat.pow_succ]
    ac_rfl
  have low : orbit (1+z) m+1=3*a := by
    rw [← ea]
    rw [← R370OrbitAdapter.orbit_eq]
    exact NexoTernaryHeightX.oddRun m (1+z) u (by omega)
  let W := 2^(m-2)*(3*u)
  have eW : W*4=3*(z+2) := by
    have H : 2^m=2^(m-2)*4 := by
      conv => lhs; rw [show m=m-2+2 by omega,Nat.pow_add]; rfl
    rw [eq,H]
    dsimp [W]; ac_rfl
  have wpos : 0<W := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have pre : orbit (2+3*z) 2+1=W := by
    have E : 2+3*z=4*(W-1) := by omega
    rw [E]
    have H := meet_sound ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) (W-1)
    change orbit (0+4*(W-1)) 2=0+1*(W-1) at H
    rw [Nat.zero_add,Nat.zero_add,Nat.one_mul] at H
    omega
  have high : orbit (2+3*z) m+1=a := by
    conv => lhs; lhs; rhs; rw [show m=2+(m-2) by omega]
    rw [orbit_add,←R370OrbitAdapter.orbit_eq]
    have H := NexoTernaryHeightX.oddRun (m-2) (orbit (2+3*z) 2) (3*u) pre
    have E : 3^(m-2)*(3*u)=a := by
      dsimp [a]
      rw [show m-1=m-2+1 by omega,Nat.pow_succ,Nat.mul_assoc]
    exact H.trans E
  let j := a/4
  have ej : a=3+4*j := by
    have H := Nat.div_add_mod a 4
    dsimp [j]; omega
  have lowEq : orbit (1+z) m=8+12*j := by omega
  have highEq : orbit (2+3*z) m=2+4*j := by omega
  rw [orbit_add,orbit_add,lowEq,highEq]
  exact meet_sound ⟨8,12⟩ 2 ⟨2,4⟩ 2 (by decide +kernel) j

private theorem lowPrefix (r : Nat) :
    orbit (q.at (4*r)) 2 = 1+center r := by
  have book := meet_sound ⟨22982448920914237358,600378541187996484⟩ 2
    ⟨17236836690685678019,450283905890997363⟩ 0 (by decide +kernel) r
  change orbit (22982448920914237358+600378541187996484*r) 2 =
    17236836690685678019+450283905890997363*r at book
  have x : q.at (4*r) = 22982448920914237358+600378541187996484*r := by
    dsimp [q,Prog.at]; omega
  have y : 1+center r = 17236836690685678019+450283905890997363*r := by
    unfold center
    omega
  simpa only [x,y] using book

private theorem highPrefix (r : Nat) :
    orbit (9*q.at (4*r)+2) 2 = 2+3*center r := by
  have book := meet_sound ⟨206842040288228136224,5403406870691968356⟩ 2
    ⟨51710510072057034056,1350851717672992089⟩ 0 (by decide +kernel) r
  change orbit (206842040288228136224+5403406870691968356*r) 2 =
    51710510072057034056+1350851717672992089*r at book
  have x : 9*q.at (4*r)+2 = 206842040288228136224+5403406870691968356*r := by
    dsimp [q,Prog.at]; omega
  have y : 2+3*center r = 51710510072057034056+1350851717672992089*r := by
    unfold center
    omega
  simpa only [x,y] using book

theorem heightMeet (h r b m u : Nat) (hc : center r=4^h*b)
    (hm : 5≤m) (pos : 0<u) (eq : 3^h*b+2=2^m*u) (hu : u%4=3^m%4) :
    orbit (Y (a.at (4*r))) (54+2*h+m) =
      orbit (Y (j.at (4*r))) (43+2*h+m) := by
  calc
    orbit (Y (a.at (4*r))) (54+2*h+m) = orbit (2+3*(3^h*b)) (m+2) := by
      rw [show 54+2*h+m=50+(2+(2*h+(m+2))) by omega,orbit_add,yOrigin,
        orbit_add,highPrefix,hc,orbit_add,(normalize h b).2]
    _ = orbit (1+3^h*b) (m+2) := (terminal m u _ (by omega) pos eq hu).symm
    _ = orbit (Y (j.at (4*r))) (43+2*h+m) := by
      symm
      rw [show 43+2*h+m=39+(2+(2*h+(m+2))) by omega,orbit_add,ySource,
        orbit_add,lowPrefix,hc,orbit_add,(normalize h b).1]

def A : Nat := 12536673097461016820733
def J : Nat := 1487505645841321820037

theorem point : Transfer J → Transfer A := by
  intro src conv
  have hx := (converges_shift (X (a.at (4*386))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*386))) 50).mpr
    (src ((converges_shift (X (j.at (4*386))) 6).mp hx))
  have hit := heightMeet 1 386 47761606091152665034 5 4477650571045562347
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide)
  change orbit (Y A) 61=orbit (Y J) 50 at hit
  change Converges (orbit (Y J) 50) at hy
  rw [←hit] at hy
  exact (converges_shift (Y A) 61).mp hy

theorem pointOddA : ¬R370OddTernaryInverseActive.Cut A :=
  NexoOddTernaryNoCut.sound A (by decide +kernel)
theorem pointOddJ : ¬R370OddTernaryInverseActive.Cut J :=
  NexoOddTernaryNoCut.sound J (by decide +kernel)


private theorem middleNo (n : Nat) (res : (4*n+3)%9≠0) :
    ¬R370MidHeightRouterActive.Cut n := by
  rintro ⟨p,g,v,eq⟩
  have r : 7≤p.r := g.1
  let B := 3^(p.r+1)
  have d9 : 9 ∣ B := by
    refine ⟨3^(p.r-1),?_⟩
    dsimp [B]
    rw [show p.r+1=2+(p.r-1) by omega,Nat.pow_add]
  have tr : (B*p.u)%8=7 := by
    have H := g.2.2.2.2.2.2.1
    change (B*p.u-3)%8=4 at H
    omega
  have E : 4*n+3=B*(p.u+216*p.a)+4*(54*B*2^p.b)*v := by
    have H : (B*(p.u+216*p.a))%8=7 := by
      rw [Nat.mul_add,Nat.add_mod,
        show B*(216*p.a)=(B*p.a)*8*27 by
          rw [show (216:Nat)=8*27 by decide]; ac_rfl,
        show (B*p.a)*8*27=((B*p.a)*27)*8 by ac_rfl,
        Nat.mul_mod_left,Nat.add_zero,Nat.mod_mod]
      exact tr
    have Q := Nat.div_add_mod (B*(p.u+216*p.a)) 4
    have Q' := Nat.div_add_mod (B*(p.u+216*p.a)-3) 4
    have mod4 : (B*(p.u+216*p.a)-3)%4=0 := by omega
    change n=(B*(p.u+216*p.a)-3)/4+(54*B*2^p.b)*v at eq
    rw [mod4] at Q'
    rw [eq,Nat.mul_add,show 4*((54*B*2^p.b)*v)=4*(54*B*2^p.b)*v by ac_rfl]
    omega
  apply res
  apply Nat.mod_eq_zero_of_dvd
  rw [E]
  apply Nat.dvd_add
  · exact Nat.dvd_mul_right_of_dvd d9 _
  · have H : 4*(54*B*2^p.b)*v=B*(4*54*2^p.b*v) := by ac_rfl
    rw [H]
    exact Nat.dvd_mul_right_of_dvd d9 _

theorem pointMiddleA : ¬R370MidHeightRouterActive.Cut A := middleNo A (by decide)
theorem pointMiddleJ : ¬R370MidHeightRouterActive.Cut J := middleNo J (by decide)

def PointUpdated (i : Nat) : Prop := R370ReserveShiftedSeedActive.Updated i ∨ i=A

/-- The sealed active residual pays this singleton when the pointwise audit is supplied. -/
theorem pointRemaining
    (liveJ : LiveNow J) (retainJ : ¬R370ReserveShiftedSeedActive.Updated J) :
    R370ReserveShiftedSeedActive.Remaining ↔ Rest PointUpdated := by
  constructor
  · exact fun rem i live outside => rem i live (fun old => outside (.inl old))
  · intro ext i live outside
    by_cases atA : i=A
    · subst i
      exact point (ext J liveJ (fun H => H.elim retainJ (by decide)))
    · exact ext i live (fun H => H.elim outside atA)

theorem pointExactDelta (liveA : LiveNow A)
    (freshA : ¬R370ReserveShiftedSeedActive.Updated A) (i : Nat) :
    (LiveNow i ∧ ¬R370ReserveShiftedSeedActive.Updated i ∧ PointUpdated i) ↔ i=A := by
  constructor
  · rintro ⟨_,off,old|atA⟩
    · exact (off old).elim
    · exact atA
  · intro eq
    subst i
    exact ⟨liveA,freshA,.inr rfl⟩


private def sourcePoint : Prog := ⟨J,2^133*3^40⟩

theorem pointFromStrictGet
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j →
      P53Balance.newRank j < P53Balance.newRank A → Transfer j) : Transfer A := by
  apply point
  change Transfer (sourcePoint.at 0)
  exact NexoQ19Strict.payExactStrict
    (p:=sourcePoint) (w:=0) (a:=A)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) get

end R370Y58Terminal62
