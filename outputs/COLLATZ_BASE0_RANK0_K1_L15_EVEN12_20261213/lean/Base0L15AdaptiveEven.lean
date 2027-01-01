import Base0K1L15

namespace Base0L15AdaptiveEven
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)

def Join (b : Nat) : Prop := ∃ k, orbit (X b) k = orbit (Y b) k

theorem cuts (j k d : Nat) (phase : j%4=1) (pos : 0<d)
    (entry : 3*j+1=2^(k+2)*d) :
    orbit (X (4*j)) (k+4)=3*(3^(k+2)*d)-1 ∧
    orbit (Y (4*j)) (k+4)=3^(k+2)*d-1 := by
  let u := j/4
  have ju : j=1+4*u := by omega
  have xp0 : Path 14 1 7 0 0 "E" := by unfold Path; decide +kernel
  have yp0 : Path 128 4 8 0 0 "EEEE" := by unfold Path; decide +kernel
  have xp : Path (X (4*j)) 1 (6*j+1) 0 0 "E" := by
    rw [show X (4*j)=14+48*u by unfold X; omega, show 6*j+1=7+24*u by omega]
    exact liftAffine (da:=48) (db:=24) (z:=24) xp0 (by decide) (by decide) u
  have yp : Path (Y (4*j)) 4 (8+27*u) 0 0 "EEEE" := by
    rw [show Y (4*j)=128+432*u by unfold Y; omega]
    exact liftAffine (da:=432) (db:=27) (z:=27) yp0 (by decide) (by decide) u
  have eq2 : 3*j+1=4*(2^k*d) := by
    rw [entry, Nat.pow_add, show (2:Nat)^2=4 by decide]
    ac_rfl
  have ex : 6*j+1=2^(k+3)*d-1 := by
    rw [Nat.pow_add, show (2:Nat)^3=8 by decide,
      show 2^k*8*d=8*(2^k*d) by ac_rfl]
    omega
  have ey : 8+27*u=2^k*(9*d)-1 := by
    rw [show 2^k*(9*d)=9*(2^k*d) by ac_rfl]
    omega
  have rx := Base0Direct27.oddPrefix (k+3) d pos
  have ry := Base0Direct27.oddPrefix k (9*d) (by omega)
  constructor
  · rw [show k+4=1+(k+3) by omega, orbit_add, xp.1, ex, rx.1]
    rw [Nat.pow_add, Nat.pow_add, show (3:Nat)^3=3*3^2 by decide]
    congr 1
    ac_rfl
  · rw [show k+4=4+k by omega, orbit_add, yp.1, ey, ry.1, Nat.pow_add, show (3:Nat)^2=9 by decide]
    congr 1
    ac_rfl

theorem direct (j k d : Nat) (phase : j%4=1) (pos : 0<d)
    (entry : 3*j+1=2^(k+2)*d) (exit : (3^(k+2)*d)%4=3) :
    orbit (X (4*j)) (k+6)=orbit (Y (4*j)) (k+6) := by
  obtain ⟨px,py⟩ := cuts j k d phase pos entry
  let s := 3^(k+2)*d
  let u := s/4
  have eq : s=3+4*u := by change s%4=3 at exit; omega
  rw [show k+6=k+4+2 by omega, orbit_add (X (4*j)) (k+4) 2, orbit_add (Y (4*j)) (k+4) 2, px, py]
  change orbit (3*s-1) 2=orbit (s-1) 2
  rw [show 3*s-1=8+12*u by omega, show s-1=2+4*u by omega,
      (Base0K1L15.directEE u).1,(Base0K1L15.directEO u).1]

theorem reverseCuts (j k d c : Nat) (phase : j%4=1) (pos : 0<d)
    (entry : 3*j+1=2^(k+2)*d) (exit : 3^(k+2)*d=12*c+9) :
    orbit (X (4*j)) (k+6)=Y c ∧ orbit (Y (4*j)) (k+6)=X c := by
  obtain ⟨px,py⟩ := cuts j k d phase pos entry
  rw [show k+6=k+4+2 by omega, orbit_add (X (4*j)) (k+4) 2, orbit_add (Y (4*j)) (k+4) 2, px, py, exit]
  rw [show 3*(12*c+9)-1=26+36*c by omega, show 12*c+9-1=8+12*c by omega]
  exact ⟨(Base0K1L15.returnEO c).1,(Base0K1L15.returnEE c).1⟩

inductive Paid : Nat → Prop
  | direct (j k d : Nat) (phase : j%4=1) (pos : 0<d)
      (entry : 3*j+1=2^(k+2)*d) (exit : (3^(k+2)*d)%4=3) : Paid (4*j)
  | reverse (j k d c : Nat) (phase : j%4=1) (pos : 0<d)
      (entry : 3*j+1=2^(k+2)*d) (exit : 3^(k+2)*d=12*c+9)
      (rest : Paid c) : Paid (4*j)

theorem join {b : Nat} (paid : Paid b) : Join b := by
  induction paid with
  | direct j k d phase pos entry exit =>
    exact ⟨k+6,direct j k d phase pos entry exit⟩
  | reverse j k d c phase pos entry exit _ ih =>
    obtain ⟨clock,same⟩ := ih
    obtain ⟨px,py⟩ := reverseCuts j k d c phase pos entry exit
    exact ⟨k+6+clock, by rw [orbit_add (X (4*j)) (k+6) clock, orbit_add (Y (4*j)) (k+6) clock, px, py]; exact same.symm⟩

theorem originalJoin {q n d t h δ : Nat} (reserve : Base0K1L15.Reserve q n d t)
    (large : 1≤h) (entry : Base0K1L15.e t+1=2^h*δ) (odd : δ%2=1)
    (phase : Base0K1L15.R h δ%4=1) (paid : Paid (Base0K1L15.b h δ)) :
    Join (Base0K1L15.a q) := by
  obtain ⟨px,py⟩ := Base0K1L15.returnCuts reserve large entry odd phase
  obtain ⟨clock,same⟩ := join paid
  exact ⟨n+h+43+clock, by rwa [orbit_add (X (Base0K1L15.a q)) (n+h+43) clock,
    orbit_add (Y (Base0K1L15.a q)) (n+h+43) clock, px, py]⟩

theorem transferFamily {q n d t h δ : Nat} (reserve : Base0K1L15.Reserve q n d t)
    (large : 1≤h) (entry : Base0K1L15.e t+1=2^h*δ) (odd : δ%2=1)
    (phase : Base0K1L15.R h δ%4=1) (paid : Paid (Base0K1L15.b h δ)) :
    Transfer (Base0K1L15.a q) := by
  obtain ⟨clock,same⟩ := originalJoin reserve large entry odd phase paid
  intro hx
  have reached := (converges_shift (X (Base0K1L15.a q)) clock).mpr hx
  rw [same] at reached
  exact (converges_shift (Y (Base0K1L15.a q)) clock).mp reached

theorem shortDescent (j k d c : Nat) (phase : j%4=1) (bound : k≤4)
    (entry : 3*j+1=2^(k+2)*d) (exit : 3^(k+2)*d=12*c+9) :
    c<4*j := by
  have kk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases kk with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reducePow] at entry exit <;> omega

theorem expandingControl :
    orbit (X 1876) 11=Y 2004 ∧ orbit (Y 1876) 11=X 2004 := by
  exact reverseCuts 469 5 11 2004 (by decide) (by decide) (by decide) (by decide)

theorem directControl : Join 17006039759294001 := by
  apply originalJoin (q:=4920729097017) (n:=0) (d:=13684125945) (t:=36988858929)
    (h:=1) (δ:=(266+2187*36988858929+1)/2)
  · unfold Base0K1L15.Reserve Base0K1L15.M
    decide +kernel
  · decide
  · unfold Base0K1L15.e
    decide +kernel
  · decide +kernel
  · unfold Base0K1L15.R
    decide +kernel
  · exact Paid.direct 2527957327437 1 ((3*2527957327437+1)/8)
      (by decide) (by decide) (by decide) (by decide)

theorem reverseThenDirectControl : Join 2182955985547791921 := by
  apply originalJoin (q:=631642356929337) (n:=0) (d:=1756543267065) (t:=4748022005169)
    (h:=1) (δ:=5191962062652435)
  · unfold Base0K1L15.Reserve Base0K1L15.M
    decide +kernel
  · decide
  · unfold Base0K1L15.e
    decide +kernel
  · decide
  · unfold Base0K1L15.R
    decide +kernel
  · exact Paid.reverse 324497628915777 0 243373221686833 182529916265124
      (by decide) (by decide) (by decide) (by decide)
      (Paid.direct 45632479066281 0 34224359299711 (by decide) (by decide) (by decide) (by decide))

end Base0L15AdaptiveEven
