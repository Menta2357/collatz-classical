import CollatzResidualBase0Rank0Phase117
import Base0Direct27

/-! Twelve exact affine A11 prefixes, followed by the favorable physical
    suffix. This leaf neither changes Remaining0 nor asserts guard coverage. -/
namespace A11Favorable

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open Base0Direct27 (Book oddCost)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def a (r q : Nat) : Nat := r+2048*q

private theorem fromPath {x j z s B : Nat} {w : String}
    (p : Path x j z s B w) : Book x j z s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

private theorem composeBook {x y z j k s t B D : Nat}
    (p : Book x j y s B) (q : Book y k z t D) :
    Book x (j+k) z (s+t) (3^t*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy], by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩

theorem meetFromBooks {a0 s ox bx oy by0 h u : Nat}
    (left : Book (X a0) 11 (3*s+2) ox bx)
    (right : Book (Y a0) 11 s oy by0)
    (entry : s+1=2^h*u) (odd : u%2=1)
    (phase : (3^h*u)%4=3) :
    let z := (3*(3^h*u)-1)/4
    Book (X a0) (13+h) z (ox+h)
      (3^h*bx+2048*oddCost h) ∧
    Book (Y a0) (13+h) z (oy+h+1)
      (3^(h+1)*by0+2048*(3*oddCost h+2^(h+1))) := by
  dsimp only
  obtain ⟨suffixX,suffixY⟩ := Base0Direct27.suffixBooks entry odd phase
  have fullX := composeBook left suffixX
  have fullY := composeBook right suffixY
  constructor
  · simpa only [show 11+(h+2)=13+h by omega,
      show (2:Nat)^11=2048 by decide] using fullX
  · simpa only [show 11+(h+2)=13+h by omega,
      show oy+(h+1)=oy+h+1 by omega,
      show (2:Nat)^11=2048 by decide] using fullY

theorem bookConv {x y j o B : Nat} (book : Book x j y o B) :
    Converges x ↔ Converges y := by
  have shift := converges_shift x j
  rw [book.1] at shift
  exact shift.symm

theorem x443 (q : Nat) :
    Path (X (a 443 q)) 11 (3*(158+729*q)+2) 6 4549 "OOEEOEEOEOO" := by
  have p : Path 1331 11 476 6 4549 "OOEEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 443 q)=1331+6144*q by unfold X a; omega,
      show 3*(158+729*q)+2=476+2187*q by omega]
  exact liftAffine (da:=6144) (db:=2187) (z:=3) p
    (by decide) (by decide) q

theorem y443 (q : Nat) :
    Path (Y (a 443 q)) 11 (158+729*q) 3 97 "OEEOEEOEEEE" := by
  have p : Path 11981 11 158 3 97 "OEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 443 q)=11981+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=729) (z:=27) p
    (by decide) (by decide) q

theorem x797 (q : Nat) :
    Path (X (a 797 q)) 11 (3*(284+729*q)+2) 6 4495 "OEOOEEEOEOO" := by
  have p : Path 2393 11 854 6 4495 "OEOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 797 q)=2393+6144*q by unfold X a; omega,
      show 3*(284+729*q)+2=854+2187*q by omega]
  exact liftAffine (da:=6144) (db:=2187) (z:=3) p
    (by decide) (by decide) q

theorem y797 (q : Nat) :
    Path (Y (a 797 q)) 11 (284+729*q) 3 79 "OOEEEEOEEEE" := by
  have p : Path 21539 11 284 3 79 "OOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 797 q)=21539+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=729) (z:=27) p
    (by decide) (by decide) q

theorem x855 (q : Nat) :
    Path (X (a 855 q)) 11 (3*(914+2187*q)+2) 7 5683 "OOOEOEEOEOO" := by
  have p : Path 2567 11 2744 7 5683 "OOOEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 855 q)=2567+6144*q by unfold X a; omega,
      show 3*(914+2187*q)+2=2744+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y855 (q : Nat) :
    Path (Y (a 855 q)) 11 (914+2187*q) 4 367 "OEOEOEEEOEE" := by
  have p : Path 23105 11 914 4 367 "OEOEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 855 q)=23105+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x973 (q : Nat) :
    Path (X (a 973 q)) 11 (3*(1040+2187*q)+2) 7 5629 "OEOOOOEEEOO" := by
  have p : Path 2921 11 3122 7 5629 "OEOOOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 973 q)=2921+6144*q by unfold X a; omega,
      show 3*(1040+2187*q)+2=3122+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y973 (q : Nat) :
    Path (Y (a 973 q)) 11 (1040+2187*q) 4 349 "OOEEOEEEOEE" := by
  have p : Path 26291 11 1040 4 349 "OOEEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 973 q)=26291+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x1087 (q : Nat) :
    Path (X (a 1087 q)) 11 (3*(3485+6561*q)+2) 8 7393 "OOOOOOEOEEO" := by
  have p : Path 3263 11 10457 8 7393 "OOOOOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1087 q)=3263+6144*q by unfold X a; omega,
      show 3*(3485+6561*q)+2=10457+19683*q by omega]
  exact liftAffine (da:=6144) (db:=19683) (z:=3) p
    (by decide) (by decide) q

theorem y1087 (q : Nat) :
    Path (Y (a 1087 q)) 11 (3485+6561*q) 5 613 "OEOOEOEEOEE" := by
  have p : Path 29369 11 3485 5 613 "OEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1087 q)=29369+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=6561) (z:=27) p
    (by decide) (by decide) q

theorem x1251 (q : Nat) :
    Path (X (a 1251 q)) 11 (3*(1337+2187*q)+2) 7 6439 "OOEOEOEOEOO" := by
  have p : Path 3755 11 4013 7 6439 "OOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1251 q)=3755+6144*q by unfold X a; omega,
      show 3*(1337+2187*q)+2=4013+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y1251 (q : Nat) :
    Path (Y (a 1251 q)) 11 (1337+2187*q) 4 619 "OEEEOEOEOEE" := by
  have p : Path 33797 11 1337 4 619 "OEEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1251 q)=33797+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x1387 (q : Nat) :
    Path (X (a 1387 q)) 11 (3*(494+729*q)+2) 6 4405 "OOEEEOOEEOO" := by
  have p : Path 4163 11 1484 6 4405 "OOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1387 q)=4163+6144*q by unfold X a; omega,
      show 3*(494+729*q)+2=1484+2187*q by omega]
  exact liftAffine (da:=6144) (db:=2187) (z:=3) p
    (by decide) (by decide) q

theorem y1387 (q : Nat) :
    Path (Y (a 1387 q)) 11 (494+729*q) 3 49 "OEEOOEEEEEE" := by
  have p : Path 37469 11 494 3 49 "OEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1387 q)=37469+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=729) (z:=27) p
    (by decide) (by decide) q

theorem x1431 (q : Nat) :
    Path (X (a 1431 q)) 11 (3*(1529+2187*q)+2) 7 5107 "OOOEOEOEEOO" := by
  have p : Path 4295 11 4589 7 5107 "OOOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1431 q)=4295+6144*q by unfold X a; omega,
      show 3*(1529+2187*q)+2=4589+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y1431 (q : Nat) :
    Path (Y (a 1431 q)) 11 (1529+2187*q) 4 175 "OEOEOEOEEEE" := by
  have p : Path 38657 11 1529 4 175 "OEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1431 q)=38657+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x1563 (q : Nat) :
    Path (X (a 1563 q)) 11 (3*(1670+2187*q)+2) 7 5359 "OOEEOOOOEEO" := by
  have p : Path 4691 11 5012 7 5359 "OOEEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1563 q)=4691+6144*q by unfold X a; omega,
      show 3*(1670+2187*q)+2=5012+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y1563 (q : Nat) :
    Path (Y (a 1563 q)) 11 (1670+2187*q) 4 259 "OEEOEOOEEEE" := by
  have p : Path 42221 11 1670 4 259 "OEEOEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1563 q)=42221+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x1917 (q : Nat) :
    Path (X (a 1917 q)) 11 (3*(2048+2187*q)+2) 7 5197 "OEOOEOOOEEO" := by
  have p : Path 5753 11 6146 7 5197 "OEOOEOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1917 q)=5753+6144*q by unfold X a; omega,
      show 3*(2048+2187*q)+2=6146+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y1917 (q : Nat) :
    Path (Y (a 1917 q)) 11 (2048+2187*q) 4 205 "OOEEEOOEEEE" := by
  have p : Path 51779 11 2048 4 205 "OOEEEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1917 q)=51779+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x1959 (q : Nat) :
    Path (X (a 1959 q)) 11 (3*(2093+2187*q)+2) 7 6115 "OOOEEOEOEOO" := by
  have p : Path 5879 11 6281 7 6115 "OOOEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (a 1959 q)=5879+6144*q by unfold X a; omega,
      show 3*(2093+2187*q)+2=6281+6561*q by omega]
  exact liftAffine (da:=6144) (db:=6561) (z:=3) p
    (by decide) (by decide) q

theorem y1959 (q : Nat) :
    Path (Y (a 1959 q)) 11 (2093+2187*q) 4 511 "OEOEEEOEOEE" := by
  have p : Path 52913 11 2093 4 511 "OEOEEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 1959 q)=52913+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=2187) (z:=27) p
    (by decide) (by decide) q

theorem x2015 (q : Nat) :
    Path (X (a 2015 q)) 11 (3*(6458+6561*q)+2) 8 7681 "OOOOOEOOEEO" := by
  have p : Path 6047 11 19376 8 7681 "OOOOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a 2015 q)=6047+6144*q by unfold X a; omega,
      show 3*(6458+6561*q)+2=19376+19683*q by omega]
  exact liftAffine (da:=6144) (db:=19683) (z:=3) p
    (by decide) (by decide) q

theorem y2015 (q : Nat) :
    Path (Y (a 2015 q)) 11 (6458+6561*q) 5 709 "OEOOEEOEOEE" := by
  have p : Path 54425 11 6458 5 709 "OEOOEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a 2015 q)=54425+55296*q by unfold Y a; omega]
  exact liftAffine (da:=55296) (db:=6561) (z:=27) p
    (by decide) (by decide) q

inductive Bank : Nat → Nat → Prop where
  | r443 (q : Nat) : Bank (a 443 q) (158+729*q)
  | r797 (q : Nat) : Bank (a 797 q) (284+729*q)
  | r855 (q : Nat) : Bank (a 855 q) (914+2187*q)
  | r973 (q : Nat) : Bank (a 973 q) (1040+2187*q)
  | r1087 (q : Nat) : Bank (a 1087 q) (3485+6561*q)
  | r1251 (q : Nat) : Bank (a 1251 q) (1337+2187*q)
  | r1387 (q : Nat) : Bank (a 1387 q) (494+729*q)
  | r1431 (q : Nat) : Bank (a 1431 q) (1529+2187*q)
  | r1563 (q : Nat) : Bank (a 1563 q) (1670+2187*q)
  | r1917 (q : Nat) : Bank (a 1917 q) (2048+2187*q)
  | r1959 (q : Nat) : Bank (a 1959 q) (2093+2187*q)
  | r2015 (q : Nat) : Bank (a 2015 q) (6458+6561*q)

theorem bankPrefix {a0 s : Nat} (row : Bank a0 s) :
    ∃ ox bx oy by0 wx wy,
      Path (X a0) 11 (3*s+2) ox bx wx ∧
      Path (Y a0) 11 s oy by0 wy := by
  cases row with
  | r443 q =>
      exact ⟨6,4549,3,97,"OOEEOEEOEOO","OEEOEEOEEEE",x443 q,y443 q⟩
  | r797 q =>
      exact ⟨6,4495,3,79,"OEOOEEEOEOO","OOEEEEOEEEE",x797 q,y797 q⟩
  | r855 q =>
      exact ⟨7,5683,4,367,"OOOEOEEOEOO","OEOEOEEEOEE",x855 q,y855 q⟩
  | r973 q =>
      exact ⟨7,5629,4,349,"OEOOOOEEEOO","OOEEOEEEOEE",x973 q,y973 q⟩
  | r1087 q =>
      exact ⟨8,7393,5,613,"OOOOOOEOEEO","OEOOEOEEOEE",x1087 q,y1087 q⟩
  | r1251 q =>
      exact ⟨7,6439,4,619,"OOEOEOEOEOO","OEEEOEOEOEE",x1251 q,y1251 q⟩
  | r1387 q =>
      exact ⟨6,4405,3,49,"OOEEEOOEEOO","OEEOOEEEEEE",x1387 q,y1387 q⟩
  | r1431 q =>
      exact ⟨7,5107,4,175,"OOOEOEOEEOO","OEOEOEOEEEE",x1431 q,y1431 q⟩
  | r1563 q =>
      exact ⟨7,5359,4,259,"OOEEOOOOEEO","OEEOEOOEEEE",x1563 q,y1563 q⟩
  | r1917 q =>
      exact ⟨7,5197,4,205,"OEOOEOOOEEO","OOEEEOOEEEE",x1917 q,y1917 q⟩
  | r1959 q =>
      exact ⟨7,6115,4,511,"OOOEEOEOEOO","OEOEEEOEOEE",x1959 q,y1959 q⟩
  | r2015 q =>
      exact ⟨8,7681,5,709,"OOOOOEOOEEO","OEOOEEOEOEE",x2015 q,y2015 q⟩

/-- Both complete physical books at the same terminal for every bank row
    satisfying the favorable phase, including h=0. -/
theorem bankBooks {a0 s h u : Nat} (row : Bank a0 s)
    (entry : s+1=2^h*u) (odd : u%2=1)
    (phase : (3^h*u)%4=3) :
    let z := (3*(3^h*u)-1)/4
    ∃ ox bx oy by0,
      Book (X a0) (13+h) z ox bx ∧
      Book (Y a0) (13+h) z oy by0 := by
  dsimp only
  obtain ⟨ox,bx,oy,by0,wx,wy,left,right⟩ := bankPrefix row
  obtain ⟨fullX,fullY⟩ := meetFromBooks
    (fromPath left) (fromPath right) entry odd phase
  exact ⟨ox+h,3^h*bx+2048*oddCost h,
    oy+h+1,3^(h+1)*by0+2048*(3*oddCost h+2^(h+1)),fullX,fullY⟩

/-- Conditional transfer uses the meeting itself, without an auxiliary or
    an old residual hypothesis. -/
theorem bankTransfer {a0 s h u : Nat} (row : Bank a0 s)
    (entry : s+1=2^h*u) (odd : u%2=1)
    (phase : (3^h*u)%4=3) : Transfer a0 := by
  obtain ⟨_,_,_,_,left,right⟩ := bankBooks row entry odd phase
  intro hx
  exact (bookConv right).mpr ((bookConv left).mp hx)

/-- The first control of the 973 row is genuinely outside the guard. -/
theorem negative973 :
    ¬∃ h u : Nat, 1040+1=2^h*u ∧ u%2=1 ∧ (3^h*u)%4=3 := by
  rintro ⟨h,u,entry,odd,phase⟩
  cases h with
  | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at entry phase
      omega
  | succ h =>
      have even : 2^(h+1)*u=2*(2^h*u) := by rw [Nat.pow_succ]; ac_rfl
      rw [even] at entry
      omega

end A11Favorable
