import CollatzResidualBase0Rank0K1L15Even12

namespace Base0K1Exit147

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def c (z : Nat) := 147+384*z
def terminal (z : Nat) := 281+729*z

theorem bridgeX (z : Nat) :
    Path (X (c z)) 7 (terminal z) 4 85 "OOEOOEE" := by
  have book : Path 443 7 281 4 85 "OOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (c z)=443+1152*z by unfold X c; omega,
      show terminal z=281+729*z by rfl]
  exact liftAffine (da:=1152) (db:=729) (z:=9)
    book (by decide) (by decide) z

theorem bridgeY (z : Nat) :
    Path (Y (c z)) 7 (terminal z) 2 67 "OEEEEEO" := by
  have book : Path 3989 7 281 2 67 "OEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (c z)=3989+10368*z by unfold Y c; omega,
      show terminal z=281+729*z by rfl]
  exact liftAffine (da:=10368) (db:=729) (z:=81)
    book (by decide) (by decide) z

inductive Exit147 : Nat → Prop
  | last (j k D z : Nat) (phase : j%4=1) (pos : 0<D)
      (entry : 3*j+1=2^(k+2)*D)
      (exit : 3^(k+2)*D=12*c z+9) : Exit147 (4*j)
  | reverse (j k D next : Nat) (phase : j%4=1) (pos : 0<D)
      (entry : 3*j+1=2^(k+2)*D)
      (exit : 3^(k+2)*D=12*next+9)
      (rest : Exit147 next) : Exit147 (4*j)

theorem phase16 {b : Nat} (ex : Exit147 b) : b%16=4 := by
  cases ex with
  | last j k D z phase _ _ _ => omega
  | reverse j k D next phase _ _ _ _ => omega

theorem join {b : Nat} (ex : Exit147 b) : Base0L15AdaptiveEven.Join b := by
  induction ex with
  | last j k D z phase pos entry exit =>
    obtain ⟨px,py⟩ := Base0L15AdaptiveEven.reverseCuts j k D (c z)
      phase pos entry exit
    refine ⟨k+13, ?_⟩
    rw [show k+13=(k+6)+7 by omega,
      orbit_add (X (4*j)) (k+6) 7,
      orbit_add (Y (4*j)) (k+6) 7,px,py,
      (bridgeY z).1,(bridgeX z).1]
  | reverse j k D next phase pos entry exit _ ih =>
    obtain ⟨clock,same⟩ := ih
    obtain ⟨px,py⟩ := Base0L15AdaptiveEven.reverseCuts j k D next
      phase pos entry exit
    exact ⟨k+6+clock, by
      rw [orbit_add (X (4*j)) (k+6) clock,
        orbit_add (Y (4*j)) (k+6) clock,px,py]
      exact same.symm⟩

theorem originalJoin {q n d t h δ : Nat} (reserve : Base0K1L15.Reserve q n d t)
    (large : 1≤h) (entry : Base0K1L15.e t+1=2^h*δ) (odd : δ%2=1)
    (phase : Base0K1L15.R h δ%4=1)
    (ex : Exit147 (Base0K1L15.b h δ)) :
    Base0L15AdaptiveEven.Join (Base0K1L15.a q) := by
  obtain ⟨px,py⟩ := Base0K1L15.returnCuts reserve large entry odd phase
  obtain ⟨clock,same⟩ := join ex
  exact ⟨n+h+43+clock, by
    rwa [orbit_add (X (Base0K1L15.a q)) (n+h+43) clock,
      orbit_add (Y (Base0K1L15.a q)) (n+h+43) clock,px,py]⟩

theorem transferFamily {q n d t h δ : Nat} (reserve : Base0K1L15.Reserve q n d t)
    (large : 1≤h) (entry : Base0K1L15.e t+1=2^h*δ) (odd : δ%2=1)
    (phase : Base0K1L15.R h δ%4=1)
    (ex : Exit147 (Base0K1L15.b h δ)) :
    Transfer (Base0K1L15.a q) := by
  obtain ⟨clock,same⟩ := originalJoin reserve large entry odd phase ex
  intro hx
  have reached := (converges_shift (X (Base0K1L15.a q)) clock).mpr hx
  rw [same] at reached
  exact (converges_shift (Y (Base0K1L15.a q)) clock).mp reached

private theorem powThreeOdd (k : Nat) : 3^k%2=1 := by
  rw [Nat.pow_mod]
  simp

theorem oddReverse {k D next : Nat}
    (exit : 3^(k+2)*D=12*next+9) : D%2=1 := by
  have product : (3^(k+2)*D)%2=1 := by rw [exit]; omega
  rw [Nat.mul_mod, powThreeOdd] at product
  omega

theorem oddDirect {k D : Nat}
    (exit : (3^(k+2)*D)%4=3) : D%2=1 := by
  have product : (3^(k+2)*D)%2=1 := by omega
  rw [Nat.mul_mod, powThreeOdd] at product
  omega

theorem uniqueInversion {j k D m E : Nat}
    (oddD : D%2=1) (oddE : E%2=1)
    (left : 3*j+1=2^(k+2)*D) (right : 3*j+1=2^(m+2)*E) :
    k=m ∧ D=E := by
  have equal : 2^(k+2)*D=2^(m+2)*E := by omega
  have clock := Base0K1L15.uniqueOddPow (k+2) (m+2) D E oddD oddE equal
  have sameK : k=m := by omega
  have sameD : D=E := by
    rw [sameK] at equal
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) equal
  exact ⟨sameK,sameD⟩

private theorem paidCases {b : Nat} (paid : Base0L15AdaptiveEven.Paid b) :
    (∃ j k D, b=4*j ∧ j%4=1 ∧ 0<D ∧
      3*j+1=2^(k+2)*D ∧ (3^(k+2)*D)%4=3) ∨
    (∃ j k D next, b=4*j ∧ j%4=1 ∧ 0<D ∧
      3*j+1=2^(k+2)*D ∧ 3^(k+2)*D=12*next+9 ∧
      Base0L15AdaptiveEven.Paid next) := by
  cases paid with
  | direct j k D phase pos entry exit =>
    exact Or.inl ⟨j,k,D,rfl,phase,pos,entry,exit⟩
  | reverse j k D next phase pos entry exit rest =>
    exact Or.inr ⟨j,k,D,next,rfl,phase,pos,entry,exit,rest⟩

theorem disjoint {b : Nat} (ex : Exit147 b) :
    ¬ Base0L15AdaptiveEven.Paid b := by
  induction ex with
  | last j k D z phase pos entry exit =>
    intro paid
    rcases paidCases paid with
      ⟨j',m,E,idx,_,_,entry',directExit⟩ |
      ⟨j',m,E,next,idx,_,_,entry',reverseExit,rest⟩
    · have jj : j=j' := by omega
      subst j'
      obtain ⟨hk,hD⟩ := uniqueInversion (oddReverse exit)
        (oddDirect directExit) entry entry'
      rw [←hk,←hD,exit] at directExit
      omega
    · have jj : j=j' := by omega
      subst j'
      obtain ⟨hk,hD⟩ := uniqueInversion (oddReverse exit)
        (oddReverse reverseExit) entry entry'
      rw [←hk,←hD] at reverseExit
      have same : next=c z := by omega
      have phasePaid := CollatzResidualBase0Rank0K1L15Adaptive.paid_phase rest
      rw [same] at phasePaid
      unfold c at phasePaid
      omega
  | reverse j k D next phase pos entry exit rest ih =>
    intro paid
    rcases paidCases paid with
      ⟨j',m,E,idx,_,_,entry',directExit⟩ |
      ⟨j',m,E,dest,idx,_,_,entry',reverseExit,paidDest⟩
    · have jj : j=j' := by omega
      subst j'
      obtain ⟨hk,hD⟩ := uniqueInversion (oddReverse exit)
        (oddDirect directExit) entry entry'
      rw [←hk,←hD,exit] at directExit
      omega
    · have jj : j=j' := by omega
      subst j'
      obtain ⟨hk,hD⟩ := uniqueInversion (oddReverse exit)
        (oddReverse reverseExit) entry entry'
      rw [←hk,←hD] at reverseExit
      have same : dest=next := by omega
      rw [same] at paidDest
      exact ih paidDest

private theorem controlReserve :
    Base0K1L15.Reserve 5427712077288249 0 15094002168057 40799823029553 := by
  unfold Base0K1L15.Reserve Base0K1L15.M
  decide +kernel

private theorem controlExit : Exit147 11153651620704084 := by
  exact Exit147.last 2788412905176021 5 65353427465063
    31017349363301 (by decide) (by decide) (by decide) (by decide)

theorem controlOriginalJoin :
    Base0L15AdaptiveEven.Join 18758172939108191793 := by
  have hit : Exit147 (Base0K1L15.b 1 44614606482816339) := by
    have hb : Base0K1L15.b 1 44614606482816339=11153651620704084 := by
      unfold Base0K1L15.b Base0K1L15.R
      decide +kernel
    rw [hb]
    exact controlExit
  have joined := originalJoin controlReserve (show 1≤(1:Nat) by decide)
    (show Base0K1L15.e 40799823029553+1=2^1*44614606482816339 by
      unfold Base0K1L15.e; decide +kernel)
    (show 44614606482816339%2=1 by decide)
    (show Base0K1L15.R 1 44614606482816339%4=1 by
      unfold Base0K1L15.R; decide +kernel) hit
  have ha : Base0K1L15.a 5427712077288249=18758172939108191793 := by
    unfold Base0K1L15.a Base0K1Direct17.a
    decide +kernel
  rw [ha] at joined
  exact joined

theorem controlTransfer : Transfer 18758172939108191793 := by
  obtain ⟨clock,same⟩ := controlOriginalJoin
  intro hx
  have reached := (converges_shift (X 18758172939108191793) clock).mpr hx
  rw [same] at reached
  exact (converges_shift (Y 18758172939108191793) clock).mp reached

theorem controlTerminal :
    orbit (X 18758172939108191793) 62=22611647685846710 ∧
    orbit (Y 18758172939108191793) 62=22611647685846710 := by
  have hr := Base0K1L15.returnCuts controlReserve
    (show 1≤(1:Nat) by decide)
    (show Base0K1L15.e 40799823029553+1=2^1*44614606482816339 by
      unfold Base0K1L15.e; decide +kernel)
    (show 44614606482816339%2=1 by decide)
    (show Base0K1L15.R 1 44614606482816339%4=1 by
      unfold Base0K1L15.R; decide +kernel)
  have ha : Base0K1L15.a 5427712077288249=18758172939108191793 := by
    unfold Base0K1L15.a Base0K1Direct17.a
    decide +kernel
  have hb : Base0K1L15.b 1 44614606482816339=11153651620704084 := by
    unfold Base0K1L15.b Base0K1L15.R
    decide +kernel
  rw [ha,hb] at hr
  have hv := Base0L15AdaptiveEven.reverseCuts
    2788412905176021 5 65353427465063 (c 31017349363301)
    (by decide) (by decide) (by decide) (by decide)
  have hfour : 4*2788412905176021=11153651620704084 := by decide
  rw [hfour] at hv
  have ht : terminal 31017349363301=22611647685846710 := by
    unfold terminal
    decide +kernel
  constructor
  · rw [show (62:Nat)=44+(11+7) by decide,
      orbit_add (X 18758172939108191793) 44 (11+7),hr.1,
      orbit_add (X 11153651620704084) 11 7,hv.1,
      (bridgeY 31017349363301).1,ht]
  · rw [show (62:Nat)=44+(11+7) by decide,
      orbit_add (Y 18758172939108191793) 44 (11+7),hr.2,
      orbit_add (Y 11153651620704084) 11 7,hv.2,
      (bridgeX 31017349363301).1,ht]

theorem controlXBook : Path (X 18758172939108191793) 62
    22611647685846710 32 8995351880607069419
    "OEEEEEOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEOEEEOOOOOOOOEOOEEEEEO" := by
  unfold Path
  decide +kernel

theorem controlYBook : Path (Y 18758172939108191793) 62
    22611647685846710 30 8994940098342880121
    "OOOOOOEEOEEOOEEOEEOEEEEEEEOEOEEOEOEOOOEEOOEOEEEEOOOOOEEOOEOOEE" := by
  unfold Path
  decide +kernel

end Base0K1Exit147
