import Shadow1175InverseNineV2

namespace Nine1175H8
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def k (t : Nat) : Nat := 11845827+33554432*t
def b (t : Nat) : Nat := 366255712664257356037+1037454119172857924352*t
def r (t : Nat) : Nat := 1+65536*b t
def q (t : Nat) : Nat := Shadow1175InverseNineV2.q (k t)

theorem oddQ (t : Nat) : q t%2=1 := by dsimp [q,k,Shadow1175InverseNineV2.q]; omega
theorem equation (t : Nat) : 3*q t+1=2*r t := by
  dsimp [q,r,b,k,Shadow1175InverseNineV2.q]
  omega
theorem cofactor (t : Nat) : b t%256=5 := by dsimp [b]; omega

theorem hit8 (t : Nat) : Shadow1175Inverse1607.Hit (1+3^8*b t) := by
  have H := meet_sound
    ⟨7209011192370577538876272,20420209427679362525020416⟩ 8
    ⟨2403003730790192512958758,6806736475893120841673472⟩ 8
    (by decide +kernel) t
  have eL : (⟨7209011192370577538876272,20420209427679362525020416⟩ : Prog).at t =
      3*(1+3^8*b t)-2 := by
    rw [show (3:Nat)^8=6561 by decide]
    dsimp [Prog.at,b]
    omega
  have eR : (⟨2403003730790192512958758,6806736475893120841673472⟩ : Prog).at t =
      1+3^8*b t := by
    rw [show (3:Nat)^8=6561 by decide]
    dsimp [Prog.at,b]
    omega
  rw [eL,eR] at H
  unfold Shadow1175Inverse1607.Hit
  change orbit (3*(1+3^8*b t)-2) (8+8) = orbit (1+3^8*b t) (8+8)
  rw [orbit_add,orbit_add]
  exact congrArg (fun x => orbit x 8) H

theorem normalize (t : Nat) : Converges (3*r t-2) → Converges (r t) := by
  have H := Shadow1175Inverse1607.inverseNormalize 8 (b t) (hit8 t)
  have eL : 1+3*(4^8*b t)=3*r t-2 := by
    rw [show (4:Nat)^8=65536 by decide]
    dsimp [r]
    omega
  have eR : 1+4^8*b t=r t := by
    rw [show (4:Nat)^8=65536 by decide]
    rfl
  rwa [eL,eR] at H

theorem oddTerminal (qv rv : Nat) (odd : qv%2=1) (eq : 3*qv+1=2*rv)
    (terminal : Converges (3*rv-2) → Converges rv) :
    Converges (9*qv-1) → Converges qv := by
  let n := qv/2
  have qe : qv=1+2*n := by dsimp [n]; omega
  have re : rv=2+3*n := by omega
  have L := shift_meet ⟨8,18⟩ 1 ⟨4,9⟩ 0 (by decide +kernel) n
  have R := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) n
  dsimp [Prog.at] at L R
  rw [show 8+18*n=9*qv-1 by omega,
      show 4+9*n=3*rv-2 by omega] at L
  rw [show 2+3*n=rv by omega,
      show 1+2*n=qv by omega] at R
  exact fun H => R (terminal (L H))

theorem transferH8 (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index
      (Shadow1175InverseNineV2.w (k t))) := by
  apply Shadow1175InverseNineV2.transferOfTerminal (k t)
  exact oddTerminal (q t) (r t) (oddQ t) (equation t) (normalize t)

def nineN (t : Nat) : Nat :=
  4806007461580385025917516+13613472951786241683346944*t
def fourN (t : Nat) : Nat :=
  8544013265031795601631138+24201729692064429659283456*t

-- Both forms are obtained after the first even step and 15 further steps.
theorem prefixNine (t : Nat) :
    orbit (9*q t-1) 16=3*nineN t-4 ∧
    orbit (q t) 16=nineN t := by
  have L := meet_sound
    ⟨144017606310988620511444994,407943558924674501581996032⟩ 16
    ⟨14418022384741155077752544,40840418855358725050040832⟩ 0
    (by decide +kernel) t
  have R := meet_sound
    ⟨16001956256776513390160555,45327062102741611286888448⟩ 16
    ⟨4806007461580385025917516,13613472951786241683346944⟩ 0
    (by decide +kernel) t
  change orbit (144017606310988620511444994+407943558924674501581996032*t) 16 =
    14418022384741155077752544+40840418855358725050040832*t at L
  change orbit (16001956256776513390160555+45327062102741611286888448*t) 16 =
    4806007461580385025917516+13613472951786241683346944*t at R
  have eL : 9*q t-1=144017606310988620511444994+407943558924674501581996032*t := by
    dsimp [q,k,Shadow1175InverseNineV2.q]
    omega
  have eR : q t=16001956256776513390160555+45327062102741611286888448*t := by
    dsimp [q,k,Shadow1175InverseNineV2.q]
    omega
  rw [eL,eR]
  dsimp [nineN]
  constructor <;> omega

-- The earlier difference-four pair spends four steps before (9q-1,q),
-- so its clock 16 is only 11 steps beyond the first step of that pair.
theorem prefixFour (t : Nat) :
    orbit (27*Shadow1175DifferenceFourSelectorV2.param
      (Shadow1175InverseNineV2.w (k t))+22) 16=3*fourN t-4 ∧
    orbit (27*Shadow1175DifferenceFourSelectorV2.param
      (Shadow1175InverseNineV2.w (k t))+26) 16=fourN t := by
  have L := meet_sound
    ⟨256031300108424214242568876,725232993643865780590215168⟩ 16
    ⟨25632039795095386804893410,72605189076193288977850368⟩ 0
    (by decide +kernel) t
  have R := meet_sound
    ⟨256031300108424214242568880,725232993643865780590215168⟩ 16
    ⟨8544013265031795601631138,24201729692064429659283456⟩ 0
    (by decide +kernel) t
  change orbit (256031300108424214242568876+725232993643865780590215168*t) 16 =
    25632039795095386804893410+72605189076193288977850368*t at L
  change orbit (256031300108424214242568880+725232993643865780590215168*t) 16 =
    8544013265031795601631138+24201729692064429659283456*t at R
  have eL : 27*Shadow1175DifferenceFourSelectorV2.param
      (Shadow1175InverseNineV2.w (k t))+22 =
      256031300108424214242568876+725232993643865780590215168*t := by
    dsimp [Shadow1175DifferenceFourSelectorV2.param,Shadow1175InverseNineV2.w,k]
    omega
  have eR : 27*Shadow1175DifferenceFourSelectorV2.param
      (Shadow1175InverseNineV2.w (k t))+26 =
      256031300108424214242568880+725232993643865780590215168*t := by
    dsimp [Shadow1175DifferenceFourSelectorV2.param,Shadow1175InverseNineV2.w,k]
    omega
  rw [eL,eR]
  dsimp [fourN]
  constructor <;> omega

theorem outsideFour16 (t : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Shadow1175InverseNineV2.w (k t)) := by
  intro old
  have H := Shadow1175DifferenceFourSelectorV2.cutMeet _ old
  obtain ⟨L,R⟩ := prefixFour t
  rw [L,R] at H
  dsimp [fourN] at H
  omega

theorem outsideNine16 (t : Nat) : ¬Shadow1175InverseNineV2.Guard (k t) := by
  intro old
  have modEq : k t%65536=k 0%65536 := by dsimp [k]; omega
  have same : Shadow1175InverseNineV2.Guard (k t) =
      Shadow1175InverseNineV2.Guard (k 0) := by
    unfold Shadow1175InverseNineV2.Guard
    rw [modEq]
  have no : ¬Shadow1175InverseNineV2.Guard (k 0) := by
    unfold Shadow1175InverseNineV2.Guard
    decide +kernel
  exact no (same ▸ old)

theorem cylinder (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index
      (Shadow1175InverseNineV2.w (k t))) ∧
    ¬Shadow1175InverseNineV2.Guard (k t) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard
      (Shadow1175InverseNineV2.w (k t)) :=
  ⟨transferH8 t, outsideNine16 t, outsideFour16 t⟩

end Nine1175H8
