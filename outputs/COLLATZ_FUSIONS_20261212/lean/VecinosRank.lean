import NexoRegionOddRun

namespace VecinosRank

open CollatzCharacterBridge.CoberturaInverted
open CollatzCharacterBridge.NexoRegionOddRun (oddRun_endpoint)
open TerrasClock

def index (k d : Nat) : Nat := 16384*(2^k*d)-2
def firstAux (k d : Nat) : Nat := 32768*(3*(3^k*d))-6
def secondAux (k d : Nat) : Nat := 17496*(2^k*d)-2

private theorem afterEvenPair (n m : Nat) (entry : n=4*m) : orbit n 2=m := by
  rw [entry]
  have first := shortcut_even (x:=4*m) (by omega)
  have cut : shortcut (4*m)=2*m := by omega
  have second := shortcut_even (x:=2*m) (by omega)
  change shortcut (shortcut (4*m))=m
  rw [cut]
  omega

private theorem afterEvenPairAndOdds {n r m : Nat}
    (positive : 0<2^r*m) (entry : n+4=4*(2^r*m)) :
    orbit n (2+r)+1=3^r*m := by
  have cut : n=4*(2^r*m-1) := by omega
  have phase : (2^r*m-1)+1=2^r*m := by omega
  rw [orbit_add,afterEvenPair _ _ cut]
  exact oddRun_endpoint phase

-- Fixed words use the existing cylinder theorem, so every parity decision
-- is inherited from the base word. Counts and additive terms stay separate.
theorem firstAuxBooks (z : Nat) (positive : 0<z) :
    orbit (X (32768*z-6)) 15+1=531441*z ∧
    oddCount (X (32768*z-6)) 15=11 ∧
    additive (X (32768*z-6)) 15=2801584 ∧
    orbit (Y (32768*z-6)) 15+1=6561*z ∧
    oddCount (Y (32768*z-6)) 15=5 ∧
    additive (Y (32768*z-6)) 15=1738 := by
  let t := z-1
  have ht : z=t+1 := by dsimp [t]; omega
  have hx : X (32768*z-6)=98288+2^15*(3*t) := by
    rw [ht]; unfold X; simp only [Nat.reducePow]; omega
  have hy : Y (32768*z-6)=884594+2^15*(27*t) := by
    rw [ht]; unfold Y; simp only [Nat.reducePow]; omega
  obtain ⟨ox,cx,bx⟩ := cylinder 98288 15 (3*t)
  obtain ⟨oy,cy,byy⟩ := cylinder 884594 15 (27*t)
  have xb : orbit 98288 15=531440 ∧ oddCount 98288 15=11 ∧ additive 98288 15=2801584 := by decide
  have yb : orbit 884594 15=6560 ∧ oddCount 884594 15=5 ∧ additive 884594 15=1738 := by decide
  rw [xb.1,xb.2.1,show (3:Nat)^11=177147 by decide] at ox
  rw [yb.1,yb.2.1,show (3:Nat)^5=243 by decide] at oy
  rw [hx,hy,ox,oy,cx,bx,cy,byy,xb.2.1,xb.2.2,yb.2.1,yb.2.2]
  omega

theorem originalYBook (k d : Nat) (positive : 0<d) :
    orbit (Y (index k d)) 11=Y (secondAux k d) ∧
    oddCount (Y (index k d)) 11=7 ∧
    additive (Y (index k d)) 11=4726 := by
  let q := 2^k*d
  have hp : 0<q := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have input : Y (index k d)=442334+2^11*(216*(q-1)) := by
    change 27*(16384*q-2)+20=_
    simp only [Nat.reducePow]; omega
  have target : Y (secondAux k d)=472392*q-34 := by
    change 27*(17496*q-2)+20=_
    omega
  obtain ⟨e,c,b⟩ := cylinder 442334 11 (216*(q-1))
  have base : orbit 442334 11=472358 ∧ oddCount 442334 11=7 ∧ additive 442334 11=4726 := by decide
  rw [base.1,base.2.1,show (3:Nat)^7=2187 by decide] at e
  rw [input,target,e,c,b,base.2.1,base.2.2]
  omega

theorem physicalMeetings (k d : Nat) (positive : 0<d) :
    orbit (X (index k d)) (14+k)=orbit (X (firstAux k d)) 15 ∧
    orbit (Y (firstAux k d)) 15=orbit (X (secondAux k d)) (3+k) ∧
    orbit (Y (index k d)) 11=Y (secondAux k d) := by
  let z := 3*(3^k*d)
  have zp : 0<z := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) positive)
  have qpos : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have scaleX : 2^(12+k)*(3*d)=12288*(2^k*d) := by
    rw [Nat.pow_add, show (2:Nat)^12=4096 by decide, show (12288:Nat)=4096*3 by decide]
    ac_rfl
  have scaleW : 2^(1+k)*(6561*d)=13122*(2^k*d) := by
    rw [Nat.pow_add, Nat.pow_one, show (13122:Nat)=2*6561 by decide]
    ac_rfl
  have inputX : X (index k d)+4=4*(2^(12+k)*(3*d)) := by
    rw [scaleX]
    unfold X index
    omega
  have inputW : X (secondAux k d)+4=4*(2^(1+k)*(6561*d)) := by
    rw [scaleW]
    unfold X secondAux
    omega
  have endX := afterEvenPairAndOdds (by rw [scaleX]; omega) inputX
  have endW := afterEvenPairAndOdds (by rw [scaleW]; omega) inputW
  have scaleEndX : 3^(12+k)*(3*d)=531441*z := by
    dsimp [z]
    rw [Nat.pow_add,show (3:Nat)^12=531441 by decide]
    ac_rfl
  have scaleEndW : 3^(1+k)*(6561*d)=6561*z := by
    dsimp [z]
    rw [Nat.pow_add,Nat.pow_one]
    ac_rfl
  rw [show 2+(12+k)=14+k by omega,scaleEndX] at endX
  rw [show 2+(1+k)=3+k by omega,scaleEndW] at endW
  obtain ⟨xv,_,_,yv,_,_⟩ := firstAuxBooks z zp
  change orbit (X (firstAux k d)) 15+1=531441*z at xv
  change orbit (Y (firstAux k d)) 15+1=6561*z at yv
  exact ⟨by omega,by omega,(originalYBook k d positive).1⟩

theorem transferOfAuxiliaries (k d : Nat) (positive : 0<d)
    (first : Transfer (firstAux k d)) (second : Transfer (secondAux k d)) :
    Transfer (index k d) := by
  intro source
  obtain ⟨left,middle,right⟩ := physicalMeetings k d positive
  have cLeft := (converges_shift (X (index k d)) (14+k)).mpr source
  rw [left] at cLeft
  have cFirst := first ((converges_shift (X (firstAux k d)) 15).mp cLeft)
  have cMiddle := (converges_shift (Y (firstAux k d)) 15).mpr cFirst
  rw [middle] at cMiddle
  have cSecond := second ((converges_shift (X (secondAux k d)) (3+k)).mp cMiddle)
  apply (converges_shift (Y (index k d)) 11).mp
  rwa [right]

theorem auxiliaryRanks (k d : Nat) (odd : d%2=1) :
    ∃ a b, a%2=1 ∧ b%2=1 ∧ firstAux k d+2=2^2*a ∧
      secondAux k d+2=2^(3+k)*b := by
  have dp : 0<d := by omega
  have qp : 0<3^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
  have rp : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
  have oddB : (2187*d)%2=1 := by omega
  refine ⟨8192*(3*(3^k*d))-1,2187*d,by omega,oddB,?_,?_⟩
  · unfold firstAux
    simp only [Nat.reducePow]
    omega
  · have scale : 2^(3+k)*(2187*d)=17496*(2^k*d) := by
      rw [Nat.pow_add,show (2:Nat)^3=8 by decide,show (17496:Nat)=8*2187 by decide]
      ac_rfl
    rw [scale]
    unfold secondAux
    omega

def LowRankBase : Prop :=
  ∀ j d : Nat, j<14 → d%2=1 → 2≤2^j*d → Transfer (2^j*d-2)

private theorem transferOnFactor (base : LowRankBase) (j d : Nat)
    (odd : d%2=1) (valid : 2≤2^j*d) : Transfer (2^j*d-2) := by
  induction j using Nat.strongRecOn generalizing d with
  | ind j ih =>
    by_cases small : j<14
    · exact base j d small odd valid
    · let k := j-14
      have hj : j=14+k := by dsimp [k]; omega
      have position : 2^j*d-2=index k d := by
        rw [hj,Nat.pow_add,show (2:Nat)^14=16384 by decide,Nat.mul_assoc]
        rfl
      obtain ⟨a,b,ha,hb,left,right⟩ := auxiliaryRanks k d odd
      rw [position]
      apply transferOfAuxiliaries _ _ (by omega)
      · have result := ih 2 (by omega) a ha (by rw [← left]; omega)
        have eq : 2^2*a-2=firstAux k d := by omega
        rwa [eq] at result
      · have result := ih (3+k) (by omega) b hb (by rw [← right]; omega)
        have eq : 2^(3+k)*b-2=secondAux k d := by omega
        rwa [eq] at result

private theorem factorDyadic (n : Nat) (positive : 0<n) :
    ∃ j d : Nat, d%2=1 ∧ n=2^j*d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,odd,by simp⟩
    · obtain ⟨j,d,hd,eq⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨j+1,d,hd,?_⟩
      calc
        n=2*(n/2) := by omega
        _=2*(2^j*d) := by rw [eq]
        _=2^(j+1)*d := by rw [Nat.pow_succ]; ac_rfl

theorem allTransfersOfLowRank (base : LowRankBase) : ∀ u, Transfer u := by
  intro u
  obtain ⟨j,d,odd,eq⟩ := factorDyadic (u+2) (by omega)
  have valid : 2≤2^j*d := by omega
  have same : 2^j*d-2=u := by omega
  simpa only [same] using transferOnFactor base j d odd valid

end VecinosRank
