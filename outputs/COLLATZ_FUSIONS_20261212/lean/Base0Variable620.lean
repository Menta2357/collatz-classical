import Base0Second620

namespace Base0Variable620
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock Base0Regional574

def Path (x n y o c : Nat) (word : String) : Prop :=
  orbit x n=y ∧ oddCount x n=o ∧ additive x n=c ∧ Base0Second620.word x n=word

theorem liftPath {x n y o c word} (p : Path x n y o c word) (k : Nat) :
    Path (x+2^n*k) n (y+3^o*k) o c word := by
  obtain ⟨a,b,e,f⟩ := p
  obtain ⟨l,m,r⟩ := CoberturaInverted.cylinder x n k
  exact ⟨by rwa [a,b] at l,m.trans b,r.trans e,(Base0Second620.wordCylinder _ _ _).trans f⟩

theorem px (t : Nat) : Path (X (w t)) 13 (27*B t+5) 7 7534 "EOOEOOEOOEOEE" := by
  have hb : Path 190454 13 50846 7 7534 "EOOEOOEOOEOEE" := by unfold Path; decide +kernel
  have h := liftPath hb (27*t)
  unfold X CoberturaInverted.X w B
  rw [show 3*(63484+73728*t)+2=190454+2^13*(27*t) by omega,show 27*(1883+2187*t)+5=50846+3^7*(27*t) by omega]; exact h

theorem py (t : Nat) : Path (Y (w t)) 13 (Y (a t)) 4 5080 "EEEOEEEEOOOEE" := by
  have hb : Path 1714088 13 16949 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have h := liftPath hb (243*t)
  unfold Y CoberturaInverted.Y w a
  rw [show 27*(63484+73728*t)+20=1714088+2^13*(243*t) by omega,show 27*(627+729*t)+20=16949+3^4*(243*t) by omega]; exact h

theorem six (t : Nat) : Path (27*(63+64*t)+5) 6 (80+81*t) 1 2 "EOEEEE" := by
  have hb : Path 1706 6 80 1 2 "EOEEEE" := by unfold Path; decide +kernel
  have h := liftPath hb (27*t)
  rw [show 27*(63+64*t)+5=1706+2^6*(27*t) by omega,show 80+81*t=80+3^1*(27*t) by omega]; exact h

theorem left (t : Nat) : Path (146+256*t) 8 (47+81*t) 4 206 "EOEOOOEE" := by
  have hb : Path 146 8 47 4 206 "EOEOOOEE" := by unfold Path; decide +kernel
  have h := liftPath hb (t)
  exact h

theorem right (t : Nat) : Path (1322+2304*t) 8 (47+81*t) 2 134 "EOEEEEEO" := by
  have hb : Path 1322 8 47 2 134 "EOEEEEEO" := by unfold Path; decide +kernel
  have h := liftPath hb (9*t)
  rw [show 1322+2304*t=1322+2^8*(9*t) by omega,show 47+81*t=47+3^2*(9*t) by omega]; exact h

theorem run {x k d : Nat} (entry : x+1=2^k*d) :
    orbit x k+1=3^k*d ∧ oddCount x k=k := by
  induction k generalizing x d with
  | zero => simpa [orbit,oddCount] using entry
  | succ k ih =>
    have e : x+1=2*(2^k*d) := by rw [entry,Nat.pow_succ]; ac_rfl
    have odd : x%2=1 := by omega
    have first := shortcut_odd odd
    have next : shortcut x+1=2^k*(3*d) := by
      rw [show 2^k*(3*d)=3*(2^k*d) by ac_rfl]; omega
    obtain ⟨a,b⟩ := ih next
    rw [show k+1=1+k by omega,orbit_add,oddCount_add]
    have one : orbit x 1=shortcut x := rfl
    rw [one,a,b,Nat.pow_add]
    simp [oddCount,orbit,odd,Nat.mul_assoc,Nat.mul_left_comm]

def G (h d : Nat) := 3^(h-2)*d
def terminal (h d : Nat) := (81*G h d+125)/256

theorem clocks (t h d : Nat) (hh : 10≤h) (entry : B t+1=2^h*d)
    (guard : G h d%256=147) :
    orbit (X (w t)) (h+21)=terminal h d ∧
    orbit (X (a t)) (h+8)=terminal h d := by
  let k := h-6
  have hk : h=k+6 := by dsimp [k]; omega
  let z := 2^k*d
  have ez : B t+1=64*z := by rw [entry,hk,Nat.pow_add]; dsimp [z]; change 2^k*64*d=64*(2^k*d); ac_rfl
  have za : B t=63+64*(z-1) := by omega
  have sh := (six (z-1)).1
  rw [← za] at sh
  have input : orbit (27*B t+5) 6+1=2^k*(81*d) := by
    rw [show 2^k*(81*d)=81*z by dsimp [z]; ac_rfl]; omega
  have br := (run input).1
  have ar := (run entry).1
  have eg : G h d=3^k*(81*d) := by
    unfold G; rw [show h-2=k+4 by omega,Nat.pow_add,Nat.mul_assoc]
  have nine : 3^h*d=9*G h d := by
    rw [eg,hk,Nat.pow_add]; change 3^k*729*d=9*(3^k*(81*d))
    rw [show 729=9*81 by decide]; ac_rfl
  let j := G h d/256
  have splitG : G h d=147+256*j := by dsimp [j]; omega
  have e1 : orbit (orbit (27*B t+5) 6) k=146+256*j := by omega
  have e2 : orbit (B t) h=1322+2304*j := by omega
  have fin : terminal h d=47+81*j := by unfold terminal; omega
  have xa : X (a t)=B t := by unfold X CoberturaInverted.X a B; omega
  constructor
  · rw [show h+21=((13+6)+k)+8 by omega,orbit_add,orbit_add,orbit_add,(px t).1,e1,(left j).1,fin]
  · rw [orbit_add,xa,e2,(right j).1,fin]

theorem edge (t h d : Nat) (_phase : t%1024=620) (hh : 10≤h)
    (entry : B t+1=2^h*d) (_exact : d%2=1) (guard : G h d%256=147)
    (pa : Transfer (a t)) : Transfer (w t) := by
  intro hx
  obtain ⟨l,r⟩ := clocks t h d hh entry guard
  have ht := (CoberturaInverted.converges_shift _ (h+21)).mpr hx
  rw [l,← r] at ht
  have hy := pa ((CoberturaInverted.converges_shift _ (h+8)).mp ht)
  apply (CoberturaInverted.converges_shift _ 13).mp
  rw [(py t).1]
  exact hy

theorem underIH (t h d : Nat) (phase : t%1024=620) (hh : 10≤h)
    (entry : B t+1=2^h*d) (exactOrder : d%2=1) (guard : G h d%256=147)
    (ih : IH (w t)) : Transfer (w t) :=
  edge t h d phase hh entry exactOrder guard (ih _ (by unfold a w; omega))

end Base0Variable620
