import CollatzResidualBase0WholeW

/-! Exact affine domain for the five paths of WholeW. The two guards
    ensure simultaneous use of all three transfers in the same exterior. -/
namespace CollatzResidualBase0W768
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Regional574 (w)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def u (t : Nat) := 508 + 768*t
def i (t : Nat) := 2034 + 3072*t
def j (t : Nat) := 1287 + 1944*t
def c (t : Nat) := 2778402 + 4194304*t
def K (t : Nat) := 39116 + 59049*t

theorem start (t : Nat) :
    Path (X (i t)) 2 (X (u t)) 0 0 "EE" := by
  have p : Path 6104 2 1526 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (i t) = 6104 + 2^2*(2304*t) by unfold X i; omega,
      show X (u t) = 1526 + 3^0*(2304*t) by unfold X u; omega]
  exact liftPath p (2304*t)

theorem between (t : Nat) :
    Path (Y (i t)) 7 (X (j t)) 2 22 "EOEEOEE" := by
  have p : Path 54938 7 3863 2 22 "EOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (i t) = 54938 + 2^7*(648*t) by unfold Y i; omega,
      show X (j t) = 3863 + 3^2*(648*t) by unfold X j; omega]
  exact liftPath p (648*t)

theorem left (t : Nat) :
    Path (Y (j t)) 3 (K t) 2 7 "OEO" := by
  have p : Path 34769 3 39116 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show Y (j t) = 34769 + 2^3*(6561*t) by unfold Y j; omega,
      show K t = 39116 + 3^2*(6561*t) by unfold K; omega]
  exact liftPath p (6561*t)

theorem right (t : Nat) :
    Path (X (c t)) 22 (K t) 9 2496200 "EEEOEEOEOOEOEOEOEEOOEE" := by
  have p : Path 8335208 22 39116 9 2496200 "EEEOEEOEOOEOEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show X (c t) = 8335208 + 2^22*(3*t) by unfold X c; omega,
      show K t = 39116 + 3^9*(3*t) by unfold K; omega]
  exact liftPath p (3*t)

theorem finish (t : Nat) :
    Path (Y (c t)) 14 (Y (u t)) 1 2 "EOEEEEEEEEEEEE" := by
  have p : Path 75016874 14 13736 1 2 "EOEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (c t) = 75016874 + 2^14*(6912*t) by unfold Y c; omega,
      show Y (u t) = 13736 + 3^1*(6912*t) by unfold Y u; omega]
  exact liftPath p (6912*t)

def Paths (x a b d z : Nat) : Prop :=
  Path (X a) 2 (X x) 0 0 "EE" ∧
  Path (Y a) 7 (X b) 2 22 "EOEEOEE" ∧
  Path (Y b) 3 z 2 7 "OEO" ∧
  Path (X d) 22 z 9 2496200 "EEEOEEOEOOEOEOEOEEOOEE" ∧
  Path (Y d) 14 (Y x) 1 2 "EOEEEEEEEEEEEE"

theorem paths (t : Nat) : Paths (u t) (i t) (j t) (c t) (K t) :=
  ⟨start t,between t,left t,right t,finish t⟩

private theorem book {x n y o b : Nat} {s : String} (p : Path x n y o b s) :
    2^n*y=3^o*x+b := by
  have e := TerrasClock.exact_book x n
  rwa [p.1,p.2.1,p.2.2.1] at e

theorem rigid {x a b d z : Nat} (h : Paths x a b d z) :
    ∃ t, x=u t ∧ a=i t ∧ b=j t ∧ d=c t ∧ z=K t := by
  obtain ⟨h1,h2,h3,_,h5⟩ := h
  have p := book h1
  have q := book h2
  have r := book h3
  have s := book h5
  simp only [X,Y,Nat.reducePow] at p q r s
  have e1 : a=4*x+2 := by clear q r s; omega
  have e2 : 32*b=81*x+36 := by rw [e1] at q; clear p e1 r s; omega
  have e3 : 256*z=19683*x+14732 := by
    clear p e1 q s
    calc
      256*z = 32*(8*z) := by rw [← Nat.mul_assoc]
      _ = 243*(32*b)+5984 := by rw [r]; clear r e2; omega
      _ = _ := by rw [e2]; clear r e2; omega
  have e4 : 3*d=16384*x+12134 := by clear p q r e1 e2 e3; omega
  have eq : x + 768*(12101*d+519618) = 508 + 768*(859545*z) := by
    clear p q r s e1 e2
    calc
      x + 768*(12101*d+519618) = x + 256*12101*(3*d)+768*519618 := by clear e3 e4; omega
      _ = 508 + 3*859545*(256*z) := by rw [e3,e4]; clear e3 e4; omega
      _ = _ := by clear e3 e4; omega
  have phase : x%768=508 := by
    have e := congrArg (fun n : Nat => n%768) eq
    change (x+768*(12101*d+519618))%768=(508+768*(859545*z))%768 at e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at e
    exact e
  clear p q r s eq
  have ux : x=u (x/768) := by clear e1 e2 e3 e4; unfold u; omega
  refine ⟨x/768,ux,?_⟩
  generalize x/768 = t at *
  subst x
  unfold u at e1 e2 e3 e4
  unfold i j c K
  exact ⟨by clear e2 e3 e4; omega, by clear e1 e3 e4; omega,
    by clear e1 e2 e3; omega, by clear e1 e2 e4; omega⟩

def Guard (t : Nat) : Prop := t%3≠2 ∧ t%1024≠741
def Removed (x : Nat) : Prop := ∃ t, x=u t ∧ Guard t
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem dyadic (t : Nat) : 8192 ∣ j t+1 ↔ t%1024=741 := by
  unfold j
  constructor
  · rintro ⟨d,e⟩
    have h : 59*1024*d+741=1024*(10+14*t)+t := by omega
    rw [show 59*1024*d=1024*(59*d) by omega] at h
    have r := congrArg (fun z : Nat => z%1024) h
    change (1024*(59*d)+741)%1024=(1024*(10+14*t)+t)%1024 at r
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.add_comm,Nat.add_mul_mod_self_left] at r
    exact r.symm
  · intro ht
    exact ⟨176+243*(t/1024),by omega⟩

theorem ternary (t : Nat) : 3 ∣ c t+1 ↔ t%3=2 := by
  unfold c
  omega

def Available (x : Nat) : Prop := LowRank x ∧ Eligible0 x ∧ ¬Removed x

private theorem even_aux {x : Nat} (h : x%8=2) (ter : ¬3 ∣ x+1) : Available x := by
  refine ⟨⟨2,(x+2)/4,by decide,by omega,by omega⟩,⟨ter,?_,?_⟩,?_⟩
  · rintro ⟨m,e⟩; omega
  · rintro (⟨b,_,_,e,_,_⟩ | ⟨b,_,_,e,_,_⟩) <;> omega
  · rintro ⟨t,e,_⟩; unfold u at e; omega

theorem admissible (t : Nat) :
    (Available (i t) ∧ Available (j t) ∧ Available (c t)) ↔ Guard t := by
  constructor
  · rintro ⟨_,hj,hc⟩
    exact ⟨fun h => hc.2.1.1 ((ternary t).mpr h),fun h => hj.2.1.2.1 ((dyadic t).mpr h)⟩
  · rintro ⟨tc,tj⟩
    refine ⟨even_aux (by unfold i; omega) (by unfold i; omega),?_,
      even_aux (by unfold c; omega) (fun d => tc ((ternary t).mp d))⟩
    refine ⟨⟨0,j t+2,by decide,by unfold j; omega,by simp⟩,
      ⟨by unfold j; omega,fun d => tj ((dyadic t).mp d),?_⟩,?_⟩
    · unfold j
      rintro (⟨b,_,_,e,_,_⟩ | ⟨b,_,_,e,_,_⟩) <;> omega
    · rintro ⟨v,e,_⟩; unfold j u at e; omega

theorem exact_domain (x : Nat) :
    (∃ a b d z, Paths x a b d z ∧ Available a ∧ Available b ∧ Available d) ↔ Removed x := by
  constructor
  · rintro ⟨a,b,d,z,h,ok⟩
    obtain ⟨t,rfl,rfl,rfl,rfl,rfl⟩ := rigid h
    exact ⟨t,rfl,(admissible t).mp ok⟩
  · rintro ⟨t,rfl,g⟩
    exact ⟨_,_,_,_,paths t,(admissible t).mpr g⟩

theorem historical (s : Nat) : Removed (w s) := by
  refine ⟨82+96*s,by unfold w u; omega,?_⟩
  unfold Guard
  omega

theorem transfer (base : Remaining0) (t : Nat) (g : Guard t) : Transfer (u t) := by
  have use : ∀ v, Available v → Transfer v := fun v h => base v h.1 h.2.1 h.2.2
  obtain ⟨a,b,d⟩ := (admissible t).mpr g
  intro hx
  have xi : Converges (X (i t)) :=
    (converges_shift _ 2).mp (by rwa [(start t).1])
  have xj := (converges_shift _ 7).mpr (use _ a xi)
  rw [(between t).1] at xj
  have hk := (converges_shift _ 3).mpr (use _ b xj)
  rw [(left t).1] at hk
  have xc : Converges (X (c t)) :=
    (converges_shift _ 22).mp (by rwa [(right t).1])
  have hy := (converges_shift _ 14).mpr (use _ d xc)
  rwa [(finish t).1] at hy

theorem remaining_iff : CollatzResidualBase0WholeW.Remaining0 ↔ Remaining0 := by
  constructor
  · intro base x low el free
    exact base x low el (by
      intro hx
      exact free (by rw [show x=w (x/73728) by unfold w; omega]; exact historical _))
  · intro rest x low el _
    by_cases h : Removed x
    · obtain ⟨t,rfl,g⟩ := h
      exact transfer rest t g
    · exact rest x low el h

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0WholeW.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0W768
