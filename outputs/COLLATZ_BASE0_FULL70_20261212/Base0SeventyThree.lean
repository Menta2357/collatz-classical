import CollatzResidualBase0Six84
import Base0Outside15

namespace Base0SeventyThree

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def A (t : Nat) := 60838+98304*t
def B (t : Nat) := 742+12288*t
def U (t : Nat) := 418+6912*t
def V (t : Nat) := 208+3456*t
def D (t : Nat) := 70+6144*t
def p (t : Nat) := 34+3072*t
def q (t : Nat) := 3+324*t
def r (t : Nat) := 39+3456*t
def E (s : Nat) := 11495494+12582912*s
def z (s : Nat) := 179616+196608*s

def Excluded (i : Nat) : Prop :=
  (∃ t, i=A t) ∨ (∃ t, i=B t) ∨ (∃ t, i=D t)

def Outside70 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → ¬Excluded i → Transfer i

private theorem excluded_phase {i : Nat} (hit : Excluded i) : i%32=6 := by
  rcases hit with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ <;>
    (simp only [A,B,D]; omega)

private theorem fromOutside (rem : Outside70) {i : Nat}
    (low : LowRank i) (eligible : Eligible0 i)
    (no6 : i%32≠6) (no15 : i%32≠15)
    (no20 : i%32≠20) (no28 : i%32≠28) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · apply rem i low eligible
    · exact fun hit => no28 (support32 hit)
    · exact no15
    · exact direct
    · rintro ⟨t,eq⟩
      apply no20
      rw [eq]
      omega
    · rintro ⟨t,eq⟩
      apply no20
      rw [eq]
      omega
    · rintro ⟨t,eq⟩
      apply no6
      rw [eq]
      omega
    · intro phase
      exact no20 (by omega)
    · intro hit
      exact no6 (excluded_phase hit)

private theorem noPrefix6 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (hit : i%32=6) : False := by
  cases pre <;> omega

theorem fresh70 (j : Nat) :
    LowRank (70+96*j) ∧ Eligible0 (70+96*j) ∧ ¬Removed (70+96*j) ∧
    (70+96*j)%32≠15 ∧ ¬Base0Direct27.Direct (70+96*j) ∧
    ¬Nexo (70+96*j) ∧ ¬Monks (70+96*j) ∧
    ¬(∃ k, 70+96*j=6+96*k) ∧ (70+96*j)%128≠84 := by
  refine ⟨⟨3,9+12*j,by decide,by omega,by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega,by omega,?_⟩
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · exact fun hit => by have phase := support32 hit; omega
  · omega
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact noPrefix6 pre (by omega)
  · rintro ⟨t,eq⟩
    omega
  · rintro ⟨t,eq⟩
    omega
  · rintro ⟨k,eq⟩
    omega
  · omega

private theorem U_transfer (rem : Outside70) (t : Nat) : Transfer (U t) := by
  apply fromOutside rem
  · exact ⟨2,105+1728*t,by decide,by omega,by unfold U; omega⟩
  · refine ⟨by unfold U; omega,by unfold U; omega,?_⟩
    unfold U
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold U; omega
  · unfold U; omega
  · unfold U; omega
  · unfold U; omega

private theorem V_transfer (rem : Outside70) (t : Nat) : Transfer (V t) := by
  apply fromOutside rem
  · exact ⟨1,105+1728*t,by decide,by omega,by unfold V; omega⟩
  · refine ⟨by unfold V; omega,by unfold V; omega,?_⟩
    unfold V
    rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,_,_,eq,_,_⟩)
    · have even : 9*b+1 = 2*(4^k*d) := by
        calc
          9*b+1 = 2*4^k*d := book
          _ = 2*(4^k*d) := by ac_rfl
      omega
    · omega
  · unfold V; omega
  · unfold V; omega
  · unfold V; omega
  · unfold V; omega

private theorem p_transfer (rem : Outside70) (t : Nat) : Transfer (p t) := by
  apply fromOutside rem
  · exact ⟨2,9+768*t,by decide,by omega,by unfold p; omega⟩
  · refine ⟨by unfold p; omega,by unfold p; omega,?_⟩
    unfold p
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold p; omega
  · unfold p; omega
  · unfold p; omega
  · unfold p; omega

private theorem r_transfer (rem : Outside70) (t : Nat) : Transfer (r t) := by
  apply fromOutside rem
  · exact ⟨0,41+3456*t,by decide,by omega,by unfold r; omega⟩
  · refine ⟨by unfold r; omega,by unfold r; omega,?_⟩
    unfold r
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r; omega
  · unfold r; omega
  · unfold r; omega
  · unfold r; omega

private theorem z_transfer (rem : Outside70) (s : Nat) : Transfer (z s) := by
  apply fromOutside rem
  · exact ⟨1,89809+98304*s,by decide,by omega,by unfold z; omega⟩
  · refine ⟨by unfold z; omega,by unfold z; omega,?_⟩
    unfold z
    rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,_,_,eq,_,_⟩)
    · have even : 9*b+1 = 2*(4^k*d) := by
        calc
          9*b+1 = 2*4^k*d := book
          _ = 2*(4^k*d) := by ac_rfl
      omega
    · omega
  · unfold z; omega
  · unfold z; omega
  · unfold z; omega
  · unfold z; omega

def M1 (t : Nat) := 4061+6561*t
def M2 (t : Nat) := 314+5184*t
def M3 (t : Nat) := 530+8748*t
def M4 (t : Nat) := 1190+19683*t
def M5 (t : Nat) := 1+81*t
def M6 (t : Nat) := 26+2187*t
def M7 (t : Nat) := 76+6561*t
def M8 (t : Nat) := 227+19683*t
def M9 (t : Nat) := 74+81*t
def M10 (t : Nat) := 39326633+43046721*t

theorem aX (t : Nat) : Path (X (A t)) 15 (M1 t) 6 16684 "EEOEEOOOEEEOOEE" := by
  have book : Path 182516 15 4061 6 16684 "EEOEEOOOEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (A t) = 182516+294912*t by unfold X A; omega,
      show M1 t = 4061+6561*t by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) t

theorem aY (t : Nat) : Path (Y (A t)) 15 (M1 t) 4 16522 "EOOEOEEEEEEEEEO" := by
  have book : Path 1642646 15 4061 4 16522 "EOOEOEEEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (A t) = 1642646+2654208*t by unfold Y A; omega,
      show M1 t = 4061+6561*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem bX (t : Nat) : Path (X (B t)) 6 (M2 t) 2 44 "EEOEEO" := by
  have book : Path 2228 6 314 2 44 "EEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (B t) = 2228+36864*t by unfold X B; omega,
      show M2 t = 314+5184*t by rfl]
  exact liftAffine (z:=576) book (by decide) (by decide) t

theorem uX (t : Nat) : Path (X (U t)) 2 (M2 t) 0 0 "EE" := by
  have book : Path 1256 2 314 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (U t) = 1256+20736*t by unfold X U; omega,
      show M2 t = 314+5184*t by rfl]
  exact liftAffine (z:=5184) book (by decide) (by decide) t

theorem uY (t : Nat) : Path (Y (U t)) 6 (M3 t) 1 2 "EOEEEE" := by
  have book : Path 11306 6 530 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (U t) = 11306+186624*t by unfold Y U; omega,
      show M3 t = 530+8748*t by rfl]
  exact liftAffine (z:=2916) book (by decide) (by decide) t

theorem vX (t : Nat) : Path (X (V t)) 5 (M3 t) 3 58 "EOEOO" := by
  have book : Path 626 5 530 3 58 "EOEOO" := by
    unfold Path; decide +kernel
  rw [show X (V t) = 626+10368*t by unfold X V; omega,
      show M3 t = 530+8748*t by rfl]
  exact liftAffine (z:=324) book (by decide) (by decide) t

theorem bY (t : Nat) : Path (Y (B t)) 12 (M4 t) 5 1118 "EOOEOEOEEOEE" := by
  have book : Path 20054 12 1190 5 1118 "EOOEOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (B t) = 20054+331776*t by unfold Y B; omega,
      show M4 t = 1190+19683*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem vY (t : Nat) : Path (Y (V t)) 7 (M4 t) 3 148 "EEOEOEO" := by
  have book : Path 5636 7 1190 3 148 "EEOEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (V t) = 5636+93312*t by unfold Y V; omega,
      show M4 t = 1190+19683*t by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) t

theorem dX (t : Nat) : Path (X (D t)) 11 (M5 t) 2 140 "EEOEEEEOEEE" := by
  have book : Path 212 11 1 2 140 "EEOEEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show X (D t) = 212+18432*t by unfold X D; omega,
      show M5 t = 1+81*t by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) t

theorem pX (t : Nat) : Path (X (p t)) 10 (M5 t) 2 88 "EEEOEEOEEE" := by
  have book : Path 104 10 1 2 88 "EEEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show X (p t) = 104+9216*t by unfold X p; omega,
      show M5 t = 1+81*t by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) t

theorem pY (t : Nat) : Path (Y (p t)) 10 (M6 t) 3 1298 "EOEEEEEEOO" := by
  have book : Path 938 10 26 3 1298 "EOEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (p t) = 938+82944*t by unfold Y p; omega,
      show M6 t = 26+2187*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem qX (t : Nat) : Path (X (q t)) 2 (M6 t) 2 5 "OO" := by
  have book : Path 11 2 26 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (q t) = 11+972*t by unfold X q; omega,
      show M6 t = 26+2187*t by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) t

theorem qY (t : Nat) : Path (Y (q t)) 2 (M7 t) 1 1 "OE" := by
  have book : Path 101 2 76 1 1 "OE" := by
    unfold Path; decide +kernel
  rw [show Y (q t) = 101+8748*t by unfold Y q; omega,
      show M7 t = 76+6561*t by rfl]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

theorem rX (t : Nat) : Path (X (r t)) 7 (M7 t) 4 89 "OOOEEOE" := by
  have book : Path 119 7 76 4 89 "OOOEEOE" := by
    unfold Path; decide +kernel
  rw [show X (r t) = 119+10368*t by unfold X r; omega,
      show M7 t = 76+6561*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem rY (t : Nat) : Path (Y (r t)) 7 (M8 t) 3 85 "OEOEEEO" := by
  have book : Path 1073 7 227 3 85 "OEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r t) = 1073+93312*t by unfold Y r; omega,
      show M8 t = 227+19683*t by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) t

theorem dY (t : Nat) : Path (Y (D t)) 11 (M8 t) 5 766 "EOOEOOEEOEE" := by
  have book : Path 1910 11 227 5 766 "EOOEOOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (D t) = 1910+165888*t by unfold Y D; omega,
      show M8 t = 227+19683*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem eX (t : Nat) : Path (X (E t)) 22 (M9 t) 2 140 "EEOEEEEOEEEEEEEEEEEEEE" := by
  have book : Path 34486484 22 74 2 140 "EEOEEEEOEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (E t) = 34486484+37748736*t by unfold X E; omega,
      show M9 t = 74+81*t by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) t

theorem zX (t : Nat) : Path (X (z t)) 16 (M9 t) 2 14 "EOEOEEEEEEEEEEEE" := by
  have book : Path 538850 16 74 2 14 "EOEOEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (z t) = 538850+589824*t by unfold X z; omega,
      show M9 t = 74+81*t by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) t

theorem eY (t : Nat) : Path (Y (E t)) 22 (M10 t) 12 69144554 "EOOEOOEEOEEEEEEOOOOOOO" := by
  have book : Path 310378358 22 39326633 12 69144554 "EOOEOOEEOEEEEEEOOOOOOO" := by
    unfold Path; decide +kernel
  rw [show Y (E t) = 310378358+339738624*t by unfold Y E; omega,
      show M10 t = 39326633+43046721*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem zY (t : Nat) : Path (Y (z t)) 16 (M10 t) 12 6311756 "EEOEEOOOOOOOOOOO" := by
  have book : Path 4849652 16 39326633 12 6311756 "EEOEEOOOOOOOOOOO" := by
    unfold Path; decide +kernel
  rw [show Y (z t) = 4849652+5308416*t by unfold Y z; omega,
      show M10 t = 39326633+43046721*t by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem q_eligible (t : Nat) (reserve : t%2048≠1871) : Eligible0 (q t) := by
  refine ⟨by unfold q; omega, ?_, ?_⟩
  · intro hit
    apply reserve
    unfold q at hit
    omega
  · unfold q
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega

private theorem q_regular (rem : Outside70) (t : Nat)
    (reserve : t%2048≠1871) (phase : t%8≠3) : Transfer (q t) := by
  apply fromOutside rem
  · exact ⟨0,5+324*t,by decide,by omega,by unfold q; omega⟩
  · exact q_eligible t reserve
  · unfold q; omega
  · unfold q; omega
  · unfold q; omega
  · unfold q; omega

private theorem phase15_auxU (rem : Outside70) (m : Nat) :
    Transfer (Base0Outside15.u m) := by
  have adm := Base0Outside15.u_admitted m
  exact fromOutside rem adm.1 adm.2.1
    (by unfold Base0Outside15.u Base0Outside15.a; omega)
    (by unfold Base0Outside15.u Base0Outside15.a; omega)
    (by unfold Base0Outside15.u Base0Outside15.a; omega)
    (by unfold Base0Outside15.u Base0Outside15.a; omega)

private theorem phase15_auxV (rem : Outside70) (m : Nat) :
    Transfer (Base0Outside15.v m) := by
  have adm := Base0Outside15.v_admitted m
  exact fromOutside rem adm.1 adm.2.1
    (by unfold Base0Outside15.v Base0Outside15.a; omega)
    (by unfold Base0Outside15.v Base0Outside15.a; omega)
    (by unfold Base0Outside15.v Base0Outside15.a; omega)
    (by unfold Base0Outside15.v Base0Outside15.a; omega)

theorem phase15_dependencies (m : Nat) :
    Base0Outside15.u m%32=30 ∧ Base0Outside15.v m%32=2 ∧
    ¬Excluded (Base0Outside15.u m) ∧
    ¬Excluded (Base0Outside15.v m) := by
  refine ⟨by unfold Base0Outside15.u Base0Outside15.a; omega,
    by unfold Base0Outside15.v Base0Outside15.a; omega, ?_, ?_⟩
  · intro hit
    have phase := excluded_phase hit
    unfold Base0Outside15.u Base0Outside15.a at phase
    omega
  · intro hit
    have phase := excluded_phase hit
    unfold Base0Outside15.v Base0Outside15.a at phase
    omega

private theorem phase15_body (m : Nat)
    (hu : Transfer (Base0Outside15.u m))
    (hv : Transfer (Base0Outside15.v m)) :
    Transfer (Base0Outside15.a m) := by
  intro hx
  have atX := (converges_shift _ 1).mpr hx
  rw [(Base0Outside15.originalX m).1] at atX
  have xu : Converges (X (Base0Outside15.u m)) :=
    (converges_shift _ 2).mp (by rwa [(Base0Outside15.sourceUX m).1])
  have atUY := (converges_shift _ 0).mpr (hu xu)
  rw [(Base0Outside15.sourceUY m).1] at atUY
  have xv : Converges (X (Base0Outside15.v m)) :=
    (converges_shift _ 4).mp (by rwa [(Base0Outside15.sourceVX m).1])
  have atVY := (converges_shift _ 10).mpr (hv xv)
  rw [(Base0Outside15.sourceVY m).1] at atVY
  exact (converges_shift _ 5).mp (by rwa [(Base0Outside15.originalY m).1])

private theorem q_phase15 (rem : Outside70) (t : Nat) (phase : t%8=3) :
    Transfer (q t) := by
  let m := 30+81*(t/8)
  have eqQ : q t = Base0Outside15.a m := by
    dsimp [q, Base0Outside15.a, m]
    omega
  rw [eqQ]
  exact phase15_body m (phase15_auxU rem m) (phase15_auxV rem m)

private theorem q_nonexception (rem : Outside70) (t : Nat)
    (reserve : t%2048≠1871) : Transfer (q t) := by
  by_cases phase : t%8=3
  · exact q_phase15 rem t phase
  · exact q_regular rem t reserve phase

theorem transferA (t : Nat) : Transfer (A t) := by
  intro hx
  have reached := (converges_shift _ 15).mpr hx
  rw [(aX t).1] at reached
  exact (converges_shift _ 15).mp (by rwa [(aY t).1])

theorem transferB (rem : Outside70) (t : Nat) : Transfer (B t) := by
  intro hx
  have reached2 := (converges_shift _ 6).mpr hx
  rw [(bX t).1] at reached2
  have hxu : Converges (X (U t)) :=
    (converges_shift _ 2).mp (by rwa [(uX t).1])
  have hyu := U_transfer rem t hxu
  have reached3 := (converges_shift _ 6).mpr hyu
  rw [(uY t).1] at reached3
  have hxv : Converges (X (V t)) :=
    (converges_shift _ 5).mp (by rwa [(vX t).1])
  have hyv := V_transfer rem t hxv
  have reached4 := (converges_shift _ 7).mpr hyv
  rw [(vY t).1] at reached4
  exact (converges_shift _ 12).mp (by rwa [(bY t).1])

private theorem transferE (rem : Outside70) (s : Nat) : Transfer (E s) := by
  intro hx
  have reachedX := (converges_shift _ 22).mpr hx
  rw [(eX s).1] at reachedX
  have hxz : Converges (X (z s)) :=
    (converges_shift _ 16).mp (by rwa [(zX s).1])
  have hyz := z_transfer rem s hxz
  have reachedY := (converges_shift _ 16).mpr hyz
  rw [(zY s).1] at reachedY
  exact (converges_shift _ 22).mp (by rwa [(eY s).1])

private theorem transferD_nonexception (rem : Outside70) (t : Nat)
    (reserve : t%2048≠1871) : Transfer (D t) := by
  intro hx
  have reached5 := (converges_shift _ 11).mpr hx
  rw [(dX t).1] at reached5
  have hxp : Converges (X (p t)) :=
    (converges_shift _ 10).mp (by rwa [(pX t).1])
  have hyp := p_transfer rem t hxp
  have reached6 := (converges_shift _ 10).mpr hyp
  rw [(pY t).1] at reached6
  have hxq : Converges (X (q t)) :=
    (converges_shift _ 2).mp (by rwa [(qX t).1])
  have hyq := q_nonexception rem t reserve hxq
  have reached7 := (converges_shift _ 2).mpr hyq
  rw [(qY t).1] at reached7
  have hxr : Converges (X (r t)) :=
    (converges_shift _ 7).mp (by rwa [(rX t).1])
  have hyr := r_transfer rem t hxr
  have reached8 := (converges_shift _ 7).mpr hyr
  rw [(rY t).1] at reached8
  exact (converges_shift _ 11).mp (by rwa [(dY t).1])

theorem transferD (rem : Outside70) (t : Nat) : Transfer (D t) := by
  by_cases exception : t%2048=1871
  · have eq : D t = E (t/2048) := by unfold D E; omega
    rw [eq]
    exact transferE rem (t/2048)
  · exact transferD_nonexception rem t exception

theorem family633 (t : Nat) : Transfer (70+96*(633+1024*t)) := by
  have eq : 70+96*(633+1024*t)=A t := by unfold A; omega
  rw [eq]
  exact transferA t

theorem family7 (rem : Outside70) (t : Nat) :
    Transfer (70+96*(7+128*t)) := by
  have eq : 70+96*(7+128*t)=B t := by unfold B; omega
  rw [eq]
  exact transferB rem t

theorem family64 (rem : Outside70) (t : Nat) :
    Transfer (70+96*(64*t)) := by
  have eq : 70+96*(64*t)=D t := by unfold D; omega
  rw [eq]
  exact transferD rem t

end Base0SeventyThree
