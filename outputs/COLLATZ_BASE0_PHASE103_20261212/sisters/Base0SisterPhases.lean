import Base0Reserve15Whole
import Base0Orders10To12
namespace Base0SisterPhases
open CollatzCharacterBridge.CoberturaInverted Base0Variable620 VecinosResiduals
open Base0Reserve15Witness (Outside)
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem notEvenNeighbor (a k c : Nat)
    (hx : (9*a+1)%64=56) (he : 9*a+1=2*4^k*c) (hp : 3^k*c%8=1) : False := by
  cases k with
  | zero => simp at he hp; omega
  | succ k =>
    cases k with
    | zero => simp at he hp; omega
    | succ k =>
      have hd : 32 ∣ 2*4^(k+1+1)*c := ⟨4^k*c, by rw [Nat.pow_succ,Nat.pow_succ]; calc
        2*(4^k*4*4)*c = (2*4*4)*(4^k*c) := by ac_rfl
        _ = 32*(4^k*c) := by rfl⟩
      rw [← he] at hd
      obtain ⟨s,hs⟩ := hd
      omega

namespace H10S1
def t (r : Nat) := 1644+4096*r
def d (r : Nat) := 3513+8748*r
def orig (r : Nat) : Nat := 121272316+301989888*r
def piv (r : Nat) : Nat := 1920732+4782969*r
def q (r : Nat) : Nat := 1199103+2985984*r
def a1 (r : Nat) : Nat := 4552846+11337408*r
def a2 (r : Nat) : Nat := 30318076+75497472*r

theorem historical (r : Nat) : orig r = 63484+73728*t r ∧ t r % 1024 = 620 ∧
    1884+2187*t r = 2^10*d r ∧ d r % 2 = 1 ∧
    (3^8*d r)%4 = 1 := by
  unfold orig t d
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem origX (r : Nat) : Path (X (orig r)) 25 (X (piv r)) 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOOEE" := by
  have base : Path 363816950 25 5762198 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (orig r)) = 363816950+2^25*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 5762198+3^12*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem qX (r : Nat) : Path (X (q r)) 12 (Y (piv r)) 10 58025 "OOOOOOOOOOEE" := by
  have base : Path 3597311 12 51859784 10 58025 "OOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (2187*r)
  have lx : (X (q r)) = 3597311+2^12*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 51859784+3^10*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem origY (r : Nat) : Path (Y (orig r)) 13 (Y (q r)) 4 5080 "EEEOEEEEOOOEE" := by
  have base : Path 3274352552 13 32375801 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (995328*r)
  have lx : (Y (orig r)) = 3274352552+2^13*(995328*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (q r)) = 32375801+3^4*(995328*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p0 (r : Nat) : Path (X (a1 r)) 6 (X (piv r)) 3 92 "EEOOEO" := by
  have base : Path 13658540 6 5762198 3 92 "EEOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (531441*r)
  have lx : (X (a1 r)) = 13658540+2^6*(531441*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 5762198+3^3*(531441*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p2 (r : Nat) : Path (X (a2 r)) 17 (Y (a1 r)) 11 674254 "EOOEOOEOOOOEOOOEE" := by
  have base : Path 90954230 17 122926862 11 674254 "EOOEOOEOOOOEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (1728*r)
  have lx : (X (a2 r)) = 90954230+2^17*(1728*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (a1 r)) = 122926862+3^11*(1728*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p4 (r : Nat) : Path (Y (a2 r)) 23 (Y (piv r)) 12 135368920 "EEEOEEEEOEEOOOOOOOOOOEE" := by
  have base : Path 818588072 23 51859784 12 135368920 "EEEOEEEEOEEOOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (243*r)
  have lx : (Y (a2 r)) = 818588072+2^23*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 51859784+3^12*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem a1OK (r : Nat) : LowRank (a1 r) ∧ Eligible0 (a1 r) ∧ a1 r % 73728 ≠ 63484 := by
  have hr : (a1 r+2)%32=16 := by unfold a1; omega
  refine ⟨⟨4,(a1 r+2)/16,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold a1 at hi; omega
    · unfold a1 at hi; omega
  · unfold a1; omega

theorem a2OK (r : Nat) : LowRank (a2 r) ∧ Eligible0 (a2 r) ∧ a2 r % 73728 ≠ 63484 := by
  have hr : (a2 r+2)%4=2 := by unfold a2; omega
  refine ⟨⟨1,(a2 r+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a2 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a2 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hmod : (9*a+1)%64=56 := by unfold a2 at hi; omega
      exact notEvenNeighbor a k c hmod he hp
    · unfold a2 at hi; omega
  · unfold a2; omega

theorem qOK (r : Nat) : LowRank (q r) ∧ Eligible0 (q r) ∧ q r % 73728 ≠ 63484 := by
  have hr : (q r+2)%2=1 := by unfold q; omega
  refine ⟨⟨0,(q r+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold q at hi; omega
    · unfold q at hi; omega
  · unfold q; omega

theorem transfer (base : Outside) (r : Nat) : Transfer (orig r) := by
  intro hx
  have h0 : Converges (X (piv r)) := by simpa only [(origX r).1] using (converges_shift _ 25).mpr hx
  have h1 : Converges (X (a1 r)) := (converges_shift _ 6).mp (by rwa [(p0 r).1])
  obtain ⟨ra1,ea1,oa1⟩ := a1OK r
  have h2 := base _ ra1 ea1 oa1 h1
  have h3 : Converges (X (a2 r)) := (converges_shift _ 17).mp (by rwa [(p2 r).1])
  obtain ⟨ra2,ea2,oa2⟩ := a2OK r
  have h4 := base _ ra2 ea2 oa2 h3
  have h5 : Converges (Y (piv r)) := by simpa only [(p4 r).1] using (converges_shift _ 23).mpr h4
  obtain ⟨rq,eq,oq⟩ := qOK r
  have xq : Converges (X (q r)) := (converges_shift _ 12).mp (by rw [(qX r).1]; exact h5)
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY r).1])

theorem aux_smaller (r : Nat) : 0 < a1 r ∧ a1 r < orig r ∧ 0 < a2 r ∧ a2 r < orig r ∧ 0 < q r ∧ q r < orig r := by
  unfold a1 a2 q orig
  omega

end H10S1
namespace H11S1
def t (r : Nat) := 620+8192*r
def d (r : Nat) := 663+8748*r
def orig (r : Nat) : Nat := 45774844+603979776*r
def piv (r : Nat) : Nat := 1087485+14348907*r
def q (r : Nat) : Nat := 452607+5971968*r
def a1 (r : Nat) : Nat := 1718494+22674816*r
def a2 (r : Nat) : Nat := 11443708+150994944*r

theorem historical (r : Nat) : orig r = 63484+73728*t r ∧ t r % 1024 = 620 ∧
    1884+2187*t r = 2^11*d r ∧ d r % 2 = 1 ∧
    (3^9*d r)%4 = 1 := by
  unfold orig t d
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem origX (r : Nat) : Path (X (orig r)) 26 (X (piv r)) 13 120098366 "EOOEOOEOOEOEEEOEEEEOOOOOEE" := by
  have base : Path 137324534 26 3262457 13 120098366 "EOOEOOEOOEOEEEOEEEEOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (orig r)) = 137324534+2^26*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 3262457+3^13*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem qX (r : Nat) : Path (X (q r)) 13 (Y (piv r)) 11 175099 "OOOOOOOOOOOEE" := by
  have base : Path 1357823 13 29362115 11 175099 "OOOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (2187*r)
  have lx : (X (q r)) = 1357823+2^13*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 29362115+3^11*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem origY (r : Nat) : Path (Y (orig r)) 13 (Y (q r)) 4 5080 "EEEOEEEEOOOEE" := by
  have base : Path 1235920808 13 12220409 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (1990656*r)
  have lx : (Y (orig r)) = 1235920808+2^13*(1990656*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (q r)) = 12220409+3^4*(1990656*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p0 (r : Nat) : Path (X (a1 r)) 7 (X (piv r)) 4 292 "EEOOOEO" := by
  have base : Path 5155484 7 3262457 4 292 "EEOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (531441*r)
  have lx : (X (a1 r)) = 5155484+2^7*(531441*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 3262457+3^4*(531441*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p2 (r : Nat) : Path (X (a2 r)) 17 (Y (a1 r)) 11 674254 "EOOEOOEOOOOEOOOEE" := by
  have base : Path 34331126 17 46399358 11 674254 "EOOEOOEOOOOEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (3456*r)
  have lx : (X (a2 r)) = 34331126+2^17*(3456*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (a1 r)) = 46399358+3^11*(3456*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p4 (r : Nat) : Path (Y (a2 r)) 24 (Y (piv r)) 13 408203912 "EEEOEEEEOEEOOOOOOOOOOOEE" := by
  have base : Path 308980136 24 29362115 13 408203912 "EEEOEEEEOEEOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (243*r)
  have lx : (Y (a2 r)) = 308980136+2^24*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 29362115+3^13*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem a1OK (r : Nat) : LowRank (a1 r) ∧ Eligible0 (a1 r) ∧ a1 r % 73728 ≠ 63484 := by
  have hr : (a1 r+2)%64=32 := by unfold a1; omega
  refine ⟨⟨5,(a1 r+2)/32,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold a1 at hi; omega
    · unfold a1 at hi; omega
  · unfold a1; omega

theorem a2OK (r : Nat) : LowRank (a2 r) ∧ Eligible0 (a2 r) ∧ a2 r % 73728 ≠ 63484 := by
  have hr : (a2 r+2)%4=2 := by unfold a2; omega
  refine ⟨⟨1,(a2 r+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a2 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a2 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hmod : (9*a+1)%64=56 := by unfold a2 at hi; omega
      exact notEvenNeighbor a k c hmod he hp
    · unfold a2 at hi; omega
  · unfold a2; omega

theorem qOK (r : Nat) : LowRank (q r) ∧ Eligible0 (q r) ∧ q r % 73728 ≠ 63484 := by
  have hr : (q r+2)%2=1 := by unfold q; omega
  refine ⟨⟨0,(q r+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold q at hi; omega
    · unfold q at hi; omega
  · unfold q; omega

theorem transfer (base : Outside) (r : Nat) : Transfer (orig r) := by
  intro hx
  have h0 : Converges (X (piv r)) := by simpa only [(origX r).1] using (converges_shift _ 26).mpr hx
  have h1 : Converges (X (a1 r)) := (converges_shift _ 7).mp (by rwa [(p0 r).1])
  obtain ⟨ra1,ea1,oa1⟩ := a1OK r
  have h2 := base _ ra1 ea1 oa1 h1
  have h3 : Converges (X (a2 r)) := (converges_shift _ 17).mp (by rwa [(p2 r).1])
  obtain ⟨ra2,ea2,oa2⟩ := a2OK r
  have h4 := base _ ra2 ea2 oa2 h3
  have h5 : Converges (Y (piv r)) := by simpa only [(p4 r).1] using (converges_shift _ 24).mpr h4
  obtain ⟨rq,eq,oq⟩ := qOK r
  have xq : Converges (X (q r)) := (converges_shift _ 13).mp (by rw [(qX r).1]; exact h5)
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY r).1])

theorem aux_smaller (r : Nat) : 0 < a1 r ∧ a1 r < orig r ∧ 0 < a2 r ∧ a2 r < orig r ∧ 0 < q r ∧ q r < orig r := by
  unfold a1 a2 q orig
  omega

end H11S1
namespace H11S3
def t (r : Nat) := 4716+8192*r
def d (r : Nat) := 5037+8748*r
def orig (r : Nat) : Nat := 347764732+603979776*r
def piv (r : Nat) : Nat := 24785817+43046721*r
def q (r : Nat) : Nat := 3438591+5971968*r
def a1 (r : Nat) : Nat := 43470588+75497472*r

theorem historical (r : Nat) : orig r = 63484+73728*t r ∧ t r % 1024 = 620 ∧
    1884+2187*t r = 2^11*d r ∧ d r % 2 = 1 ∧
    (3^9*d r)%4 = 3 := by
  unfold orig t d
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem origX (r : Nat) : Path (X (orig r)) 26 (X (piv r)) 14 393849530 "EOOEOOEOOEOEEEOEEEEOOOOOEO" := by
  have base : Path 1043294198 26 74357453 14 393849530 "EOOEOOEOOEOEEEOEEEEOOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (orig r)) = 1043294198+2^26*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 74357453+3^14*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem qX (r : Nat) : Path (X (q r)) 13 (Y (piv r)) 12 529393 "OOOOOOOOOOOEO" := by
  have base : Path 10315775 13 669217079 12 529393 "OOOOOOOOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (2187*r)
  have lx : (X (q r)) = 10315775+2^13*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 669217079+3^12*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem origY (r : Nat) : Path (Y (orig r)) 13 (Y (q r)) 4 5080 "EEEOEEEEOOOEE" := by
  have base : Path 9389647784 13 92841977 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (1990656*r)
  have lx : (Y (orig r)) = 9389647784+2^13*(1990656*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (q r)) = 92841977+3^4*(1990656*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p0 (r : Nat) : Path (X (a1 r)) 23 (X (piv r)) 14 91082170 "EOOEOOEOEEEEOOOOOOOOOEE" := by
  have base : Path 130411766 23 74357453 14 91082170 "EOOEOOEOEEEEOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (a1 r)) = 130411766+2^23*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 74357453+3^14*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p2 (r : Nat) : Path (Y (a1 r)) 23 (Y (piv r)) 14 826950808 "EEEOEEEEEOOOOOOOOOOOOEO" := by
  have base : Path 1173705896 23 669217079 14 826950808 "EEEOEEEEEOOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (243*r)
  have lx : (Y (a1 r)) = 1173705896+2^23*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 669217079+3^14*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem a1OK (r : Nat) : LowRank (a1 r) ∧ Eligible0 (a1 r) ∧ a1 r % 73728 ≠ 63484 := by
  have hr : (a1 r+2)%4=2 := by unfold a1; omega
  refine ⟨⟨1,(a1 r+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hmod : (9*a+1)%64=56 := by unfold a1 at hi; omega
      exact notEvenNeighbor a k c hmod he hp
    · unfold a1 at hi; omega
  · unfold a1; omega

theorem qOK (r : Nat) : LowRank (q r) ∧ Eligible0 (q r) ∧ q r % 73728 ≠ 63484 := by
  have hr : (q r+2)%2=1 := by unfold q; omega
  refine ⟨⟨0,(q r+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold q at hi; omega
    · unfold q at hi; omega
  · unfold q; omega

theorem transfer (base : Outside) (r : Nat) : Transfer (orig r) := by
  intro hx
  have h0 : Converges (X (piv r)) := by simpa only [(origX r).1] using (converges_shift _ 26).mpr hx
  have h1 : Converges (X (a1 r)) := (converges_shift _ 23).mp (by rwa [(p0 r).1])
  obtain ⟨ra1,ea1,oa1⟩ := a1OK r
  have h2 := base _ ra1 ea1 oa1 h1
  have h3 : Converges (Y (piv r)) := by simpa only [(p2 r).1] using (converges_shift _ 23).mpr h2
  obtain ⟨rq,eq,oq⟩ := qOK r
  have xq : Converges (X (q r)) := (converges_shift _ 13).mp (by rw [(qX r).1]; exact h3)
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY r).1])

theorem aux_smaller (r : Nat) : 0 < a1 r ∧ a1 r < orig r ∧ 0 < q r ∧ q r < orig r := by
  unfold a1 q orig
  omega

end H11S3
namespace H12S1
def t (r : Nat) := 2668+16384*r
def d (r : Nat) := 1425+8748*r
def orig (r : Nat) : Nat := 196769788+1207959552*r
def piv (r : Nat) : Nat := 7012068+43046721*r
def q (r : Nat) : Nat := 1945599+11943936*r
def a1 (r : Nat) : Nat := 7387198+45349632*r
def a2 (r : Nat) : Nat := 49192444+301989888*r

theorem historical (r : Nat) : orig r = 63484+73728*t r ∧ t r % 1024 = 620 ∧
    1884+2187*t r = 2^12*d r ∧ d r % 2 = 1 ∧
    (3^10*d r)%4 = 1 := by
  unfold orig t d
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem origX (r : Nat) : Path (X (orig r)) 27 (X (piv r)) 14 377072314 "EOOEOOEOOEOEEEOEEEEOOOOOOEE" := by
  have base : Path 590309366 27 21036206 14 377072314 "EOOEOOEOOEOEEEOEEEEOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (orig r)) = 590309366+2^27*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 21036206+3^14*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem qX (r : Nat) : Path (X (q r)) 14 (Y (piv r)) 12 527345 "OOOOOOOOOOOOEE" := by
  have base : Path 5836799 14 189325856 12 527345 "OOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (2187*r)
  have lx : (X (q r)) = 5836799+2^14*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 189325856+3^12*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem origY (r : Nat) : Path (Y (orig r)) 13 (Y (q r)) 4 5080 "EEEOEEEEOOOEE" := by
  have base : Path 5312784296 13 52531193 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (3981312*r)
  have lx : (Y (orig r)) = 5312784296+2^13*(3981312*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (q r)) = 52531193+3^4*(3981312*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p0 (r : Nat) : Path (X (a1 r)) 8 (X (piv r)) 5 908 "EEOOOOEO" := by
  have base : Path 22161596 8 21036206 5 908 "EEOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (531441*r)
  have lx : (X (a1 r)) = 22161596+2^8*(531441*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 21036206+3^5*(531441*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p2 (r : Nat) : Path (X (a2 r)) 17 (Y (a1 r)) 11 674254 "EOOEOOEOOOOEOOOEE" := by
  have base : Path 147577334 17 199454366 11 674254 "EOOEOOEOOOOEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (6912*r)
  have lx : (X (a2 r)) = 147577334+2^17*(6912*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (a1 r)) = 199454366+3^11*(6912*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p4 (r : Nat) : Path (Y (a2 r)) 25 (Y (piv r)) 14 1228806040 "EEEOEEEEOEEOOOOOOOOOOOOEE" := by
  have base : Path 1328196008 25 189325856 14 1228806040 "EEEOEEEEOEEOOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (243*r)
  have lx : (Y (a2 r)) = 1328196008+2^25*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 189325856+3^14*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,a2,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem a1OK (r : Nat) : LowRank (a1 r) ∧ Eligible0 (a1 r) ∧ a1 r % 73728 ≠ 63484 := by
  have hr : (a1 r+2)%128=64 := by unfold a1; omega
  refine ⟨⟨6,(a1 r+2)/64,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold a1 at hi; omega
    · unfold a1 at hi; omega
  · unfold a1; omega

theorem a2OK (r : Nat) : LowRank (a2 r) ∧ Eligible0 (a2 r) ∧ a2 r % 73728 ≠ 63484 := by
  have hr : (a2 r+2)%4=2 := by unfold a2; omega
  refine ⟨⟨1,(a2 r+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a2 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a2 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hmod : (9*a+1)%64=56 := by unfold a2 at hi; omega
      exact notEvenNeighbor a k c hmod he hp
    · unfold a2 at hi; omega
  · unfold a2; omega

theorem qOK (r : Nat) : LowRank (q r) ∧ Eligible0 (q r) ∧ q r % 73728 ≠ 63484 := by
  have hr : (q r+2)%2=1 := by unfold q; omega
  refine ⟨⟨0,(q r+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold q at hi; omega
    · unfold q at hi; omega
  · unfold q; omega

theorem transfer (base : Outside) (r : Nat) : Transfer (orig r) := by
  intro hx
  have h0 : Converges (X (piv r)) := by simpa only [(origX r).1] using (converges_shift _ 27).mpr hx
  have h1 : Converges (X (a1 r)) := (converges_shift _ 8).mp (by rwa [(p0 r).1])
  obtain ⟨ra1,ea1,oa1⟩ := a1OK r
  have h2 := base _ ra1 ea1 oa1 h1
  have h3 : Converges (X (a2 r)) := (converges_shift _ 17).mp (by rwa [(p2 r).1])
  obtain ⟨ra2,ea2,oa2⟩ := a2OK r
  have h4 := base _ ra2 ea2 oa2 h3
  have h5 : Converges (Y (piv r)) := by simpa only [(p4 r).1] using (converges_shift _ 25).mpr h4
  obtain ⟨rq,eq,oq⟩ := qOK r
  have xq : Converges (X (q r)) := (converges_shift _ 14).mp (by rw [(qX r).1]; exact h5)
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY r).1])

theorem aux_smaller (r : Nat) : 0 < a1 r ∧ a1 r < orig r ∧ 0 < a2 r ∧ a2 r < orig r ∧ 0 < q r ∧ q r < orig r := by
  unfold a1 a2 q orig
  omega

end H12S1
namespace H12S3
def t (r : Nat) := 10860+16384*r
def d (r : Nat) := 5799+8748*r
def orig (r : Nat) : Nat := 800749564+1207959552*r
def piv (r : Nat) : Nat := 85606287+129140163*r
def q (r : Nat) : Nat := 7917567+11943936*r
def a1 (r : Nat) : Nat := 100093692+150994944*r

theorem historical (r : Nat) : orig r = 63484+73728*t r ∧ t r % 1024 = 620 ∧
    1884+2187*t r = 2^12*d r ∧ d r % 2 = 1 ∧
    (3^10*d r)%4 = 3 := by
  unfold orig t d
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem origX (r : Nat) : Path (X (orig r)) 27 (X (piv r)) 15 1198325806 "EOOEOOEOOEOEEEOEEEEOOOOOOEO" := by
  have base : Path 2402248694 27 256818863 15 1198325806 "EOOEOOEOOEOEEEOEEEEOOOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (orig r)) = 2402248694+2^27*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 256818863+3^15*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem qX (r : Nat) : Path (X (q r)) 14 (Y (piv r)) 13 1590227 "OOOOOOOOOOOOEO" := by
  have base : Path 23752703 14 2311369769 13 1590227 "OOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (2187*r)
  have lx : (X (q r)) = 23752703+2^14*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 2311369769+3^13*(2187*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem origY (r : Nat) : Path (Y (orig r)) 13 (Y (q r)) 4 5080 "EEEOEEEEOOOEE" := by
  have base : Path 21620238248 13 213774329 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (3981312*r)
  have lx : (Y (orig r)) = 21620238248+2^13*(3981312*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (q r)) = 213774329+3^4*(3981312*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p0 (r : Nat) : Path (X (a1 r)) 24 (X (piv r)) 15 275343662 "EOOEOOEOEEEEOOOOOOOOOOEE" := by
  have base : Path 300281078 24 256818863 15 275343662 "EOOEOOEOEEEEOOOOOOOOOOEE" := by unfold Path; decide +kernel
  have hh := liftPath base (27*r)
  have lx : (X (a1 r)) = 300281078+2^24*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 256818863+3^15*(27*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem p2 (r : Nat) : Path (Y (a1 r)) 24 (Y (piv r)) 15 2482949576 "EEEOEEEEEOOOOOOOOOOOOOEO" := by
  have base : Path 2702529704 24 2311369769 15 2482949576 "EEEOEEEEEOOOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  have hh := liftPath base (243*r)
  have lx : (Y (a1 r)) = 2702529704+2^24*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 2311369769+3^15*(243*r) := by
    simp only [X,Y,orig,piv,q,a1,Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx,ly]
  exact hh

theorem a1OK (r : Nat) : LowRank (a1 r) ∧ Eligible0 (a1 r) ∧ a1 r % 73728 ≠ 63484 := by
  have hr : (a1 r+2)%4=2 := by unfold a1; omega
  refine ⟨⟨1,(a1 r+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold a1 at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hmod : (9*a+1)%64=56 := by unfold a1 at hi; omega
      exact notEvenNeighbor a k c hmod he hp
    · unfold a1 at hi; omega
  · unfold a1; omega

theorem qOK (r : Nat) : LowRank (q r) ∧ Eligible0 (q r) ∧ q r % 73728 ≠ 63484 := by
  have hr : (q r+2)%2=1 := by unfold q; omega
  refine ⟨⟨0,(q r+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold q at hi; omega
    · unfold q at hi; omega
  · unfold q; omega

theorem transfer (base : Outside) (r : Nat) : Transfer (orig r) := by
  intro hx
  have h0 : Converges (X (piv r)) := by simpa only [(origX r).1] using (converges_shift _ 27).mpr hx
  have h1 : Converges (X (a1 r)) := (converges_shift _ 24).mp (by rwa [(p0 r).1])
  obtain ⟨ra1,ea1,oa1⟩ := a1OK r
  have h2 := base _ ra1 ea1 oa1 h1
  have h3 : Converges (Y (piv r)) := by simpa only [(p2 r).1] using (converges_shift _ 24).mpr h2
  obtain ⟨rq,eq,oq⟩ := qOK r
  have xq : Converges (X (q r)) := (converges_shift _ 14).mp (by rw [(qX r).1]; exact h3)
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY r).1])

theorem aux_smaller (r : Nat) : 0 < a1 r ∧ a1 r < orig r ∧ 0 < q r ∧ q r < orig r := by
  unfold a1 q orig
  omega

end H12S3
end Base0SisterPhases
