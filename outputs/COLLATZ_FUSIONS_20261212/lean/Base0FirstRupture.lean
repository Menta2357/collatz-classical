import Base0Reserve67
namespace Base0FirstRupture
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620 Base0Early620 Base0Orders10To12 VecinosResiduals
inductive Phase | p1587 | p3453
def residue : Phase → Nat | .p1587 => 1587 | .p3453 => 3453
def offset : Phase → Nat | .p1587 => 795 | .p3453 => 789
def E (f : Phase) (i : Nat) := residue f+8192*i
def v (f : Phase) (i : Nat) := 8192*E f i-1
def s (f : Phase) (i : Nat) := (3^14*E f i-offset f)/1024
def t (f : Phase) (j : Nat) := (match f with | .p1587 => 49932783212 | .p3453 => 156166114924)+2^38*j
def iAt (f : Phase) (j : Nat) := (match f with | .p1587 => 2606542 | .p3453 => 8152030)+14348907*j
def d (f : Phase) (j : Nat) := (B (t f j)+1)/1024
theorem producer (f : Phase) (j : Nat) : t f j%1024=620 ∧ B (t f j)+1=2^10*d f j ∧ d f j%2=1 ∧
    sigma (G 10 (d f j))=3 ∧ pivotIndex 10 (d f j)=v f (iAt f j) ∧
    s f (iAt f j)=(match f with | .p1587 => 99736084078251 | .p3453 => 311927270345067)+549043018919064*j := by
  cases f <;> simp only [t,iAt,d,B,sigma,pivotIndex,J,G,v,s,E,residue,offset,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;>
    split <;> omega

theorem eligibility (f : Phase) (i : Nat) : s f i<v f i ∧ LowRank (s f i) ∧ Eligible0 (s f i) := by
  have h : s f i<v f i ∧ s f i%4=3 ∧ (s f i+1)%8=4 ∧ (s f i+1)%3=1 := by
    cases f <;> simp only [s,v,E,residue,offset,Nat.reducePow] <;> omega
  refine ⟨h.1,⟨0,s f i+2,by decide,by omega,by simp⟩,?_,?_,?_⟩
  · rintro ⟨k,e⟩; omega
  · rintro ⟨k,e⟩; omega
  · rintro (⟨a,k,c,e,_,_⟩ | ⟨a,k,c,e,_,_⟩) <;> omega

theorem Xv1587 (i : Nat) : Path (X (v .p1587 i)) 24 (33357005+172186884*i) 15 14455403 "OOOOOOOOOOOOOEOEEOEEEEEE" := by
  have p : Path 39002111 24 33357005 15 14455403 "OOOOOOOOOOOOOEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (v .p1587 i)=39002111+2^24*(12*i) by simp only [X,v,E,residue,offset,Nat.reducePow]; omega,
      show 33357005+172186884*i=33357005+3^15*(12*i) by omega]
  exact liftPath p _

theorem Xs1587 (i : Nat) : Path (X (s .p1587 i)) 1 (33357005+172186884*i) 1 1 "O" := by
  have p : Path 22238003 1 33357005 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (s .p1587 i)=22238003+2^1*(57395628*i) by simp only [X,s,E,residue,offset,Nat.reducePow]; omega,
      show 33357005+172186884*i=33357005+3^1*(57395628*i) by omega]
  exact liftPath p _

theorem Yv1587 (i : Nat) : Path (Y (v .p1587 i)) 26 (75053261+387420489*i) 15 84623597 "OEOOEOOEOOEOOOEOOEOOEEEEEO" := by
  have p : Path 351019001 26 75053261 15 84623597 "OEOOEOOEOOEOOOEOOEOOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (v .p1587 i)=351019001+2^26*(27*i) by simp only [Y,v,E,residue,offset,Nat.reducePow]; omega,
      show 75053261+387420489*i=75053261+3^15*(27*i) by omega]
  exact liftPath p _

theorem Ys1587 (i : Nat) : Path (Y (s .p1587 i)) 3 (75053261+387420489*i) 1 1 "OEE" := by
  have p : Path 200142029 3 75053261 1 1 "OEE" := by unfold Path; decide +kernel
  rw [show Y (s .p1587 i)=200142029+2^3*(129140163*i) by simp only [Y,s,E,residue,offset,Nat.reducePow]; omega,
      show 75053261+387420489*i=75053261+3^1*(129140163*i) by omega]
  exact liftPath p _

theorem Xv3453 (i : Nat) : Path (X (v .p3453 i)) 24 (72578285+172186884*i) 15 14897771 "OOOOOOOOOOOOOEEOEEEOEEEE" := by
  have p : Path 84860927 24 72578285 15 14897771 "OOOOOOOOOOOOOEEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (v .p3453 i)=84860927+2^24*(12*i) by simp only [X,v,E,residue,offset,Nat.reducePow]; omega,
      show 72578285+172186884*i=72578285+3^15*(12*i) by omega]
  exact liftPath p _

theorem Xs3453 (i : Nat) : Path (X (s .p3453 i)) 1 (72578285+172186884*i) 1 1 "O" := by
  have p : Path 48385523 1 72578285 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (s .p3453 i)=48385523+2^1*(57395628*i) by simp only [X,s,E,residue,offset,Nat.reducePow]; omega,
      show 72578285+172186884*i=72578285+3^1*(57395628*i) by omega]
  exact liftPath p _

theorem Yv3453 (i : Nat) : Path (Y (v .p3453 i)) 23 (435469709+1033121304*i) 14 26738767 "OEOOEOOEOOEOOOOEEEEOOEO" := by
  have p : Path 763748345 23 435469709 14 26738767 "OEOOEOOEOOEOOOOEEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (v .p3453 i)=763748345+2^23*(216*i) by simp only [Y,v,E,residue,offset,Nat.reducePow]; omega,
      show 435469709+1033121304*i=435469709+3^14*(216*i) by omega]
  exact liftPath p _

theorem Ys3453 (i : Nat) : Path (Y (s .p3453 i)) 0 (435469709+1033121304*i) 0 0 "" := by
  have p : Path 435469709 0 435469709 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (s .p3453 i)=435469709+2^0*(1033121304*i) by simp only [Y,s,E,residue,offset,Nat.reducePow]; omega,
      show 435469709+1033121304*i=435469709+3^0*(1033121304*i) by omega]
  exact liftPath p _

theorem pivot (f : Phase) (i : Nat) (ps : Transfer (s f i)) : Transfer (v f i) := by
  intro hx
  have c := (converges_shift _ 24).mpr hx
  cases f with
  | p1587 =>
    rw [(Xv1587 i).1,← (Xs1587 i).1] at c
    have h := (converges_shift _ 3).mpr (ps ((converges_shift _ 1).mp c))
    rw [(Ys1587 i).1,← (Yv1587 i).1] at h
    exact (converges_shift _ _).mp h
  | p3453 =>
    rw [(Xv3453 i).1,← (Xs3453 i).1] at c
    have h := (converges_shift _ 0).mpr (ps ((converges_shift _ 1).mp c))
    rw [(Ys3453 i).1,← (Yv3453 i).1] at h
    exact (converges_shift _ _).mp h

theorem edge (f : Phase) (i t d : Nat) (phase : t%1024=620) (en : B t+1=2^10*d)
    (od : d%2=1) (eq : pivotIndex 10 d=v f i) (ih : LocalIH t) : Transfer (w t) := by
  obtain ⟨_,xv,yv,lt,_⟩ := labels t 10 d (by decide) (by decide) en od
  rw [eq] at xv yv lt
  obtain ⟨ls,rs,es⟩ := eligibility f i
  have pv := pivot f i (ih _ (Nat.lt_trans ls lt) rs es)
  obtain ⟨la,ra,ea⟩ := aBase t 10 d phase (by decide) (by decide) en od
  obtain ⟨l,r⟩ := cut t 10 d (by decide) en od
  rw [← xv] at l
  rw [← yv] at r
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cy := pv c
  rw [← r] at cy
  have ya := ih _ la ra ea ((converges_shift _ 12).mp cy)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact ya

theorem transfer (f : Phase) (j : Nat) (ih : LocalIH (t f j)) : Transfer (w (t f j)) := by
  obtain ⟨phase,en,od,_,eq,_⟩ := producer f j
  exact edge f (iAt f j) (t f j) (d f j) phase en od eq ih
end Base0FirstRupture
