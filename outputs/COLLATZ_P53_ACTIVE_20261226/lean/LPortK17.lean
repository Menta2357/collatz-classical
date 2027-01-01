import CollatzResidualBase0Rank0P53K17J22Mature
namespace LPortK17
open CollatzResidualBase0Rank0P53K17J22Mature (Cut Remaining0)
open Mask167 RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (Live NewDown weights522)
open Phase85Unweighted
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def org (t : Nat) := 1514572135265484187815+3029143697736276639744*t
def mid : Prog := ⟨54709504911025734905,109418989131512359209⟩
def hi : Prog := ⟨164128514733077204717,328256967394537077627⟩
def Guard (t : Nat) := ∃ s, t=13790+26244*s
def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := CollatzResidualBase0Rank0P53K17J22Mature.Cut i ∨ Extra i
def Union (i : Nat) := LTwoK17.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact LTwoK17.residue old
  · unfold org
    omega

def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i → i%2048≠1021 →
  NewDown a i → Transfer i

def orig : Prog := ⟨1514572135265484187815,3029143697736276639744⟩
def B : Prog := ⟨95952240245059035091,191904444202025484288⟩
def I : Prog := ⟨269561300441537591005,539122498937926189056⟩
def J : Prog := ⟨4211895319399024851,8423789045905096704⟩
def P : Prog := ⟨42645440108915126709,85290864089789104128⟩

theorem pay {s : Nat} {p : Prog} (h : Var167.checkLeaf (49,64) p)
    (price : AutoRank.check weights522
      ⟨1514572135265484187815,3029143697736276639744,p.a,p.d⟩ = true)
    (out : ¬Union (p.at s)) (off : p.at s%2048≠1021) (get : Get (org s)) : Transfer (p.at s) := by
  apply Var167.port h
  intro i live old eq _
  subst i
  apply get _ live old out off
  rw [show org s=1514572135265484187815+
      3029143697736276639744*s by unfold org; omega]
  exact AutoRank.sound weights522
    ⟨1514572135265484187815,3029143697736276639744,p.a,p.d⟩ price s

private theorem outside_B (s : Nat) : ¬Union (B.at s) := by
  intro h
  have hh := residue h
  dsimp [B,Prog.at] at hh
  omega
private theorem outside_I (s : Nat) : ¬Union (I.at s) := by
  intro h
  have hh := residue h
  dsimp [I,Prog.at] at hh
  omega
private theorem outside_J (s : Nat) : ¬Union (J.at s) := by
  intro h
  have hh := residue h
  dsimp [J,Prog.at] at hh
  omega
private theorem outside_P (s : Nat) : ¬Union (P.at s) := by
  intro h
  have hh := residue h
  dsimp [P,Prog.at] at hh
  omega

def H : Prog := ⟨93386659532063551485,186773283746309210112⟩
private theorem outside_H (s : Nat) : ¬Union (H.at s) := by
  intro h
  have hh := residue h
  dsimp [H,Prog.at] at hh
  omega

theorem phase {i : Nat} (h : LTwoK17.Union i) : i%2048=167 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact LTwoK17.phase old
  · unfold LTwoK17.org
    omega



def L : Prog := ⟨44666526051070184705919,85002596691653613846528⟩
theorem payL (s : Nat)  (get : Get (org (13790+26244*s))) : Transfer (L.at s) := by
  have supply : LiveNow (L.at s) → ¬Joint1001.Candidate (L.at s) → Transfer (L.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [L,Prog.at] at hh
        omega
      · dsimp [L,Prog.at,org] at e
        omega
    · dsimp [L,Prog.at]; omega
    · rw [show org (13790+26244*s)=41773406163918520346257575+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨41773406163918520346257575,79496847203390844133441536,44666526051070184705919,85002596691653613846528⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : L.at (0+1*w) = (⟨44666526051070184705919,85002596691653613846528⟩ : Prog).at w := by dsimp [L,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨44666526051070184705919,85002596691653613846528⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

def N : Prog := ⟨84796608050078553777643,161372117156811157536768⟩
theorem payN (s : Nat)  (get : Get (org (13790+26244*s))) : Transfer (N.at s) := by
  have supply : LiveNow (N.at s) → ¬Joint1001.Candidate (N.at s) → Transfer (N.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [N,Prog.at] at hh
        omega
      · dsimp [N,Prog.at,org] at e
        omega
    · dsimp [N,Prog.at]; omega
    · rw [show org (13790+26244*s)=41773406163918520346257575+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨41773406163918520346257575,79496847203390844133441536,84796608050078553777643,161372117156811157536768⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : N.at (0+1*w) = (⟨84796608050078553777643,161372117156811157536768⟩ : Prog).at w := by dsimp [N,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨84796608050078553777643,161372117156811157536768⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

def T : Prog := ⟨4889799715575281759781477,9305529439445841837293568⟩
theorem payT (s : Nat)  (get : Get (org (13790+26244*s))) : Transfer (T.at s) := by
  have supply : LiveNow (T.at s) → ¬Joint1001.Candidate (T.at s) → Transfer (T.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [T,Prog.at] at hh
        omega
      · dsimp [T,Prog.at,org] at e
        omega
    · dsimp [T,Prog.at]; omega
    · rw [show org (13790+26244*s)=41773406163918520346257575+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨41773406163918520346257575,79496847203390844133441536,4889799715575281759781477,9305529439445841837293568⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : T.at (0+1*w) = (⟨4889799715575281759781477,9305529439445841837293568⟩ : Prog).at w := by dsimp [T,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨4889799715575281759781477,9305529439445841837293568⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

def R : Prog := ⟨3094326382512482988611691,5888655348399321787662336⟩
theorem payR (s : Nat)  (get : Get (org (13790+26244*s))) : Transfer (R.at s) := by
  have supply : LiveNow (R.at s) → ¬Joint1001.Candidate (R.at s) → Transfer (R.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [R,Prog.at] at hh
        omega
      · dsimp [R,Prog.at,org] at e
        omega
    · dsimp [R,Prog.at]; omega
    · rw [show org (13790+26244*s)=41773406163918520346257575+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨41773406163918520346257575,79496847203390844133441536,3094326382512482988611691,5888655348399321787662336⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : R.at (0+1*w) = (⟨3094326382512482988611691,5888655348399321787662336⟩ : Prog).at w := by dsimp [R,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨3094326382512482988611691,5888655348399321787662336⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

theorem bridge (t : Nat) (g : Guard t) (get : Get (org t)) :
    Converges (3*orig.at t+2) → Converges (hi.at t) := by
  obtain ⟨s,rfl⟩ := g
  have hh : Transfer (H.at (13790+26244*s)) := pay (by decide +kernel) (by decide +kernel) (outside_H _) (by dsimp [H,Prog.at]; omega) get
  have rr := payR s get
  have tt := payT s get
  have link := shift_meet (yp T) 54 (xp R) 47 (by decide +kernel) s
  rw [yp_at,xp_at] at link
  have c := shift_meet (yp R) 47 (xp ⟨2575696969521136070995965,4901678058638138910179328⟩) 61 (by decide +kernel) s
  have e := shift_meet (yp H) 61 hi 0 (by decide +kernel) (13790+26244*s)
  rw [xp_at,yp_at] at c
  rw [yp_at] at e
  rw [show (⟨2575696969521136070995965,4901678058638138910179328⟩ : Prog).at s = H.at (13790+26244*s) by dsimp [H,Prog.at]; omega] at c
  have ll := payL s get
  have nn := payN s get
  have a := shift_meet (xp ⟨41773406163918520346257575,79496847203390844133441536⟩) 46 (xp L) 71 (by decide +kernel) s
  have b := shift_meet (yp L) 71 (xp N) 64 (by decide +kernel) s
  have f := shift_meet (yp N) 64 (xp T) 54 (by decide +kernel) s
  rw [xp_at,xp_at] at a
  rw [yp_at,xp_at] at b f
  rw [show (⟨41773406163918520346257575,79496847203390844133441536⟩ : Prog).at s = orig.at (13790+26244*s) by dsimp [orig,Prog.at]; omega] at a
  exact fun h => e (hh (c (rr (link (tt (f (nn (b (ll (a h))))))))))
theorem route (s : Nat) (g : Guard s) (get : Get (org s)) : Transfer (org s) := by
  have bb : Transfer (B.at s) := pay (by decide +kernel) (by decide +kernel) (outside_B s) (by dsimp [B,Prog.at]; omega) get
  have ii : Transfer (I.at s) := pay (by decide +kernel) (by decide +kernel) (outside_I s) (by dsimp [I,Prog.at]; omega) get
  have jj : Transfer (J.at s) := pay (by decide +kernel) (by decide +kernel) (outside_J s) (by dsimp [J,Prog.at]; omega) get
  have pp : Transfer (P.at s) := pay (by decide +kernel) (by decide +kernel) (outside_P s) (by dsimp [P,Prog.at]; omega) get
  have r := shift_meet hi 0 (xp B) 23 (by decide +kernel) s
  have iy := shift_meet (yp B) 23 (xp I) 34 (by decide +kernel) s
  have rj := shift_meet (yp I) 34 (xp J) 28 (by decide +kernel) s
  have jp := shift_meet (yp J) 28 (xp P) 25 (by decide +kernel) s
  have pend := shift_meet (yp P) 25 (yp orig) 46 (by decide +kernel) s
  rw [xp_at] at r iy rj jp
  rw [yp_at] at iy rj jp pend
  rw [yp_at] at pend
  rw [show org s=orig.at s by rfl]
  exact fun h => pend (pp (jp (jj (rj (ii (iy (bb (r (bridge s g get h)))))))))

theorem priced (s : Nat) (g : Guard s) (ih : Below (org s)) : Transfer (org s) :=
  route s g (fun i l _ _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(131072+262144*t))).1
  rw [show LR167.a (2+81*(131072+262144*t)) = org t by dsimp [org,LR167.a]; omega] at f
  exact f


theorem active_iff : Remaining0 ↔ Rest Candidate := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨t,rfl,g⟩ := h
      apply route t g
      intro j lj old off ph _
      apply rem j lj
      rintro (((c|j22)|p20|p28)|e)
      · rcases LTwoK17.splitAll c with a|b
        · exact old a
        · exact off (.inl b)
      · exact ph (LTwoK17.phaseJ j22)
      · obtain ⟨w,rfl⟩ := p20
        apply ph
        unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad
        omega
      · obtain ⟨w,_,rfl⟩ := p28
        apply ph
        unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad
        omega
      · exact off (.inr e)
    · exact rem i live (fun e => e.elim out h)
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬CollatzResidualBase0Rank0P53K17J22Mature.Cut i ∧ Candidate i) ↔ Extra i ∧ ¬CollatzResidualBase0Rank0P53K17J22Mature.Cut i := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact ⟨h,out⟩
  · rintro ⟨⟨t,rfl,g⟩,out⟩
    exact ⟨fresh t,out,.inr ⟨t,rfl,g⟩⟩
end LPortK17
