import ShadowBurdaRational13LowerV2
import TailBudget
import TailEvenCleanDirect
namespace ShadowBurdaRational13HistoricalV4
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaRational13
open P53Balance (newRank weights522 NewDown)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem boundRows : entries.all (fun e => decide (e.base.a≤e.root.a ∧ e.base.d≤e.root.d))=true := by decide +kernel
theorem weight472 : AutoRank.high weights522 472 2048=1 := by decide +kernel
theorem rank472 (s : Nat) : newRank (472+2048*s)≤2*(472+2048*s)+1 := by
  have H := AutoRank.upper weights522 472 2048 s
  rw [weight472] at H
  unfold newRank AutoRank.rank
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*(472+2048*s)+1) H
theorem raw (a : Nat) : 2*a+1≤newRank a := by
  have H := Nat.mul_le_mul_right (2*a+1)
    (AutoRank.baseBound (fun g => decide (a%g.m=g.r)) weights522)
  simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H

theorem lower (e : Row) (em : e∈entries) (t q u w : Nat) (hq : 34≤q)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u) :
    ∃ l : Nat, l%3=2 ∧ 2^56*(472+6144*l)<e.root.at t ∧
      (Transfer (472+6144*l) → Transfer (e.root.at t)) := by
  let z := e.base.at t
  let i := e.root.at t
  have b := of_decide_eq_true (List.all_eq_true.mp boundRows e em)
  have zi : z≤i := Nat.add_le_add b.1 (Nat.mul_le_mul_right t b.2)
  have P : 2^68*3^q≤16^q := by
    have H := Nat.pow_le_pow_right (by decide : 0<4) hq
    have B := Nat.mul_le_mul_right (3^q) H
    change 2^68*3^q≤4^q*3^q at B
    exact Nat.le_trans B (by rw [←Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide : 12≤16) q)
  have H := Nat.mul_le_mul_right u P
  rw [Nat.mul_assoc] at H
  change 13*z=4+16^q*u at E
  have wp : 0<w := by omega
  have small : 2^67*w<z := by omega
  -- q≥6 imposes w≡19 mod81, equivalently 13w≡4 mod81.
  have q4 : 3^q=81*3^(q-4) := by
    rw [show (81:Nat)=3^4 by decide,←Nat.pow_add]; congr 1; omega
  have wr : w%81=19 := by
    rw [q4,Nat.mul_assoc] at R
    omega
  let s := w/81
  have W : w=19+81*s := by unfold s; omega
  let j := 472+2048*s
  have jr : j%2048=472 := by unfold j; omega
  have q5 : 3^q=243*3^(q-5) := by
    rw [show (243:Nat)=3^5 by decide,←Nat.pow_add]; congr 1; omega
  have j3 : j%3=1 := by
    rw [q5,Nat.mul_assoc,W] at R
    unfold j
    omega
  have eq : 81*j+680=2048*w := by rw [W]; unfold j; omega
  have q6 : 3^q=729*3^(q-6) := by
    rw [show (729:Nat)=3^6 by decide,←Nat.pow_add]; congr 1; omega
  let l := s/3
  have S : s=3*l := by
    have D : s%3=0 := by unfold j at j3; omega
    unfold l; omega
  have J : j=472+6144*l := by unfold j; rw [S]; omega
  have L3 : l%3=2 := by
    rw [q6,Nat.mul_assoc,W,S] at R
    omega
  have margin : 2^56*j<i := by omega
  have L := eqConv ⟨1418,6144⟩ ⟨19,81⟩ 11 0 (by decide +kernel) s
  have rr := eqConv ⟨12764,55296⟩ ⟨505,2187⟩ 11 0 (by decide +kernel) s
  dsimp only [Prog.at] at L rr
  have LL : Converges (3*j+2) ↔ Converges w := by
    rw [W]
    rw [show 3*j+2=1418+6144*s by unfold j; omega]
    exact L
  have RR : Converges (27*j+20) ↔ Converges (27*w-8) := by
    rw [W]
    have a1 : 27*j+20=12764+55296*s := by unfold j; omega
    have a2 : 27*(19+81*s)-8=505+2187*s := by omega
    rw [a1,a2]
    exact rr
  have check := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at check
  have XL := eqConv (xp e.root) e.base e.k 0 check.1.1.1 t
  have YL := eqConv (yp e.root) (large e.base) e.k 0 check.1.1.2 t
  rw [xp_at] at XL
  rw [yp_at] at YL
  have pos := (of_decide_eq_true check.1.2).1
  have lg : (large e.base).at t=27*(e.base.at t)-8 := by
    simp only [large,Prog.at]; rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [lg] at YL
  obtain ⟨nx,ny⟩ := normalize q z u w E R
  refine ⟨l,L3,by rw [←J]; exact margin,?_⟩
  intro pay hx
  rw [←J] at pay
  exact YL.mpr (ny.mpr (RR.mp (pay (LL.mpr (nx.mp (XL.mp hx))))))


open Rest28Triple (Get)
open TailEvenCleanDirect (Clean)
open Base0Variable620 (Path)
private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem eight (m : Nat)
    (p0 : Transfer (177+192*m)) (p1 : Transfer (614373+663552*m))
    (p2 : Transfer (76795+82944*m)) (p3 : Transfer (68253+73728*m))
    (p4 : Transfer (91003+98304*m)) (p5 : Transfer (45499+49152*m))
    (p6 : Transfer (90969+98304*m)) (p7 : Transfer (2131+2304*m)) : Transfer (88+96*m) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r88_96L0 m) (Base0Rank1_128.r88_96R0 m) hx)
  have h1 := p1 (transport (Base0Rank1_128.r88_96L1 m) (Base0Rank1_128.r88_96R1 m) h0)
  have h2 := p2 (transport (Base0Rank1_128.r88_96L2 m) (Base0Rank1_128.r88_96R2 m) h1)
  have h3 := p3 (transport (Base0Rank1_128.r88_96L3 m) (Base0Rank1_128.r88_96R3 m) h2)
  have h4 := p4 (transport (Base0Rank1_128.r88_96L4 m) (Base0Rank1_128.r88_96R4 m) h3)
  have h5 := p5 (transport (Base0Rank1_128.r88_96L5 m) (Base0Rank1_128.r88_96R5 m) h4)
  have h6 := p6 (transport (Base0Rank1_128.r88_96L6 m) (Base0Rank1_128.r88_96R6 m) h5)
  have h7 := p7 (transport (Base0Rank1_128.r88_96L7 m) (Base0Rank1_128.r88_96R7 m) h6)
  exact transport (Base0Rank1_128.r88_96L8 m) (Base0Rank1_128.r88_96R8 m) h7

theorem price (a l k : Nat) (size : 2^56*(472+6144*l)<a)
    (bound : 2*k+1≤6943*(2*(472+6144*l)+1)) : NewDown a k := by
  have hi := Nat.mul_le_mul_right (2*k+1) (TailSlack512.weightBound k)
  have raw := raw a
  change newRank k≤2^36*(2*k+1) at hi
  unfold NewDown
  omega
theorem pay (a b t : Nat) (safe : ShadowBurdaGenericCheck.check b=true)
    (h3 : (ShadowBurdaGenericFreshV2.a b t)%3≠2) (h54 : (ShadowBurdaGenericFreshV2.a b t)%54≠9)
    (down : NewDown a (ShadowBurdaGenericFreshV2.a b t)) (get : Get a) :
    Transfer (ShadowBurdaGenericFreshV2.a b t) := by
  have n := ShadowBurdaGenericFreshV2.net b t (ShadowBurdaGenericCheck.sound b safe) h3 h54
  apply get _ n.1 _ down
  intro old
  rcases old with old|⟨v,_,eq⟩
  · apply n.2.1
    repeat first | exact old | apply Or.inl
  · apply ShadowBurdaGenericFreshV2.off b t 1021 (ShadowBurdaGenericCheck.sound b safe) (by decide)
    rw [eq]
    unfold Rest28Shadow34.a Rest28Shadow34.ad
    omega

theorem fourPaid (a l : Nat) (L3 : l%3=2) (size : 2^56*(472+6144*l)<a)
    (get : Get a)
    (p2 : Transfer (408571+5308416*l))
    (p4 : Transfer (484219+6291456*l))
    (p5 : Transfer (242107+3145728*l))
    (p7 : Transfer (11347+147456*l)) : Transfer (472+6144*l) := by
  have p0 : Transfer (945+12288*l) := by
    have eq : 945+12288*l=ShadowBurdaGenericFreshV2.a 945 (0+6*l) := by unfold ShadowBurdaGenericFreshV2.a; omega
    rw [eq]
    apply pay a 945 _ (by decide +kernel) (by rw [←eq]; omega) (by rw [←eq]; omega) _ get
    rw [←eq]
    exact price a l _ size (by omega)
  have p1 : Transfer (3268581+42467328*l) := by
    have eq : 3268581+42467328*l=ShadowBurdaGenericFreshV2.a 2021 (1595+20736*l) := by unfold ShadowBurdaGenericFreshV2.a; omega
    rw [eq]
    apply pay a 2021 _ (by decide +kernel) (by rw [←eq]; omega) (by rw [←eq]; omega) _ get
    rw [←eq]
    exact price a l _ size (by omega)
  have p3 : Transfer (363165+4718592*l) := by
    have eq : 363165+4718592*l=ShadowBurdaGenericFreshV2.a 669 (177+2304*l) := by unfold ShadowBurdaGenericFreshV2.a; omega
    rw [eq]
    apply pay a 669 _ (by decide +kernel) (by rw [←eq]; omega) (by rw [←eq]; omega) _ get
    rw [←eq]
    exact price a l _ size (by omega)
  have p6 : Transfer (484185+6291456*l) := by
    have eq : 484185+6291456*l=ShadowBurdaGenericFreshV2.a 857 (236+3072*l) := by unfold ShadowBurdaGenericFreshV2.a; omega
    rw [eq]
    apply pay a 857 _ (by decide +kernel) (by rw [←eq]; omega) (by rw [←eq]; omega) _ get
    rw [←eq]
    exact price a l _ size (by omega)

  rw [show 472+6144*l=88+96*(4+64*l) by omega]
  apply eight (4+64*l)
  · rw [show 177+192*(4+64*l)=945+12288*l by omega]; exact p0
  · rw [show 614373+663552*(4+64*l)=3268581+42467328*l by omega]; exact p1
  · rw [show 76795+82944*(4+64*l)=408571+5308416*l by omega]; exact p2
  · rw [show 68253+73728*(4+64*l)=363165+4718592*l by omega]; exact p3
  · rw [show 91003+98304*(4+64*l)=484219+6291456*l by omega]; exact p4
  · rw [show 45499+49152*(4+64*l)=242107+3145728*l by omega]; exact p5
  · rw [show 90969+98304*(4+64*l)=484185+6291456*l by omega]; exact p6
  · rw [show 2131+2304*(4+64*l)=11347+147456*l by omega]; exact p7
end ShadowBurdaRational13HistoricalV4
