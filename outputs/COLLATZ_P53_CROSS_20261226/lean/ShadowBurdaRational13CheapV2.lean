import ShadowBurdaRational13HistoricalCRTV2
namespace ShadowBurdaRational13CheapV2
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

theorem lower (e : Row) (em : e∈entries) (t q u w : Nat) (hq : 9≤q)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u) :
    ∃ l : Nat, l%3=2 ∧ 40000*(472+6144*l)<e.root.at t ∧
      (Transfer (472+6144*l) → Transfer (e.root.at t)) := by
  let z := e.base.at t
  let i := e.root.at t
  have b := of_decide_eq_true (List.all_eq_true.mp boundRows e em)
  have zi : z≤i := Nat.add_le_add b.1 (Nat.mul_le_mul_right t b.2)
  have P : 2^21*3^q≤16^q := by
    have H : q=9+(q-9) := by omega
    calc
      2^21*3^q=2^21*(3^9*3^(q-9)) := by
        have e3 := congrArg (fun n : Nat => (3:Nat)^n) H
        change (3:Nat)^q=3^(9+(q-9)) at e3
        rw [Nat.pow_add] at e3
        rw [e3]
      _ = (2^21*3^9)*3^(q-9) := by rw [Nat.mul_assoc]
      _ ≤ 16^9*3^(q-9) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 16^9*16^(q-9) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 16^q := by rw [←Nat.pow_add,←H]
  have H := Nat.mul_le_mul_right u P
  rw [Nat.mul_assoc] at H
  change 13*z=4+16^q*u at E
  have wp : 0<w := by omega
  have small : 2^20*w<z := by omega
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
  have margin : 40000*j<i := by omega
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
open JointGate92V7Last22Guard (AvoidGate)
theorem price (p : Prog) (t a l : Nat) (size : 40000*(472+6144*l)<a)
    (bound : 2*p.at t+1≤6943*(2*(472+6144*l)+1))
    (wt : AutoRank.high weights522 p.a p.d=1) : NewDown a (p.at t) := by
  have H := AutoRank.upper weights522 p.a p.d t
  rw [wt] at H
  have hi := Nat.mul_le_mul_right (2*p.at t+1) H
  rw [Nat.one_mul] at hi
  change newRank (p.at t)≤2*p.at t+1 at hi
  have lo := raw a
  unfold NewDown
  omega

theorem allEight (a l : Nat) (L3 : l%3=2) (size : 40000*(472+6144*l)<a)
    (get : Get a) : Transfer (472+6144*l) := by
  let k := l/3
  have E : l=2+3*k := by unfold k; omega
  have p0 : Transfer (945+12288*l) := by
    let P : Prog := ⟨25521,36864⟩
    rw [show 945+12288*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p1 : Transfer (3268581+42467328*l) := by
    let P : Prog := ⟨88203237,127401984⟩
    rw [show 3268581+42467328*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p2 : Transfer (408571+5308416*l) := by
    let P : Prog := ⟨11025403,15925248⟩
    rw [show 408571+5308416*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p3 : Transfer (363165+4718592*l) := by
    let P : Prog := ⟨9800349,14155776⟩
    rw [show 363165+4718592*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p4 : Transfer (484219+6291456*l) := by
    let P : Prog := ⟨13067131,18874368⟩
    rw [show 484219+6291456*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have b5 : Transfer (121053+1572864*l) := by
    let P : Prog := ⟨3266781,4718592⟩
    rw [show 121053+1572864*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p6 : Transfer (484185+6291456*l) := by
    let P : Prog := ⟨13067097,18874368⟩
    rw [show 484185+6291456*l=P.at k by simp only [P,Prog.at]; omega]
    apply Q19Exact.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p7 : Transfer (11347+147456*l) := by
    let P : Prog := ⟨306259,442368⟩
    rw [show 11347+147456*l=P.at k by simp only [P,Prog.at]; omega]
    apply ShadowBurdaRational13Historical1107.payExact (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
      (ShadowBurdaRational13Historical1107.guardOff k)
      (ShadowBurdaRational13Historical1107.adaptiveOff k)
      (ShadowBurdaRational13Historical1107.nineOff k)
    exact price P k a l size (by simp only [P,Prog.at]; omega) (by decide +kernel)

  have p5 : Transfer (242107+3145728*l) := by
    rw [show 242107+3145728*l=Base0A11443.a (118+1536*l) by unfold Base0A11443.a; omega]
    apply Base0A11443.transferViaB
    rw [show Base0A11443.b (118+1536*l)=121053+1572864*l by unfold Base0A11443.b; omega]
    exact b5
  rw [show 472+6144*l=88+96*(4+64*l) by omega]
  apply ShadowBurdaRational13HistoricalV4.eight (4+64*l)
  · rw [show 177+192*(4+64*l)=945+12288*l by omega]; exact p0
  · rw [show 614373+663552*(4+64*l)=3268581+42467328*l by omega]; exact p1
  · rw [show 76795+82944*(4+64*l)=408571+5308416*l by omega]; exact p2
  · rw [show 68253+73728*(4+64*l)=363165+4718592*l by omega]; exact p3
  · rw [show 91003+98304*(4+64*l)=484219+6291456*l by omega]; exact p4
  · rw [show 45499+49152*(4+64*l)=242107+3145728*l by omega]; exact p5
  · rw [show 90969+98304*(4+64*l)=484185+6291456*l by omega]; exact p6
  · rw [show 2131+2304*(4+64*l)=11347+147456*l by omega]; exact p7

theorem allPaid (e : Row) (em : e∈entries) (t q u w : Nat) (hq : 9≤q)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u)
    (get : Get (e.root.at t)) : Transfer (e.root.at t) := by
  obtain ⟨l,L3,size,pay⟩ := lower e em t q u w hq E R
  exact pay (allEight _ l L3 size get)
end ShadowBurdaRational13CheapV2
