import TailCut34Branch20551
namespace TailPointFilter
open Phase85Unweighted (Prog)
open GapSkewFast103 (AffineFlex)
open GapSeven205Compose (masks)
open JointGate92V7Last22Guard (AvoidGate gateRows)
open Mask167 (clean special)
open PortNightSeparation (oldRows)
open P53Balance (NewDown)
open Rest28Triple (Get)
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem pointAvoid (p : Prog) (t m r : Nat)
    (h : p.a%Nat.gcd p.d m ≠ r%Nat.gcd p.d m) :
    (p.at t)%m ≠ r%m := by
  apply P53Three.affineAvoid (b:=p.a) (s:=p.d) (t:=t)
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]
  exact h

theorem flex (p : Prog) (t : Nat) (h : AffineFlex p.a p.d) :
    AffineFlex (p.at t) 0 := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩
  simp only [AffineFlex,Nat.gcd_zero_left]
  refine ⟨?_,pointAvoid p t 2 0 h1,pointAvoid p t 3 2 h2,
    pointAvoid p t 8192 8191 h3,pointAvoid p t 32 15 h4,pointAvoid p t 2048 1585 h5,
    pointAvoid p t 196608 45 h6,pointAvoid p t 128 103 h7,pointAvoid p t 54 9 h8,
    pointAvoid p t 256 205 h9,pointAvoid p t 512 343 h10,pointAvoid p t 2048 443 h11,
    pointAvoid p t 2048 797 h12,pointAvoid p t 2048 1387 h13,pointAvoid p t 2048 1431 h14,
    pointAvoid p t 2048 1563 h15,pointAvoid p t 2048 1917 h16,pointAvoid p t 2048 683 h17,
    pointAvoid p t 2048 1365 h18,pointAvoid p t 1179648 771 h19⟩
  unfold Prog.at
  omega

theorem rowPoint (p : Prog) (t : Nat) (rows exc : List (Nat×Nat))
    (h : rows.all (fun z=>decide (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2 ∨ z∈exc))=true)
    (e : ∀ z∈exc, (p.at t)%z.2 ≠ z.1%z.2) :
    rows.all (fun z=>decide ((p.at t)%z.2 ≠ z.1%z.2))=true := by
  apply List.all_eq_true.mpr
  intro z hz
  apply decide_eq_true
  rcases of_decide_eq_true (List.all_eq_true.mp h z hz) with dis|hit
  · exact pointAvoid p t z.2 z.1 dis
  · exact e z hit

theorem maskPoint (p : Prog) (t : Nat) (rows exc : List (Nat×Nat))
    (h : rows.all (fun z=>decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1 ∨ z∈exc))=true)
    (e : ∀ z∈exc, (p.at t)%z.1 ≠ z.2%z.1) :
    rows.all (fun z=>decide ((p.at t)%z.1 ≠ z.2%z.1))=true := by
  apply List.all_eq_true.mpr
  intro z hz
  apply decide_eq_true
  rcases of_decide_eq_true (List.all_eq_true.mp h z hz) with dis|hit
  · exact pointAvoid p t z.1 z.2 dis
  · exact e z hit

theorem atom (p : Prog) (t outer : Nat)
    (hf : AffineFlex p.a p.d)
    (hm : masks.all (fun z=>decide ((p.at t)%z.1 ≠ z.2%z.1))=true)
    (hr : p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d)
    (ho : Q19Exact.off ⟨p.at t,0⟩)
    (hc : oldRows.all (fun z=>decide ((p.at t)%z.2 ≠ z.1%z.2))=true)
    (hs : p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2)
    (sep : Q19Exact.separate p)
    (gate : AvoidGate p.a p.d)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (down : NewDown outer (p.at t)) (get : Get outer) :
    Transfer (p.at t) := by
  let q : Prog := ⟨p.at t,0⟩
  have ok : Q19Exact.checkLeaf q := by
    refine ⟨flex p t hf,?_,?_,ho,?_,?_⟩
    · simpa only [q,Nat.gcd_zero_left] using hm
    · simpa only [q,Nat.gcd_zero_left] using pointAvoid p t R107Adaptive.row.d R107Adaptive.row.a hr
    · unfold clean
      apply List.all_eq_true.mpr
      intro z hz
      apply decide_eq_true
      left
      simpa only [q,Nat.gcd_zero_left] using of_decide_eq_true (List.all_eq_true.mp hc z hz)
    · simpa only [q,Nat.gcd_zero_left] using pointAvoid p t special.2 special.1 hs
  have sep' : Q19Exact.separate q := by
    unfold Q19Exact.separate
    apply List.all_eq_true.mpr
    intro z hz
    apply decide_eq_true
    simpa only [q,Nat.gcd_zero_left] using pointAvoid p t z.2 z.1 (of_decide_eq_true (List.all_eq_true.mp sep z hz))
  have g : AvoidGate q.a q.d := by
    apply List.all_eq_true.mpr
    intro z hz
    apply decide_eq_true
    simpa only [q,Nat.gcd_zero_left] using pointAvoid p t z.2 z.1 (of_decide_eq_true (List.all_eq_true.mp gate z hz))
  exact Q19Exact.payExact (p:=q) (w:=0) ok sep' down
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ g get

#print axioms atom
end TailPointFilter
