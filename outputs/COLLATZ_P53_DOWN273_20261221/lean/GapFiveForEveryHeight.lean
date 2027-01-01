import GapFiveSelectorExist
import GapFiveAdaptiveCover
namespace GapFiveForEveryHeight
open CollatzCharacterBridge.CoberturaInverted
open Salida545875 (Restricted)
set_option maxHeartbeats 150000000

private theorem exitDepth (h d v l rho : Nat) (he : 9^h*d=rho+2^l*v)
    (hl : 2≤l) (hr : rho%4=2) : d%4=2 := by
  have pow9 : (9:Nat)^h%4=1 := by rw [Nat.pow_mod]; simp
  have e : l=(l-2)+2 := by omega
  have four : (2:Nat)^l=4*2^(l-2) := by
    conv => lhs; rw [e,Nat.pow_add]
    change 2^(l-2)*4=4*2^(l-2)
    ac_rfl
  have hh := congrArg (fun x : Nat => x%4) he
  change (9^h*d)%4=(rho+2^l*v)%4 at hh
  rw [Nat.mul_mod,pow9,Nat.one_mul,Nat.mod_mod,four,Nat.mul_assoc,Nat.add_mul_mod_self_left,hr] at hh
  exact hh

theorem exit3m32 (k : Nat) :
    ∃ r : Nat, r<2^(3*k+5) ∧ ∀ z : Nat,
      let t := r+2^(3*k+5)*z
      (∃ d : Nat, d%4=2 ∧ 249322817956833+617673396283947*(2013+4608*t)=8^(k+3)*d) ∧
      (Restricted (441181204590203786323+1009714565912092213248*t) → Transfer (441181204590203786323+1009714565912092213248*t)) := by
  obtain ⟨r,rr,hr⟩ := GapFiveSelectorExist.every 2428956776440512 5559060566555523 k 5 26
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r,rr,?_⟩
  intro z
  let t := r+2^(3*k+5)*z
  obtain ⟨d,v,hd,e,he⟩ := hr z
  have e' : 249322817956833+617673396283947*(2013+4608*t)=8^(k+3)*d := by
    change 512*(2428956776440512+5559060566555523*t)=8^(k+3)*d at e
    calc
      _ = 512*(2428956776440512+5559060566555523*t) := by omega
      _ = _ := e
  have dep := exitDepth (k+3) d v 5 26 he (by decide) (by decide)
  refine ⟨⟨d,dep,e'⟩,?_⟩
  intro ih
  exact GapFiveAdaptiveCover.cover3 t (k+3) d
    ⟨hd,e',Or.inl ⟨v,he⟩⟩ ih
#print axioms exit3m32

theorem exit3m64 (k : Nat) :
    ∃ r : Nat, r<2^(3*k+6) ∧ ∀ z : Nat,
      let t := r+2^(3*k+6)*z
      (∃ d : Nat, d%4=2 ∧ 249322817956833+617673396283947*(2013+4608*t)=8^(k+3)*d) ∧
      (Restricted (441181204590203786323+1009714565912092213248*t) → Transfer (441181204590203786323+1009714565912092213248*t)) := by
  obtain ⟨r,rr,hr⟩ := GapFiveSelectorExist.every 2428956776440512 5559060566555523 k 6 18
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r,rr,?_⟩
  intro z
  let t := r+2^(3*k+6)*z
  obtain ⟨d,v,hd,e,he⟩ := hr z
  have e' : 249322817956833+617673396283947*(2013+4608*t)=8^(k+3)*d := by
    change 512*(2428956776440512+5559060566555523*t)=8^(k+3)*d at e
    calc
      _ = 512*(2428956776440512+5559060566555523*t) := by omega
      _ = _ := e
  have dep := exitDepth (k+3) d v 6 18 he (by decide) (by decide)
  refine ⟨⟨d,dep,e'⟩,?_⟩
  intro ih
  exact GapFiveAdaptiveCover.cover3 t (k+3) d
    ⟨hd,e',Or.inr ⟨v,he⟩⟩ ih
#print axioms exit3m64

theorem exit26m32 (k : Nat) :
    ∃ r : Nat, r<2^(3*k+5) ∧ ∀ z : Nat,
      let t := r+2^(3*k+5)*z
      (∃ d : Nat, d%4=2 ∧ 249322817956833+617673396283947*(4061+13824*t)=8^(k+3)*d) ∧
      (Restricted (889943233884466992211+3029143697736276639744*t) → Transfer (889943233884466992211+3029143697736276639744*t)) := by
  obtain ⟨r,rr,hr⟩ := GapFiveSelectorExist.every 4899650361576300 16677181699666569 k 5 26
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r,rr,?_⟩
  intro z
  let t := r+2^(3*k+5)*z
  obtain ⟨d,v,hd,e,he⟩ := hr z
  have e' : 249322817956833+617673396283947*(4061+13824*t)=8^(k+3)*d := by
    change 512*(4899650361576300+16677181699666569*t)=8^(k+3)*d at e
    calc
      _ = 512*(4899650361576300+16677181699666569*t) := by omega
      _ = _ := e
  have dep := exitDepth (k+3) d v 5 26 he (by decide) (by decide)
  refine ⟨⟨d,dep,e'⟩,?_⟩
  intro ih
  exact GapFiveAdaptiveCover.cover26 t (k+3) d
    ⟨hd,e',Or.inl ⟨v,he⟩⟩ ih
#print axioms exit26m32

theorem exit26m64 (k : Nat) :
    ∃ r : Nat, r<2^(3*k+6) ∧ ∀ z : Nat,
      let t := r+2^(3*k+6)*z
      (∃ d : Nat, d%4=2 ∧ 249322817956833+617673396283947*(4061+13824*t)=8^(k+3)*d) ∧
      (Restricted (889943233884466992211+3029143697736276639744*t) → Transfer (889943233884466992211+3029143697736276639744*t)) := by
  obtain ⟨r,rr,hr⟩ := GapFiveSelectorExist.every 4899650361576300 16677181699666569 k 6 18
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r,rr,?_⟩
  intro z
  let t := r+2^(3*k+6)*z
  obtain ⟨d,v,hd,e,he⟩ := hr z
  have e' : 249322817956833+617673396283947*(4061+13824*t)=8^(k+3)*d := by
    change 512*(4899650361576300+16677181699666569*t)=8^(k+3)*d at e
    calc
      _ = 512*(4899650361576300+16677181699666569*t) := by omega
      _ = _ := e
  have dep := exitDepth (k+3) d v 6 18 he (by decide) (by decide)
  refine ⟨⟨d,dep,e'⟩,?_⟩
  intro ih
  exact GapFiveAdaptiveCover.cover26 t (k+3) d
    ⟨hd,e',Or.inr ⟨v,he⟩⟩ ih
#print axioms exit26m64

theorem exit60m32 (k : Nat) :
    ∃ r : Nat, r<2^(3*k+5) ∧ ∀ z : Nat,
      let t := r+2^(3*k+5)*z
      (∃ d : Nat, d%4=2 ∧ 249322817956833+617673396283947*(23517+41472*t)=8^(k+3)*d) ∧
      (Restricted (5153182512179967448147+9087431093208829919232*t) → Transfer (5153182512179967448147+9087431093208829919232*t)) := by
  obtain ⟨r,rr,hr⟩ := GapFiveSelectorExist.every 28371239420366286 50031545098999707 k 5 26
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r,rr,?_⟩
  intro z
  let t := r+2^(3*k+5)*z
  obtain ⟨d,v,hd,e,he⟩ := hr z
  have e' : 249322817956833+617673396283947*(23517+41472*t)=8^(k+3)*d := by
    change 512*(28371239420366286+50031545098999707*t)=8^(k+3)*d at e
    calc
      _ = 512*(28371239420366286+50031545098999707*t) := by omega
      _ = _ := e
  have dep := exitDepth (k+3) d v 5 26 he (by decide) (by decide)
  refine ⟨⟨d,dep,e'⟩,?_⟩
  intro ih
  exact GapFiveAdaptiveCover.cover60 t (k+3) d
    ⟨hd,e',Or.inl ⟨v,he⟩⟩ ih
#print axioms exit60m32

theorem exit60m64 (k : Nat) :
    ∃ r : Nat, r<2^(3*k+6) ∧ ∀ z : Nat,
      let t := r+2^(3*k+6)*z
      (∃ d : Nat, d%4=2 ∧ 249322817956833+617673396283947*(23517+41472*t)=8^(k+3)*d) ∧
      (Restricted (5153182512179967448147+9087431093208829919232*t) → Transfer (5153182512179967448147+9087431093208829919232*t)) := by
  obtain ⟨r,rr,hr⟩ := GapFiveSelectorExist.every 28371239420366286 50031545098999707 k 6 18
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r,rr,?_⟩
  intro z
  let t := r+2^(3*k+6)*z
  obtain ⟨d,v,hd,e,he⟩ := hr z
  have e' : 249322817956833+617673396283947*(23517+41472*t)=8^(k+3)*d := by
    change 512*(28371239420366286+50031545098999707*t)=8^(k+3)*d at e
    calc
      _ = 512*(28371239420366286+50031545098999707*t) := by omega
      _ = _ := e
  have dep := exitDepth (k+3) d v 6 18 he (by decide) (by decide)
  refine ⟨⟨d,dep,e'⟩,?_⟩
  intro ih
  exact GapFiveAdaptiveCover.cover60 t (k+3) d
    ⟨hd,e',Or.inr ⟨v,he⟩⟩ ih
#print axioms exit60m64
end GapFiveForEveryHeight
