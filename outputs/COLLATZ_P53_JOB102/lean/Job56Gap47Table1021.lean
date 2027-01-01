import Job56Gap47Refine1021
namespace Gap47Table1021
open Gap47Bank1021 Gap47Refine1021
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

structure Entry where
  row : Row
  modulus : Nat
  allowed : List Nat
deriving DecidableEq

def E53 : Entry := ⟨row53,32,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31]⟩
def E43 : Entry := ⟨row43,32,[0,1,2,4,5,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31]⟩
def E109 : Entry := ⟨row109,8,[0,1,2,3,5,6,7]⟩
def E91 : Entry := ⟨row91,8,[0,1,2,3,6,7]⟩
def bank : List Entry := [E53,E43,E109,E91]
def row (e : Entry) (c : Nat) : Row := split e.row c e.modulus
def check (e : Entry) : Bool := e.allowed.all (fun c => decide (OK (row e c)))
theorem table : bank.all check=true := by decide +kernel
theorem count : (bank.map (fun e => e.allowed.length)).sum=71 := by decide
theorem certified (e : Entry) (he : e∈bank) (c : Nat) (hc : c∈e.allowed) : OK (row e c) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table e he) c hc)
def origin (e : Entry) (c u : Nat) := Q19Second.org (t (row e c) u)
theorem paid (e : Entry) (he : e∈bank) (c : Nat) (hc : c∈e.allowed) (u : Nat) (get : Get (origin e c u)) :
    Transfer (origin e c u) :=
  Gap47Bank1021.paid (row e c) u (certified e he c hc) get
end Gap47Table1021
