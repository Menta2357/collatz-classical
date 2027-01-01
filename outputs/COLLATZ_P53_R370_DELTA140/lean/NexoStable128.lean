import NexoSkip113
namespace NexoFree121
open NexoMatch42 NexoPhysical44 CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
def w (z : Nat) := 2^64*z+14554241653716343095
def idxA (n z : Nat) := (src n).1*w z+(src n).2
theorem physical (n z : Nat) (hn : n<824) :
    orbit (X (idxA n z)) (ticks n) = Y (label w (n+1) z) := by
  have ok := List.all_eq_true.mp NexoChain45.full n (List.mem_range'.mpr ⟨n,hn,by simp⟩)
  simp only [valid,decide_eq_true_eq] at ok
  exact NexoPhysical44.lift (src n) (row (n+1)) (ticks n) _ (w z) ok.1 ok.2.1 ok.2.2
def slopes (p : Nat × Nat × Nat) := decide (((row p.1).1*2^64)%2^p.2.1=0)
theorem sub0 : NexoSync112.b0.all slopes=true := by decide +kernel
theorem sub1 : NexoSync112.b1.all slopes=true := by decide +kernel
theorem sub2 : NexoSync112.b2.all slopes=true := by decide +kernel
theorem sub3 : NexoSync112.b3.all slopes=true := by decide +kernel
theorem sub4 : NexoSync112.b4.all slopes=true := by decide +kernel
theorem sub5 : NexoSync112.b5.all slopes=true := by decide +kernel
theorem sub6 : NexoSync112.b6.all slopes=true := by decide +kernel
theorem sub7 : NexoSync112.b7.all slopes=true := by decide +kernel
theorem sub8 : NexoSync112.b8.all slopes=true := by decide +kernel
theorem sub9 : NexoSync112.b9.all slopes=true := by decide +kernel
theorem sub10 : NexoSync112.b10.all slopes=true := by decide +kernel
theorem sub11 : NexoSync112.b11.all slopes=true := by decide +kernel
theorem sub12 : NexoSync112.b12.all slopes=true := by decide +kernel
theorem sub13 : NexoSync112.b13.all slopes=true := by decide +kernel
theorem sub14 : NexoSync112.b14.all slopes=true := by decide +kernel
theorem sub15 : NexoSync112.b15.all slopes=true := by decide +kernel
theorem sub16 : NexoSync112.b16.all slopes=true := by decide +kernel
theorem sub17 : NexoSync112.b17.all slopes=true := by decide +kernel
theorem sub18 : NexoSync112.b18.all slopes=true := by decide +kernel
theorem sub19 : NexoSync112.b19.all slopes=true := by decide +kernel
theorem sub20 : NexoSync112.b20.all slopes=true := by decide +kernel
theorem sub21 : NexoSync112.b21.all slopes=true := by decide +kernel
theorem sub22 : NexoSync112.b22.all slopes=true := by decide +kernel
theorem sub23 : NexoSync112.b23.all slopes=true := by decide +kernel
theorem sub24 : NexoSync112.b24.all slopes=true := by decide +kernel
theorem sub25 : NexoSync112.b25.all slopes=true := by decide +kernel
theorem sub26 : NexoSync112.b26.all slopes=true := by decide +kernel
theorem sub27 : NexoSync112.b27.all slopes=true := by decide +kernel
theorem sub28 : NexoSync112.b28.all slopes=true := by decide +kernel
theorem sub29 : NexoSync112.b29.all slopes=true := by decide +kernel
theorem sub30 : NexoSync112.b30.all slopes=true := by decide +kernel
theorem sub31 : NexoSync112.b31.all slopes=true := by decide +kernel
theorem sub32 : NexoSync112.b32.all slopes=true := by decide +kernel
theorem stable : NexoSync112.bank.all slopes=true := by
  simp only [NexoSync112.bank,List.all_append,sub0,sub1,sub2,sub3,sub4,sub5,sub6,sub7,sub8,sub9,sub10,sub11,sub12,sub13,sub14,sub15,sub16,sub17,sub18,sub19,sub20,sub21,sub22,sub23,sub24,sub25,sub26,sub27,sub28,sub29,sub30,sub31,sub32,Bool.and_self]
#check stable
theorem sync (n t : Nat) (mem : n ∈ NexoSync112.bank.map Prod.fst) : Transfer (label w n t) := by
  obtain ⟨⟨j,k,r⟩,hj,e⟩ := List.mem_map.mp mem
  change j=n at e
  subst j
  have h := List.all_eq_true.mp NexoSync112.valid (n,k,r) hj
  have s := List.all_eq_true.mp stable (n,k,r) hj
  simp only [NexoSync112.ok,decide_eq_true_eq] at h
  simp only [slopes,decide_eq_true_eq] at s
  apply K2Gate.syncLift _ k r _ h.2.2.1 h.2.2.2
  have f (a b t k : Nat) (m : (a*2^64)%2^k=0) :
      (a*(2^64*t+14554241653716343095)+b)%2^k=(a*14554241653716343095+b)%2^k := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.add_mod,Nat.mul_mod (a*2^64),m,Nat.zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod]
  have h1 := f (row n).1 (row n).2 1 k s
  rw [Nat.mul_one] at h1
  have tmp := f (row n).1 (row n).2 t k s
  exact tmp.trans (h1.symm.trans h.1)
#check sync
end NexoFree121
