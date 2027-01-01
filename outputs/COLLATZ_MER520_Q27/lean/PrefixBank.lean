import CyclePrefix
namespace MCycle
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem b0 : block 0 10 = true := by decide +kernel
theorem b10 : block 10 10 = true := by decide +kernel
theorem b20 : block 20 10 = true := by decide +kernel
theorem b30 : block 30 10 = true := by decide +kernel
theorem b40 : block 40 10 = true := by decide +kernel
theorem b50 : block 50 10 = true := by decide +kernel
theorem b60 : block 60 10 = true := by decide +kernel
theorem b70 : block 70 10 = true := by decide +kernel
theorem b80 : block 80 10 = true := by decide +kernel
theorem b90 : block 90 10 = true := by decide +kernel
theorem b100 : block 100 10 = true := by decide +kernel
theorem b110 : block 110 10 = true := by decide +kernel
theorem b120 : block 120 10 = true := by decide +kernel
theorem b130 : block 130 10 = true := by decide +kernel
theorem b140 : block 140 10 = true := by decide +kernel
theorem b150 : block 150 10 = true := by decide +kernel
theorem b160 : block 160 10 = true := by decide +kernel
theorem finite {m : Nat} (hm : 4 ≤ m) (phase : m%6=4) (lt : m<1024) : checked m=true := by
  let k := m/6
  have e : m=4+6*k := by unfold k; omega
  have hk : k<170 := by omega
  rw [e]
  by_cases h0 : k<10
  · exact member b0 (by omega) h0
  by_cases h10 : k<20
  · exact member b10 (by omega) h10
  by_cases h20 : k<30
  · exact member b20 (by omega) h20
  by_cases h30 : k<40
  · exact member b30 (by omega) h30
  by_cases h40 : k<50
  · exact member b40 (by omega) h40
  by_cases h50 : k<60
  · exact member b50 (by omega) h50
  by_cases h60 : k<70
  · exact member b60 (by omega) h60
  by_cases h70 : k<80
  · exact member b70 (by omega) h70
  by_cases h80 : k<90
  · exact member b80 (by omega) h80
  by_cases h90 : k<100
  · exact member b90 (by omega) h90
  by_cases h100 : k<110
  · exact member b100 (by omega) h100
  by_cases h110 : k<120
  · exact member b110 (by omega) h110
  by_cases h120 : k<130
  · exact member b120 (by omega) h120
  by_cases h130 : k<140
  · exact member b130 (by omega) h130
  by_cases h140 : k<150
  · exact member b140 (by omega) h140
  by_cases h150 : k<160
  · exact member b150 (by omega) h150
  exact member b160 (by omega) (by omega)
end MCycle
