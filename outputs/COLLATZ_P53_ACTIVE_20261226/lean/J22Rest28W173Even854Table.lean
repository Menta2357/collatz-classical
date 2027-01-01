import J22Rest28W173Even854
namespace J22Rest28W173Even854Table
open J22Rest28W173Even854
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def good (r : Nat) : Bool := !([1,5,21,37,52,53,55].contains r)
def same (r : Nat) : Bool := admiss r == good r
private theorem block0 : (List.range 8).all (fun r => same (0+r))=true := by decide +kernel
private theorem block1 : (List.range 8).all (fun r => same (8+r))=true := by decide +kernel
private theorem block2 : (List.range 8).all (fun r => same (16+r))=true := by decide +kernel
private theorem block3 : (List.range 8).all (fun r => same (24+r))=true := by decide +kernel
private theorem block4 : (List.range 8).all (fun r => same (32+r))=true := by decide +kernel
private theorem block5 : (List.range 8).all (fun r => same (40+r))=true := by decide +kernel
private theorem block6 : (List.range 8).all (fun r => same (48+r))=true := by decide +kernel
private theorem block7 : (List.range 8).all (fun r => same (56+r))=true := by decide +kernel

theorem table (r : Nat) (hr : r<64) : admiss r=good r := by
  have H : same r=true := by
    by_cases h0 : r<8
    · have hmem : r-0 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block0 _ hmem
      simpa only [show 0+(r-0)=r by omega] using h
    by_cases h1 : r<16
    · have hmem : r-8 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block1 _ hmem
      simpa only [show 8+(r-8)=r by omega] using h
    by_cases h2 : r<24
    · have hmem : r-16 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block2 _ hmem
      simpa only [show 16+(r-16)=r by omega] using h
    by_cases h3 : r<32
    · have hmem : r-24 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block3 _ hmem
      simpa only [show 24+(r-24)=r by omega] using h
    by_cases h4 : r<40
    · have hmem : r-32 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block4 _ hmem
      simpa only [show 32+(r-32)=r by omega] using h
    by_cases h5 : r<48
    · have hmem : r-40 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block5 _ hmem
      simpa only [show 40+(r-40)=r by omega] using h
    by_cases h6 : r<56
    · have hmem : r-48 ∈ List.range 8 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp block6 _ hmem
      simpa only [show 48+(r-48)=r by omega] using h
    have hmem : r-56 ∈ List.range 8 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp block7 _ hmem
    simpa only [show 56+(r-56)=r by omega] using h

  exact beq_iff_eq.mp H

theorem guard_iff (v : Nat) : Guard v ↔ good (v%64)=true := by
  unfold Guard
  rw [table _ (Nat.mod_lt _ (by decide))]

theorem count : ((List.range 64).filter good).length=57 := by decide +kernel
private theorem translationTable : (List.range 64).all
    (fun r => good r == J22Rest28W173Even770Table.good ((r+40)%64))=true := by decide +kernel

theorem translation (r : Nat) (hr : r<64) :
    good r=J22Rest28W173Even770Table.good ((r+40)%64) :=
  beq_iff_eq.mp (List.all_eq_true.mp translationTable _ (List.mem_range.mpr hr))

end J22Rest28W173Even854Table
