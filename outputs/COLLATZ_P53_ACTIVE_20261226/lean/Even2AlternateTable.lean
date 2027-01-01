import Even2AlternateRows
namespace Even2AlternateTable
open Even2AlternateCore
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def row0 : Row := ⟨121594,131072,913563279559524546699,984770902183611232881,21,18,true⟩
def good0 (r : Nat) : Bool := r%2==1 && !([33, 97, 115].contains r)
theorem table0 : (List.range row0.period).all (fun r => row0.admiss r == good0 r)=true := by decide +kernel
theorem count0 : ((List.range row0.period).filter good0).length=61 := by decide +kernel
def row1 : Row := ⟨66810,131072,501959816537468289206,984770902183611232881,21,18,false⟩
def good1 (r : Nat) : Bool := !([5, 18, 29, 37, 44, 50, 82, 114, 123, 125, 132, 146, 150, 160, 178, 192, 197, 210, 213, 231, 234, 235, 242, 253].contains r)
theorem table1 : (List.range row1.period).all (fun r => row1.admiss r == good1 r)=true := by decide +kernel
theorem count1 : ((List.range row1.period).filter good1).length=232 := by decide +kernel
def row2 : Row := ⟨159706,262144,1799859864835141670523,2954312706550833698643,22,19,true⟩
def good2 (r : Nat) : Bool := r%2==1 && !([1, 59, 123].contains r)
theorem table2 : (List.range row2.period).all (fun r => row2.admiss r == good2 r)=true := by decide +kernel
theorem count2 : ((List.range row2.period).filter good2).length=61 := by decide +kernel
end Even2AlternateTable
