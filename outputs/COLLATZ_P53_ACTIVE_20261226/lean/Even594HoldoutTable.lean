import Even594HoldoutRows
namespace Even594HoldoutTable
open Even594HoldoutCore
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def row0 : Row := ⟨457640,524288,7736278531956822196479,8862938119652501095929,23,20⟩
def bad0 : List Nat := [4, 9, 10, 20, 26, 36, 52, 56]
theorem table0 : (List.range 64).all (fun r => row0.admiss r == !(bad0.contains r)) = true := by decide +kernel
theorem count0 : ((List.range 64).filter (fun r => !(bad0.contains r))).length=56 := by decide +kernel
def row1 : Row := ⟨84218,131072,632749701983729156073,984770902183611232881,21,18⟩
def bad1 : List Nat := [7, 10, 16, 26, 32, 42, 46, 58]
theorem table1 : (List.range 64).all (fun r => row1.admiss r == !(bad1.contains r)) = true := by decide +kernel
theorem count1 : ((List.range 64).filter (fun r => !(bad1.contains r))).length=56 := by decide +kernel
def row2 : Row := ⟨113306,1048576,2873116677675688028475,26588814358957503287787,24,21⟩
def bad2 : List Nat := [8, 15, 24, 40, 52, 56, 58]
theorem table2 : (List.range 64).all (fun r => row2.admiss r == !(bad2.contains r)) = true := by decide +kernel
theorem count2 : ((List.range 64).filter (fun r => !(bad2.contains r))).length=57 := by decide +kernel
def row3 : Row := ⟨635570,1048576,1790689016530465417145,2954312706550833698643,24,21⟩
def bad3 : List Nat := [0, 10, 14, 30, 46, 61, 62]
theorem table3 : (List.range 64).all (fun r => row3.admiss r == !(bad3.contains r)) = true := by decide +kernel
theorem count3 : ((List.range 64).filter (fun r => !(bad3.contains r))).length=57 := by decide +kernel
def row4 : Row := ⟨51994,524288,878949360805549499871,8862938119652501095929,23,20⟩
def bad4 : List Nat := [4, 20, 24, 36, 41, 42, 52]
theorem table4 : (List.range 64).all (fun r => row4.admiss r == !(bad4.contains r)) = true := by decide +kernel
theorem count4 : ((List.range 64).filter (fun r => !(bad4.contains r))).length=57 := by decide +kernel
def row5 : Row := ⟨222170,262144,2503817189442957512778,2954312706550833698643,22,19⟩
def bad5 : List Nat := [3, 19, 35, 50, 51, 53, 63]
theorem table5 : (List.range 64).all (fun r => row5.admiss r == !(bad5.contains r)) = true := by decide +kernel
theorem count5 : ((List.range 64).filter (fun r => !(bad5.contains r))).length=57 := by decide +kernel
def row6 : Row := ⟨896746,1048576,7579619698458394567467,8862938119652501095929,24,21⟩
def bad6 : List Nat := [8, 14, 24, 40, 44, 56, 61, 62]
theorem table6 : (List.range 64).all (fun r => row6.admiss r == !(bad6.contains r)) = true := by decide +kernel
theorem count6 : ((List.range 64).filter (fun r => !(bad6.contains r))).length=56 := by decide +kernel
end Even594HoldoutTable
