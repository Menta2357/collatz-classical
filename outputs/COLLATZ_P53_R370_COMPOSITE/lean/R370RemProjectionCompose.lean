import R370RemProjection

namespace R370RemProjection
open Pruned370 Selector370Data
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem combine (a d : Nat) (l r : Tree)
    (hl : treeOK a (2*d) l = true ∧ covers root l = true)
    (hr : treeOK (a+d) (2*d) r = true ∧ covers root r = true) :
    treeOK a d (.fork l r) = true ∧ covers root (.fork l r) = true := by
  simp [treeOK, covers, hl.1, hl.2, hr.1, hr.2]

private theorem piece00 : treeOK 3 16 Pruned370Piece00.cert = true ∧
    covers root Pruned370Piece00.cert = true :=
  ⟨Pruned370Piece00.certOK, by
    change covers root (Pruned370Final.cert ⟨0, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece01 : treeOK 11 32 Pruned370Piece01.cert = true ∧
    covers root Pruned370Piece01.cert = true :=
  ⟨Pruned370Piece01.certOK, by
    change covers root (Pruned370Final.cert ⟨1, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece02 : treeOK 27 512 Pruned370Piece02.cert = true ∧
    covers root Pruned370Piece02.cert = true :=
  ⟨Pruned370Piece02.certOK, by
    change covers root (Pruned370Final.cert ⟨2, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece03 : treeOK 283 1024 Pruned370Piece03.cert = true ∧
    covers root Pruned370Piece03.cert = true :=
  ⟨Pruned370Piece03.certOK, by
    change covers root (Pruned370Final.cert ⟨3, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece04 : treeOK 795 2048 Pruned370Piece04.cert = true ∧
    covers root Pruned370Piece04.cert = true :=
  ⟨Pruned370Piece04.certOK, by
    change covers root (Pruned370Final.cert ⟨4, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece05 : treeOK 1819 2048 Pruned370Piece05.cert = true ∧
    covers root Pruned370Piece05.cert = true :=
  ⟨Pruned370Piece05.certOK, by
    change covers root (Pruned370Final.cert ⟨5, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree795_1024 : Tree := .fork Pruned370Piece04.cert Pruned370Piece05.cert
private theorem node795_1024 : treeOK 795 1024 tree795_1024 = true ∧ covers root tree795_1024 = true :=
  combine 795 1024 Pruned370Piece04.cert Pruned370Piece05.cert piece04 piece05

private abbrev tree283_512 : Tree := .fork Pruned370Piece03.cert tree795_1024
private theorem node283_512 : treeOK 283 512 tree283_512 = true ∧ covers root tree283_512 = true :=
  combine 283 512 Pruned370Piece03.cert tree795_1024 piece03 node795_1024

private abbrev tree27_256 : Tree := .fork Pruned370Piece02.cert tree283_512
private theorem node27_256 : treeOK 27 256 tree27_256 = true ∧ covers root tree27_256 = true :=
  combine 27 256 Pruned370Piece02.cert tree283_512 piece02 node283_512

private theorem piece06 : treeOK 155 256 Pruned370Piece06.cert = true ∧
    covers root Pruned370Piece06.cert = true :=
  ⟨Pruned370Piece06.certOK, by
    change covers root (Pruned370Final.cert ⟨6, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree27_128 : Tree := .fork tree27_256 Pruned370Piece06.cert
private theorem node27_128 : treeOK 27 128 tree27_128 = true ∧ covers root tree27_128 = true :=
  combine 27 128 tree27_256 Pruned370Piece06.cert node27_256 piece06

private theorem piece07 : treeOK 91 4096 Pruned370Piece07.cert = true ∧
    covers root Pruned370Piece07.cert = true :=
  ⟨Pruned370Piece07.certOK, by
    change covers root (Pruned370Final.cert ⟨7, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece08 : treeOK 2139 4096 Pruned370Piece08.cert = true ∧
    covers root Pruned370Piece08.cert = true :=
  ⟨Pruned370Piece08.certOK, by
    change covers root (Pruned370Final.cert ⟨8, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree91_2048 : Tree := .fork Pruned370Piece07.cert Pruned370Piece08.cert
private theorem node91_2048 : treeOK 91 2048 tree91_2048 = true ∧ covers root tree91_2048 = true :=
  combine 91 2048 Pruned370Piece07.cert Pruned370Piece08.cert piece07 piece08

private theorem piece09 : treeOK 1115 2048 Pruned370Piece09.cert = true ∧
    covers root Pruned370Piece09.cert = true :=
  ⟨Pruned370Piece09.certOK, by
    change covers root (Pruned370Final.cert ⟨9, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree91_1024 : Tree := .fork tree91_2048 Pruned370Piece09.cert
private theorem node91_1024 : treeOK 91 1024 tree91_1024 = true ∧ covers root tree91_1024 = true :=
  combine 91 1024 tree91_2048 Pruned370Piece09.cert node91_2048 piece09

private theorem piece10 : treeOK 603 1024 Pruned370Piece10.cert = true ∧
    covers root Pruned370Piece10.cert = true :=
  ⟨Pruned370Piece10.certOK, by
    change covers root (Pruned370Final.cert ⟨10, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree91_512 : Tree := .fork tree91_1024 Pruned370Piece10.cert
private theorem node91_512 : treeOK 91 512 tree91_512 = true ∧ covers root tree91_512 = true :=
  combine 91 512 tree91_1024 Pruned370Piece10.cert node91_1024 piece10

private theorem piece11 : treeOK 347 512 Pruned370Piece11.cert = true ∧
    covers root Pruned370Piece11.cert = true :=
  ⟨Pruned370Piece11.certOK, by
    change covers root (Pruned370Final.cert ⟨11, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree91_256 : Tree := .fork tree91_512 Pruned370Piece11.cert
private theorem node91_256 : treeOK 91 256 tree91_256 = true ∧ covers root tree91_256 = true :=
  combine 91 256 tree91_512 Pruned370Piece11.cert node91_512 piece11

private theorem piece12 : treeOK 219 256 Pruned370Piece12.cert = true ∧
    covers root Pruned370Piece12.cert = true :=
  ⟨Pruned370Piece12.certOK, by
    change covers root (Pruned370Final.cert ⟨12, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree91_128 : Tree := .fork tree91_256 Pruned370Piece12.cert
private theorem node91_128 : treeOK 91 128 tree91_128 = true ∧ covers root tree91_128 = true :=
  combine 91 128 tree91_256 Pruned370Piece12.cert node91_256 piece12

private abbrev tree27_64 : Tree := .fork tree27_128 tree91_128
private theorem node27_64 : treeOK 27 64 tree27_64 = true ∧ covers root tree27_64 = true :=
  combine 27 64 tree27_128 tree91_128 node27_128 node91_128

private theorem piece13 : treeOK 59 128 Pruned370Piece13.cert = true ∧
    covers root Pruned370Piece13.cert = true :=
  ⟨Pruned370Piece13.certOK, by
    change covers root (Pruned370Final.cert ⟨13, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece14 : treeOK 123 256 Pruned370Piece14.cert = true ∧
    covers root Pruned370Piece14.cert = true :=
  ⟨Pruned370Piece14.certOK, by
    change covers root (Pruned370Final.cert ⟨14, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece15 : treeOK 251 2048 Pruned370Piece15.cert = true ∧
    covers root Pruned370Piece15.cert = true :=
  ⟨Pruned370Piece15.certOK, by
    change covers root (Pruned370Final.cert ⟨15, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece16 : treeOK 1275 2048 Pruned370Piece16.cert = true ∧
    covers root Pruned370Piece16.cert = true :=
  ⟨Pruned370Piece16.certOK, by
    change covers root (Pruned370Final.cert ⟨16, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree251_1024 : Tree := .fork Pruned370Piece15.cert Pruned370Piece16.cert
private theorem node251_1024 : treeOK 251 1024 tree251_1024 = true ∧ covers root tree251_1024 = true :=
  combine 251 1024 Pruned370Piece15.cert Pruned370Piece16.cert piece15 piece16

private theorem piece17 : treeOK 763 1024 Pruned370Piece17.cert = true ∧
    covers root Pruned370Piece17.cert = true :=
  ⟨Pruned370Piece17.certOK, by
    change covers root (Pruned370Final.cert ⟨17, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree251_512 : Tree := .fork tree251_1024 Pruned370Piece17.cert
private theorem node251_512 : treeOK 251 512 tree251_512 = true ∧ covers root tree251_512 = true :=
  combine 251 512 tree251_1024 Pruned370Piece17.cert node251_1024 piece17

private theorem piece18 : treeOK 507 512 Pruned370Piece18.cert = true ∧
    covers root Pruned370Piece18.cert = true :=
  ⟨Pruned370Piece18.certOK, by
    change covers root (Pruned370Final.cert ⟨18, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree251_256 : Tree := .fork tree251_512 Pruned370Piece18.cert
private theorem node251_256 : treeOK 251 256 tree251_256 = true ∧ covers root tree251_256 = true :=
  combine 251 256 tree251_512 Pruned370Piece18.cert node251_512 piece18

private abbrev tree123_128 : Tree := .fork Pruned370Piece14.cert tree251_256
private theorem node123_128 : treeOK 123 128 tree123_128 = true ∧ covers root tree123_128 = true :=
  combine 123 128 Pruned370Piece14.cert tree251_256 piece14 node251_256

private abbrev tree59_64 : Tree := .fork Pruned370Piece13.cert tree123_128
private theorem node59_64 : treeOK 59 64 tree59_64 = true ∧ covers root tree59_64 = true :=
  combine 59 64 Pruned370Piece13.cert tree123_128 piece13 node123_128

private abbrev tree27_32 : Tree := .fork tree27_64 tree59_64
private theorem node27_32 : treeOK 27 32 tree27_32 = true ∧ covers root tree27_32 = true :=
  combine 27 32 tree27_64 tree59_64 node27_64 node59_64

private abbrev tree11_16 : Tree := .fork Pruned370Piece01.cert tree27_32
private theorem node11_16 : treeOK 11 16 tree11_16 = true ∧ covers root tree11_16 = true :=
  combine 11 16 Pruned370Piece01.cert tree27_32 piece01 node27_32

private abbrev tree3_8 : Tree := .fork Pruned370Piece00.cert tree11_16
private theorem node3_8 : treeOK 3 8 tree3_8 = true ∧ covers root tree3_8 = true :=
  combine 3 8 Pruned370Piece00.cert tree11_16 piece00 node11_16

private theorem piece19 : treeOK 7 128 Pruned370Piece19.cert = true ∧
    covers root Pruned370Piece19.cert = true :=
  ⟨Pruned370Piece19.certOK, by
    change covers root (Pruned370Final.cert ⟨19, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece20 : treeOK 71 512 Pruned370Piece20.cert = true ∧
    covers root Pruned370Piece20.cert = true :=
  ⟨Pruned370Piece20.certOK, by
    change covers root (Pruned370Final.cert ⟨20, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece21 : treeOK 327 4096 Pruned370Piece21.cert = true ∧
    covers root Pruned370Piece21.cert = true :=
  ⟨Pruned370Piece21.certOK, by
    change covers root (Pruned370Final.cert ⟨21, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece22 : treeOK 2375 4096 Pruned370Piece22.cert = true ∧
    covers root Pruned370Piece22.cert = true :=
  ⟨Pruned370Piece22.certOK, by
    change covers root (Pruned370Final.cert ⟨22, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree327_2048 : Tree := .fork Pruned370Piece21.cert Pruned370Piece22.cert
private theorem node327_2048 : treeOK 327 2048 tree327_2048 = true ∧ covers root tree327_2048 = true :=
  combine 327 2048 Pruned370Piece21.cert Pruned370Piece22.cert piece21 piece22

private theorem piece23 : treeOK 1351 2048 Pruned370Piece23.cert = true ∧
    covers root Pruned370Piece23.cert = true :=
  ⟨Pruned370Piece23.certOK, by
    change covers root (Pruned370Final.cert ⟨23, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree327_1024 : Tree := .fork tree327_2048 Pruned370Piece23.cert
private theorem node327_1024 : treeOK 327 1024 tree327_1024 = true ∧ covers root tree327_1024 = true :=
  combine 327 1024 tree327_2048 Pruned370Piece23.cert node327_2048 piece23

private theorem piece24 : treeOK 839 1024 Pruned370Piece24.cert = true ∧
    covers root Pruned370Piece24.cert = true :=
  ⟨Pruned370Piece24.certOK, by
    change covers root (Pruned370Final.cert ⟨24, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree327_512 : Tree := .fork tree327_1024 Pruned370Piece24.cert
private theorem node327_512 : treeOK 327 512 tree327_512 = true ∧ covers root tree327_512 = true :=
  combine 327 512 tree327_1024 Pruned370Piece24.cert node327_1024 piece24

private abbrev tree71_256 : Tree := .fork Pruned370Piece20.cert tree327_512
private theorem node71_256 : treeOK 71 256 tree71_256 = true ∧ covers root tree71_256 = true :=
  combine 71 256 Pruned370Piece20.cert tree327_512 piece20 node327_512

private theorem piece25 : treeOK 199 256 Pruned370Piece25.cert = true ∧
    covers root Pruned370Piece25.cert = true :=
  ⟨Pruned370Piece25.certOK, by
    change covers root (Pruned370Final.cert ⟨25, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree71_128 : Tree := .fork tree71_256 Pruned370Piece25.cert
private theorem node71_128 : treeOK 71 128 tree71_128 = true ∧ covers root tree71_128 = true :=
  combine 71 128 tree71_256 Pruned370Piece25.cert node71_256 piece25

private abbrev tree7_64 : Tree := .fork Pruned370Piece19.cert tree71_128
private theorem node7_64 : treeOK 7 64 tree7_64 = true ∧ covers root tree7_64 = true :=
  combine 7 64 Pruned370Piece19.cert tree71_128 piece19 node71_128

private theorem piece26 : treeOK 39 256 Pruned370Piece26.cert = true ∧
    covers root Pruned370Piece26.cert = true :=
  ⟨Pruned370Piece26.certOK, by
    change covers root (Pruned370Final.cert ⟨26, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece27 : treeOK 167 512 Pruned370Piece27.cert = true ∧
    covers root Pruned370Piece27.cert = true :=
  ⟨Pruned370Piece27.certOK, by
    change covers root (Pruned370Final.cert ⟨27, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece28 : treeOK 423 512 Pruned370Piece28.cert = true ∧
    covers root Pruned370Piece28.cert = true :=
  ⟨Pruned370Piece28.certOK, by
    change covers root (Pruned370Final.cert ⟨28, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree167_256 : Tree := .fork Pruned370Piece27.cert Pruned370Piece28.cert
private theorem node167_256 : treeOK 167 256 tree167_256 = true ∧ covers root tree167_256 = true :=
  combine 167 256 Pruned370Piece27.cert Pruned370Piece28.cert piece27 piece28

private abbrev tree39_128 : Tree := .fork Pruned370Piece26.cert tree167_256
private theorem node39_128 : treeOK 39 128 tree39_128 = true ∧ covers root tree39_128 = true :=
  combine 39 128 Pruned370Piece26.cert tree167_256 piece26 node167_256

private theorem piece29 : treeOK 103 512 Pruned370Piece29.cert = true ∧
    covers root Pruned370Piece29.cert = true :=
  ⟨Pruned370Piece29.certOK, by
    change covers root (Pruned370Final.cert ⟨29, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece30 : treeOK 359 1024 Pruned370Piece30.cert = true ∧
    covers root Pruned370Piece30.cert = true :=
  ⟨Pruned370Piece30.certOK, by
    change covers root (Pruned370Final.cert ⟨30, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece31 : treeOK 871 1024 Pruned370Piece31.cert = true ∧
    covers root Pruned370Piece31.cert = true :=
  ⟨Pruned370Piece31.certOK, by
    change covers root (Pruned370Final.cert ⟨31, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree359_512 : Tree := .fork Pruned370Piece30.cert Pruned370Piece31.cert
private theorem node359_512 : treeOK 359 512 tree359_512 = true ∧ covers root tree359_512 = true :=
  combine 359 512 Pruned370Piece30.cert Pruned370Piece31.cert piece30 piece31

private abbrev tree103_256 : Tree := .fork Pruned370Piece29.cert tree359_512
private theorem node103_256 : treeOK 103 256 tree103_256 = true ∧ covers root tree103_256 = true :=
  combine 103 256 Pruned370Piece29.cert tree359_512 piece29 node359_512

private theorem piece32 : treeOK 231 1024 Pruned370Piece32.cert = true ∧
    covers root Pruned370Piece32.cert = true :=
  ⟨Pruned370Piece32.certOK, by
    change covers root (Pruned370Final.cert ⟨32, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece33 : treeOK 743 1024 Pruned370Piece33.cert = true ∧
    covers root Pruned370Piece33.cert = true :=
  ⟨Pruned370Piece33.certOK, by
    change covers root (Pruned370Final.cert ⟨33, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree231_512 : Tree := .fork Pruned370Piece32.cert Pruned370Piece33.cert
private theorem node231_512 : treeOK 231 512 tree231_512 = true ∧ covers root tree231_512 = true :=
  combine 231 512 Pruned370Piece32.cert Pruned370Piece33.cert piece32 piece33

private theorem piece34 : treeOK 487 512 Pruned370Piece34.cert = true ∧
    covers root Pruned370Piece34.cert = true :=
  ⟨Pruned370Piece34.certOK, by
    change covers root (Pruned370Final.cert ⟨34, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree231_256 : Tree := .fork tree231_512 Pruned370Piece34.cert
private theorem node231_256 : treeOK 231 256 tree231_256 = true ∧ covers root tree231_256 = true :=
  combine 231 256 tree231_512 Pruned370Piece34.cert node231_512 piece34

private abbrev tree103_128 : Tree := .fork tree103_256 tree231_256
private theorem node103_128 : treeOK 103 128 tree103_128 = true ∧ covers root tree103_128 = true :=
  combine 103 128 tree103_256 tree231_256 node103_256 node231_256

private abbrev tree39_64 : Tree := .fork tree39_128 tree103_128
private theorem node39_64 : treeOK 39 64 tree39_64 = true ∧ covers root tree39_64 = true :=
  combine 39 64 tree39_128 tree103_128 node39_128 node103_128

private abbrev tree7_32 : Tree := .fork tree7_64 tree39_64
private theorem node7_32 : treeOK 7 32 tree7_32 = true ∧ covers root tree7_32 = true :=
  combine 7 32 tree7_64 tree39_64 node7_64 node39_64

private theorem piece35 : treeOK 23 32 Pruned370Piece35.cert = true ∧
    covers root Pruned370Piece35.cert = true :=
  ⟨Pruned370Piece35.certOK, by
    change covers root (Pruned370Final.cert ⟨35, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree7_16 : Tree := .fork tree7_32 Pruned370Piece35.cert
private theorem node7_16 : treeOK 7 16 tree7_16 = true ∧ covers root tree7_16 = true :=
  combine 7 16 tree7_32 Pruned370Piece35.cert node7_32 piece35

private theorem piece36 : treeOK 15 128 Pruned370Piece36.cert = true ∧
    covers root Pruned370Piece36.cert = true :=
  ⟨Pruned370Piece36.certOK, by
    change covers root (Pruned370Final.cert ⟨36, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece37 : treeOK 79 256 Pruned370Piece37.cert = true ∧
    covers root Pruned370Piece37.cert = true :=
  ⟨Pruned370Piece37.certOK, by
    change covers root (Pruned370Final.cert ⟨37, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece38 : treeOK 207 1024 Pruned370Piece38.cert = true ∧
    covers root Pruned370Piece38.cert = true :=
  ⟨Pruned370Piece38.certOK, by
    change covers root (Pruned370Final.cert ⟨38, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece39 : treeOK 719 1024 Pruned370Piece39.cert = true ∧
    covers root Pruned370Piece39.cert = true :=
  ⟨Pruned370Piece39.certOK, by
    change covers root (Pruned370Final.cert ⟨39, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree207_512 : Tree := .fork Pruned370Piece38.cert Pruned370Piece39.cert
private theorem node207_512 : treeOK 207 512 tree207_512 = true ∧ covers root tree207_512 = true :=
  combine 207 512 Pruned370Piece38.cert Pruned370Piece39.cert piece38 piece39

private theorem piece40 : treeOK 463 512 Pruned370Piece40.cert = true ∧
    covers root Pruned370Piece40.cert = true :=
  ⟨Pruned370Piece40.certOK, by
    change covers root (Pruned370Final.cert ⟨40, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree207_256 : Tree := .fork tree207_512 Pruned370Piece40.cert
private theorem node207_256 : treeOK 207 256 tree207_256 = true ∧ covers root tree207_256 = true :=
  combine 207 256 tree207_512 Pruned370Piece40.cert node207_512 piece40

private abbrev tree79_128 : Tree := .fork Pruned370Piece37.cert tree207_256
private theorem node79_128 : treeOK 79 128 tree79_128 = true ∧ covers root tree79_128 = true :=
  combine 79 128 Pruned370Piece37.cert tree207_256 piece37 node207_256

private abbrev tree15_64 : Tree := .fork Pruned370Piece36.cert tree79_128
private theorem node15_64 : treeOK 15 64 tree15_64 = true ∧ covers root tree15_64 = true :=
  combine 15 64 Pruned370Piece36.cert tree79_128 piece36 node79_128

private theorem piece41 : treeOK 47 128 Pruned370Piece41.cert = true ∧
    covers root Pruned370Piece41.cert = true :=
  ⟨Pruned370Piece41.certOK, by
    change covers root (Pruned370Final.cert ⟨41, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece42 : treeOK 111 512 Pruned370Piece42.cert = true ∧
    covers root Pruned370Piece42.cert = true :=
  ⟨Pruned370Piece42.certOK, by
    change covers root (Pruned370Final.cert ⟨42, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece43 : treeOK 367 512 Pruned370Piece43.cert = true ∧
    covers root Pruned370Piece43.cert = true :=
  ⟨Pruned370Piece43.certOK, by
    change covers root (Pruned370Final.cert ⟨43, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree111_256 : Tree := .fork Pruned370Piece42.cert Pruned370Piece43.cert
private theorem node111_256 : treeOK 111 256 tree111_256 = true ∧ covers root tree111_256 = true :=
  combine 111 256 Pruned370Piece42.cert Pruned370Piece43.cert piece42 piece43

private theorem piece44 : treeOK 239 1024 Pruned370Piece44.cert = true ∧
    covers root Pruned370Piece44.cert = true :=
  ⟨Pruned370Piece44.certOK, by
    change covers root (Pruned370Final.cert ⟨44, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece45 : treeOK 751 1024 Pruned370Piece45.cert = true ∧
    covers root Pruned370Piece45.cert = true :=
  ⟨Pruned370Piece45.certOK, by
    change covers root (Pruned370Final.cert ⟨45, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree239_512 : Tree := .fork Pruned370Piece44.cert Pruned370Piece45.cert
private theorem node239_512 : treeOK 239 512 tree239_512 = true ∧ covers root tree239_512 = true :=
  combine 239 512 Pruned370Piece44.cert Pruned370Piece45.cert piece44 piece45

private theorem piece46 : treeOK 495 512 Pruned370Piece46.cert = true ∧
    covers root Pruned370Piece46.cert = true :=
  ⟨Pruned370Piece46.certOK, by
    change covers root (Pruned370Final.cert ⟨46, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree239_256 : Tree := .fork tree239_512 Pruned370Piece46.cert
private theorem node239_256 : treeOK 239 256 tree239_256 = true ∧ covers root tree239_256 = true :=
  combine 239 256 tree239_512 Pruned370Piece46.cert node239_512 piece46

private abbrev tree111_128 : Tree := .fork tree111_256 tree239_256
private theorem node111_128 : treeOK 111 128 tree111_128 = true ∧ covers root tree111_128 = true :=
  combine 111 128 tree111_256 tree239_256 node111_256 node239_256

private abbrev tree47_64 : Tree := .fork Pruned370Piece41.cert tree111_128
private theorem node47_64 : treeOK 47 64 tree47_64 = true ∧ covers root tree47_64 = true :=
  combine 47 64 Pruned370Piece41.cert tree111_128 piece41 node111_128

private abbrev tree15_32 : Tree := .fork tree15_64 tree47_64
private theorem node15_32 : treeOK 15 32 tree15_32 = true ∧ covers root tree15_32 = true :=
  combine 15 32 tree15_64 tree47_64 node15_64 node47_64

private theorem piece47 : treeOK 31 256 Pruned370Piece47.cert = true ∧
    covers root Pruned370Piece47.cert = true :=
  ⟨Pruned370Piece47.certOK, by
    change covers root (Pruned370Final.cert ⟨47, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece48 : treeOK 159 256 Pruned370Piece48.cert = true ∧
    covers root Pruned370Piece48.cert = true :=
  ⟨Pruned370Piece48.certOK, by
    change covers root (Pruned370Final.cert ⟨48, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree31_128 : Tree := .fork Pruned370Piece47.cert Pruned370Piece48.cert
private theorem node31_128 : treeOK 31 128 tree31_128 = true ∧ covers root tree31_128 = true :=
  combine 31 128 Pruned370Piece47.cert Pruned370Piece48.cert piece47 piece48

private theorem piece49 : treeOK 95 256 Pruned370Piece49.cert = true ∧
    covers root Pruned370Piece49.cert = true :=
  ⟨Pruned370Piece49.certOK, by
    change covers root (Pruned370Final.cert ⟨49, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece50 : treeOK 223 512 Pruned370Piece50.cert = true ∧
    covers root Pruned370Piece50.cert = true :=
  ⟨Pruned370Piece50.certOK, by
    change covers root (Pruned370Final.cert ⟨50, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece51 : treeOK 479 1024 Pruned370Piece51.cert = true ∧
    covers root Pruned370Piece51.cert = true :=
  ⟨Pruned370Piece51.certOK, by
    change covers root (Pruned370Final.cert ⟨51, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece52 : treeOK 991 1024 Pruned370Piece52.cert = true ∧
    covers root Pruned370Piece52.cert = true :=
  ⟨Pruned370Piece52.certOK, by
    change covers root (Pruned370Final.cert ⟨52, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree479_512 : Tree := .fork Pruned370Piece51.cert Pruned370Piece52.cert
private theorem node479_512 : treeOK 479 512 tree479_512 = true ∧ covers root tree479_512 = true :=
  combine 479 512 Pruned370Piece51.cert Pruned370Piece52.cert piece51 piece52

private abbrev tree223_256 : Tree := .fork Pruned370Piece50.cert tree479_512
private theorem node223_256 : treeOK 223 256 tree223_256 = true ∧ covers root tree223_256 = true :=
  combine 223 256 Pruned370Piece50.cert tree479_512 piece50 node479_512

private abbrev tree95_128 : Tree := .fork Pruned370Piece49.cert tree223_256
private theorem node95_128 : treeOK 95 128 tree95_128 = true ∧ covers root tree95_128 = true :=
  combine 95 128 Pruned370Piece49.cert tree223_256 piece49 node223_256

private abbrev tree31_64 : Tree := .fork tree31_128 tree95_128
private theorem node31_64 : treeOK 31 64 tree31_64 = true ∧ covers root tree31_64 = true :=
  combine 31 64 tree31_128 tree95_128 node31_128 node95_128

private theorem piece53 : treeOK 63 256 Pruned370Piece53.cert = true ∧
    covers root Pruned370Piece53.cert = true :=
  ⟨Pruned370Piece53.certOK, by
    change covers root (Pruned370Final.cert ⟨53, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece54 : treeOK 191 512 Pruned370Piece54.cert = true ∧
    covers root Pruned370Piece54.cert = true :=
  ⟨Pruned370Piece54.certOK, by
    change covers root (Pruned370Final.cert ⟨54, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece55 : treeOK 447 512 Pruned370Piece55.cert = true ∧
    covers root Pruned370Piece55.cert = true :=
  ⟨Pruned370Piece55.certOK, by
    change covers root (Pruned370Final.cert ⟨55, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree191_256 : Tree := .fork Pruned370Piece54.cert Pruned370Piece55.cert
private theorem node191_256 : treeOK 191 256 tree191_256 = true ∧ covers root tree191_256 = true :=
  combine 191 256 Pruned370Piece54.cert Pruned370Piece55.cert piece54 piece55

private abbrev tree63_128 : Tree := .fork Pruned370Piece53.cert tree191_256
private theorem node63_128 : treeOK 63 128 tree63_128 = true ∧ covers root tree63_128 = true :=
  combine 63 128 Pruned370Piece53.cert tree191_256 piece53 node191_256

private theorem piece56 : treeOK 127 256 Pruned370Piece56.cert = true ∧
    covers root Pruned370Piece56.cert = true :=
  ⟨Pruned370Piece56.certOK, by
    change covers root (Pruned370Final.cert ⟨56, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece57 : treeOK 255 512 Pruned370Piece57.cert = true ∧
    covers root Pruned370Piece57.cert = true :=
  ⟨Pruned370Piece57.certOK, by
    change covers root (Pruned370Final.cert ⟨57, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece58 : treeOK 511 1024 Pruned370Piece58.cert = true ∧
    covers root Pruned370Piece58.cert = true :=
  ⟨Pruned370Piece58.certOK, by
    change covers root (Pruned370Final.cert ⟨58, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece59 : treeOK 1023 2048 Pruned370Piece59.cert = true ∧
    covers root Pruned370Piece59.cert = true :=
  ⟨Pruned370Piece59.certOK, by
    change covers root (Pruned370Final.cert ⟨59, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private theorem piece60 : treeOK 2047 2048 Pruned370Piece60.cert = true ∧
    covers root Pruned370Piece60.cert = true :=
  ⟨Pruned370Piece60.certOK, by
    change covers root (Pruned370Final.cert ⟨60, by decide⟩) = true
    exact Selector370Coverage.allCover _⟩

private abbrev tree1023_1024 : Tree := .fork Pruned370Piece59.cert Pruned370Piece60.cert
private theorem node1023_1024 : treeOK 1023 1024 tree1023_1024 = true ∧ covers root tree1023_1024 = true :=
  combine 1023 1024 Pruned370Piece59.cert Pruned370Piece60.cert piece59 piece60

private abbrev tree511_512 : Tree := .fork Pruned370Piece58.cert tree1023_1024
private theorem node511_512 : treeOK 511 512 tree511_512 = true ∧ covers root tree511_512 = true :=
  combine 511 512 Pruned370Piece58.cert tree1023_1024 piece58 node1023_1024

private abbrev tree255_256 : Tree := .fork Pruned370Piece57.cert tree511_512
private theorem node255_256 : treeOK 255 256 tree255_256 = true ∧ covers root tree255_256 = true :=
  combine 255 256 Pruned370Piece57.cert tree511_512 piece57 node511_512

private abbrev tree127_128 : Tree := .fork Pruned370Piece56.cert tree255_256
private theorem node127_128 : treeOK 127 128 tree127_128 = true ∧ covers root tree127_128 = true :=
  combine 127 128 Pruned370Piece56.cert tree255_256 piece56 node255_256

private abbrev tree63_64 : Tree := .fork tree63_128 tree127_128
private theorem node63_64 : treeOK 63 64 tree63_64 = true ∧ covers root tree63_64 = true :=
  combine 63 64 tree63_128 tree127_128 node63_128 node127_128

private abbrev tree31_32 : Tree := .fork tree31_64 tree63_64
private theorem node31_32 : treeOK 31 32 tree31_32 = true ∧ covers root tree31_32 = true :=
  combine 31 32 tree31_64 tree63_64 node31_64 node63_64

private abbrev tree15_16 : Tree := .fork tree15_32 tree31_32
private theorem node15_16 : treeOK 15 16 tree15_16 = true ∧ covers root tree15_16 = true :=
  combine 15 16 tree15_32 tree31_32 node15_32 node31_32

private abbrev tree7_8 : Tree := .fork tree7_16 tree15_16
private theorem node7_8 : treeOK 7 8 tree7_8 = true ∧ covers root tree7_8 = true :=
  combine 7 8 tree7_16 tree15_16 node7_16 node15_16

private abbrev tree3_4 : Tree := .fork tree3_8 tree7_8
private theorem node3_4 : treeOK 3 4 tree3_4 = true ∧ covers root tree3_4 = true :=
  combine 3 4 tree3_8 tree7_8 node3_8 node7_8

private theorem rootTreeEq : rootTree = tree3_4 := rfl

theorem rootTreeOK : treeOK 3 4 rootTree = true := by
  rw [rootTreeEq]; exact node3_4.1

theorem rootCovers : covers root rootTree = true := by
  rw [rootTreeEq]; exact node3_4.2

theorem closedProjection (pay : ∀ s, Selected selectedBank s → Transfer (27*s)) :
    ∀ n, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n :=
  classicalClosure rootTreeOK rootCovers pay

end R370RemProjection
