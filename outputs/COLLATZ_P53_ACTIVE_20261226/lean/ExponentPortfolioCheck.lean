import Q19Exact
namespace ExponentPortfolioCheck
open Phase85Unweighted P53Balance
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def leaf (p : Prog) : Bool := decide (Q19Exact.checkLeaf p ∧ Q19Exact.separate p ∧ Q19Exact.neq p 167 ∧ Q19Exact.neq p 1021 ∧ AvoidGate p.a p.d ∧ AutoRank.high weights522 p.a p.d=1)
structure Row where
  k : Nat
  a : Nat
  fresh : Bool
  deriving DecidableEq
def d : Nat := 2^27*243
def J1 (r : Row) : Prog := ⟨1296*r.a-27,1296*d⟩
def K (r : Row) : Prog := ⟨1536*r.a-47,1536*d⟩
def J2 (r : Row) : Prog := ⟨(128*r.a-7)/3,128*d/3⟩
def JP (r : Row) : Prog := ⟨(16384*r.a-917)/9,16384*d/9⟩
def valid (r : Row) : Bool := leaf (J1 r) && (if r.fresh then leaf (K r) && leaf (JP r) else leaf (J2 r))
def rows0 : List Row := [
  ⟨0,15837691904,false⟩,
  ⟨1,20266876928,true⟩,
  ⟨2,29527900160,false⟩,
  ⟨3,7381975040,false⟩,
  ⟨4,26306674688,true⟩,
  ⟨5,6576668672,false⟩,
  ⟨6,9797894144,false⟩,
  ⟨8,27111981056,false⟩]
theorem rows0_ok : rows0.all valid = true := by decide +kernel
def rows1 : List Row := [
  ⟨9,23085449216,false⟩,
  ⟨11,25904021504,false⟩,
  ⟨12,14629732352,false⟩,
  ⟨13,11811160064,true⟩,
  ⟨14,2952790016,false⟩,
  ⟨15,17045651456,false⟩,
  ⟨17,23488102400,false⟩,
  ⟨18,30333206528,false⟩]
theorem rows1_ok : rows1.all valid = true := by decide +kernel
def rows2 : List Row := [
  ⟨19,23890755584,true⟩,
  ⟨20,22280142848,false⟩,
  ⟨22,29930553344,true⟩,
  ⟨23,31943819264,false⟩,
  ⟨24,24293408768,false⟩,
  ⟨26,19864223744,false⟩,
  ⟨27,4966055936,false⟩,
  ⟨28,9395240960,true⟩]
theorem rows2_ok : rows2.all valid = true := by decide +kernel
def rows3 : List Row := [
  ⟨29,18656264192,false⟩,
  ⟨30,29125246976,false⟩,
  ⟨31,15435038720,true⟩,
  ⟨32,28319940608,false⟩,
  ⟨33,31541166080,false⟩,
  ⟨35,16240345088,false⟩,
  ⟨36,12213813248,false⟩,
  ⟨37,27514634240,true⟩]
theorem rows3_ok : rows3.all valid = true := by decide +kernel
def rows4 : List Row := [
  ⟨38,15032385536,false⟩,
  ⟨39,3758096384,false⟩,
  ⟨40,939524096,true⟩,
  ⟨41,24696061952,false⟩,
  ⟨42,6174015488,false⟩,
  ⟨44,12616466432,false⟩,
  ⟨45,19461570560,false⟩,
  ⟨46,13019119616,true⟩]
theorem rows4_ok : rows4.all valid = true := by decide +kernel
def rows5 : List Row := [
  ⟨47,11408506880,false⟩,
  ⟨49,19058917376,true⟩,
  ⟨50,21072183296,false⟩,
  ⟨51,13421772800,false⟩,
  ⟨53,8992587776,false⟩,
  ⟨54,26709327872,false⟩,
  ⟨55,31138512896,true⟩,
  ⟨56,7784628224,false⟩]
theorem rows5_ok : rows5.all valid = true := by decide +kernel
def rows6 : List Row := [
  ⟨57,18253611008,false⟩,
  ⟨58,4563402752,true⟩,
  ⟨59,17448304640,false⟩,
  ⟨60,20669530112,false⟩,
  ⟨62,5368709120,false⟩,
  ⟨63,1342177280,false⟩,
  ⟨64,16642998272,true⟩,
  ⟨65,4160749568,false⟩]
theorem rows6_ok : rows6.all valid = true := by decide +kernel
def rows7 : List Row := [
  ⟨66,25501368320,false⟩,
  ⟨67,22682796032,true⟩,
  ⟨68,13824425984,false⟩,
  ⟨69,27917287424,false⟩,
  ⟨71,1744830464,false⟩,
  ⟨72,8589934592,false⟩,
  ⟨73,2147483648,true⟩,
  ⟨74,536870912,false⟩]
theorem rows7_ok : rows7.all valid = true := by decide +kernel
def rows8 : List Row := [
  ⟨76,8187281408,true⟩,
  ⟨77,10200547328,false⟩,
  ⟨78,2550136832,false⟩,
  ⟨80,30735859712,false⟩]
theorem rows8_ok : rows8.all valid = true := by decide +kernel
def rows : List Row := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8
theorem rows_ok : rows.all valid=true := by simp only [rows,List.all_append,rows0_ok,rows1_ok,rows2_ok,rows3_ok,rows4_ok,rows5_ok,rows6_ok,rows7_ok,rows8_ok,Bool.and_true]
theorem rows_length : rows.length=68 := by decide +kernel
#print axioms rows_ok
#print axioms rows_length
end ExponentPortfolioCheck
