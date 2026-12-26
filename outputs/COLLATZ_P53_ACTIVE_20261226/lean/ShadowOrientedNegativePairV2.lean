import ShadowOrientedMinimumRegion
namespace ShadowOrientedNegativePairV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def left (v : Prog) : Prog := ⟨v.a-1,v.d⟩
def right (v : Prog) : Prog := ⟨2*v.a-1,2*v.d⟩
def budgetN (v : Prog) : Prog := ⟨10*v.a,10*v.d⟩
def validN (rev : Bool) (c : Row) : Bool :=
  ShadowOrientedExternalChecker.pathOK (budgetN c.v) rev (left c.v) c.terminal c.p &&
  ShadowOrientedExternalChecker.pathOK (budgetN c.v) (!rev) (right c.v) c.terminal c.q

theorem leftAt (v : Prog) (pos : 0<v.a) (t : Nat) :
    (left v).at t=v.at t-1 := by change v.a-1+v.d*t=v.a+v.d*t-1; omega
theorem rightAt (v : Prog) (pos : 0<v.a) (t : Nat) :
    (right v).at t=2*v.at t-1 := by change 2*v.a-1+(2*v.d)*t=2*(v.a+v.d*t)-1; rw [Nat.mul_add,Nat.mul_assoc]; omega
theorem budgetAt (v : Prog) (t : Nat) : (budgetN v).at t=10*v.at t := by
  unfold budgetN Prog.at; rw [Nat.mul_add,Nat.mul_assoc]

def good : List Row := [
  ⟨⟨27,1728⟩,⟨40,2592⟩,[⟨.forward,⟨13,864⟩⟩,⟨.forward,⟨20,1296⟩⟩,⟨.backward,⟨40,2592⟩⟩],[⟨.forward,⟨80,5184⟩⟩,⟨.forward,⟨40,2592⟩⟩]⟩,
  ⟨⟨54,1728⟩,⟨242,7776⟩,[⟨.forward,⟨80,2592⟩⟩,⟨.forward,⟨40,1296⟩⟩,⟨.forward,⟨20,648⟩⟩,⟨.lift ⟨6,216⟩,⟨182,5832⟩⟩,⟨.backward,⟨121,3888⟩⟩,⟨.backward,⟨242,7776⟩⟩],[⟨.forward,⟨161,5184⟩⟩,⟨.forward,⟨242,7776⟩⟩]⟩,
  ⟨⟨81,1728⟩,⟨53,1152⟩,[⟨.backward,⟨53,1152⟩⟩],[⟨.forward,⟨242,5184⟩⟩,⟨.forward,⟨121,2592⟩⟩,⟨.forward,⟨182,3888⟩⟩,⟨.drop ⟨6,144⟩,⟨20,432⟩⟩,⟨.backward,⟨40,864⟩⟩,⟨.backward,⟨80,1728⟩⟩,⟨.backward,⟨53,1152⟩⟩]⟩,
  ⟨⟨108,1728⟩,⟨91,1458⟩,[⟨.forward,⟨161,2592⟩⟩,⟨.forward,⟨242,3888⟩⟩,⟨.forward,⟨121,1944⟩⟩,⟨.forward,⟨182,2916⟩⟩,⟨.forward,⟨91,1458⟩⟩],[⟨.forward,⟨323,5184⟩⟩,⟨.forward,⟨485,7776⟩⟩,⟨.forward,⟨728,11664⟩⟩,⟨.forward,⟨364,5832⟩⟩,⟨.forward,⟨182,2916⟩⟩,⟨.forward,⟨91,1458⟩⟩]⟩,
  ⟨⟨135,1728⟩,⟨404,5184⟩,[⟨.forward,⟨67,864⟩⟩,⟨.forward,⟨101,1296⟩⟩,⟨.backward,⟨202,2592⟩⟩,⟨.backward,⟨404,5184⟩⟩],[⟨.forward,⟨404,5184⟩⟩]⟩,
  ⟨⟨162,1728⟩,⟨242,2592⟩,[⟨.forward,⟨242,2592⟩⟩],[⟨.forward,⟨485,5184⟩⟩,⟨.forward,⟨728,7776⟩⟩,⟨.forward,⟨364,3888⟩⟩,⟨.forward,⟨182,1944⟩⟩,⟨.backward,⟨121,1296⟩⟩,⟨.backward,⟨242,2592⟩⟩]⟩,
  ⟨⟨189,1728⟩,⟨71,648⟩,[⟨.forward,⟨94,864⟩⟩,⟨.forward,⟨47,432⟩⟩,⟨.forward,⟨71,648⟩⟩],[⟨.forward,⟨566,5184⟩⟩,⟨.forward,⟨283,2592⟩⟩,⟨.forward,⟨425,3888⟩⟩,⟨.drop ⟨15,144⟩,⟨47,432⟩⟩,⟨.forward,⟨71,648⟩⟩]⟩,
  ⟨⟨216,1728⟩,⟨1640,13122⟩,[⟨.forward,⟨323,2592⟩⟩,⟨.forward,⟨485,3888⟩⟩,⟨.forward,⟨728,5832⟩⟩,⟨.forward,⟨364,2916⟩⟩,⟨.forward,⟨182,1458⟩⟩,⟨.lift ⟨60,486⟩,⟨1640,13122⟩⟩],[⟨.forward,⟨647,5184⟩⟩,⟨.forward,⟨971,7776⟩⟩,⟨.forward,⟨1457,11664⟩⟩,⟨.forward,⟨2186,17496⟩⟩,⟨.forward,⟨1093,8748⟩⟩,⟨.forward,⟨1640,13122⟩⟩]⟩,
  ⟨⟨243,1728⟩,⟨206,1458⟩,[⟨.forward,⟨121,864⟩⟩,⟨.forward,⟨182,1296⟩⟩,⟨.forward,⟨91,648⟩⟩,⟨.forward,⟨137,972⟩⟩,⟨.forward,⟨206,1458⟩⟩],[⟨.forward,⟨728,5184⟩⟩,⟨.forward,⟨364,2592⟩⟩,⟨.forward,⟨182,1296⟩⟩,⟨.forward,⟨91,648⟩⟩,⟨.forward,⟨137,972⟩⟩,⟨.forward,⟨206,1458⟩⟩]⟩,
  ⟨⟨270,1728⟩,⟨202,1296⟩,[⟨.forward,⟨404,2592⟩⟩,⟨.forward,⟨202,1296⟩⟩],[⟨.forward,⟨809,5184⟩⟩,⟨.forward,⟨1214,7776⟩⟩,⟨.forward,⟨607,3888⟩⟩,⟨.forward,⟨911,5832⟩⟩,⟨.drop ⟨33,216⟩,⟨101,648⟩⟩,⟨.backward,⟨202,1296⟩⟩]⟩,
  ⟨⟨297,1728⟩,⟨506,2916⟩,[⟨.forward,⟨148,864⟩⟩,⟨.forward,⟨74,432⟩⟩,⟨.forward,⟨37,216⟩⟩,⟨.forward,⟨56,324⟩⟩,⟨.lift ⟨18,108⟩,⟨506,2916⟩⟩],[⟨.forward,⟨890,5184⟩⟩,⟨.forward,⟨445,2592⟩⟩,⟨.forward,⟨668,3888⟩⟩,⟨.drop ⟨24,144⟩,⟨74,432⟩⟩,⟨.forward,⟨37,216⟩⟩,⟨.forward,⟨56,324⟩⟩,⟨.lift ⟨18,108⟩,⟨506,2916⟩⟩]⟩,
  ⟨⟨324,1728⟩,⟨1640,8748⟩,[⟨.forward,⟨485,2592⟩⟩,⟨.forward,⟨728,3888⟩⟩,⟨.forward,⟨364,1944⟩⟩,⟨.forward,⟨182,972⟩⟩,⟨.lift ⟨60,324⟩,⟨1640,8748⟩⟩],[⟨.forward,⟨971,5184⟩⟩,⟨.forward,⟨1457,7776⟩⟩,⟨.forward,⟨2186,11664⟩⟩,⟨.forward,⟨1093,5832⟩⟩,⟨.forward,⟨1640,8748⟩⟩]⟩,
  ⟨⟨351,1728⟩,⟨700,3456⟩,[⟨.backward,⟨700,3456⟩⟩],[⟨.forward,⟨1052,5184⟩⟩,⟨.forward,⟨526,2592⟩⟩,⟨.forward,⟨263,1296⟩⟩,⟨.backward,⟨175,864⟩⟩,⟨.backward,⟨350,1728⟩⟩,⟨.backward,⟨700,3456⟩⟩]⟩,
  ⟨⟨378,1728⟩,⟨566,2592⟩,[⟨.forward,⟨566,2592⟩⟩],[⟨.forward,⟨1133,5184⟩⟩,⟨.forward,⟨1700,7776⟩⟩,⟨.forward,⟨850,3888⟩⟩,⟨.forward,⟨425,1944⟩⟩,⟨.backward,⟨283,1296⟩⟩,⟨.backward,⟨566,2592⟩⟩]⟩,
  ⟨⟨405,1728⟩,⟨4102,17496⟩,[⟨.forward,⟨202,864⟩⟩,⟨.forward,⟨101,432⟩⟩,⟨.lift ⟨33,144⟩,⟨911,3888⟩⟩,⟨.forward,⟨1367,5832⟩⟩,⟨.forward,⟨2051,8748⟩⟩,⟨.backward,⟨4102,17496⟩⟩],[⟨.forward,⟨1214,5184⟩⟩,⟨.forward,⟨607,2592⟩⟩,⟨.forward,⟨911,3888⟩⟩,⟨.forward,⟨1367,5832⟩⟩,⟨.forward,⟨2051,8748⟩⟩,⟨.backward,⟨4102,17496⟩⟩]⟩,
  ⟨⟨432,1728⟩,⟨4598,18432⟩,[⟨.lift ⟨143,576⟩,⟨3881,15552⟩⟩,⟨.backward,⟨2587,10368⟩⟩,⟨.backward,⟨5174,20736⟩⟩,⟨.backward,⟨3449,13824⟩⟩,⟨.backward,⟨2299,9216⟩⟩,⟨.backward,⟨4598,18432⟩⟩],[⟨.backward,⟨575,2304⟩⟩,⟨.backward,⟨383,1536⟩⟩,⟨.lift ⟨127,512⟩,⟨3449,13824⟩⟩,⟨.backward,⟨2299,9216⟩⟩,⟨.backward,⟨4598,18432⟩⟩]⟩,
  ⟨⟨459,1728⟩,⟨2752,10368⟩,[⟨.forward,⟨229,864⟩⟩,⟨.forward,⟨344,1296⟩⟩,⟨.backward,⟨688,2592⟩⟩,⟨.backward,⟨1376,5184⟩⟩,⟨.backward,⟨2752,10368⟩⟩],[⟨.forward,⟨1376,5184⟩⟩,⟨.backward,⟨2752,10368⟩⟩]⟩,
  ⟨⟨486,1728⟩,⟨121,432⟩,[⟨.forward,⟨728,2592⟩⟩,⟨.forward,⟨364,1296⟩⟩,⟨.forward,⟨182,648⟩⟩,⟨.backward,⟨121,432⟩⟩],[⟨.forward,⟨1457,5184⟩⟩,⟨.forward,⟨2186,7776⟩⟩,⟨.forward,⟨1093,3888⟩⟩,⟨.forward,⟨1640,5832⟩⟩,⟨.drop ⟨60,216⟩,⟨182,648⟩⟩,⟨.backward,⟨121,432⟩⟩]⟩,
  ⟨⟨513,1728⟩,⟨112,384⟩,[⟨.forward,⟨256,864⟩⟩,⟨.forward,⟨128,432⟩⟩,⟨.drop ⟨4,16⟩,⟨14,48⟩⟩,⟨.backward,⟨28,96⟩⟩,⟨.backward,⟨56,192⟩⟩,⟨.backward,⟨112,384⟩⟩],[⟨.forward,⟨1538,5184⟩⟩,⟨.forward,⟨769,2592⟩⟩,⟨.forward,⟨1154,3888⟩⟩,⟨.drop ⟨42,144⟩,⟨128,432⟩⟩,⟨.drop ⟨4,16⟩,⟨14,48⟩⟩,⟨.backward,⟨28,96⟩⟩,⟨.backward,⟨56,192⟩⟩,⟨.backward,⟨112,384⟩⟩]⟩,
  ⟨⟨540,1728⟩,⟨1822,5832⟩,[⟨.forward,⟨809,2592⟩⟩,⟨.forward,⟨1214,3888⟩⟩,⟨.forward,⟨607,1944⟩⟩,⟨.forward,⟨911,2916⟩⟩,⟨.backward,⟨1822,5832⟩⟩],[⟨.forward,⟨1619,5184⟩⟩,⟨.forward,⟨2429,7776⟩⟩,⟨.forward,⟨3644,11664⟩⟩,⟨.forward,⟨1822,5832⟩⟩]⟩,
  ⟨⟨567,1728⟩,⟨2552,7776⟩,[⟨.forward,⟨283,864⟩⟩,⟨.forward,⟨425,1296⟩⟩,⟨.forward,⟨638,1944⟩⟩,⟨.backward,⟨1276,3888⟩⟩,⟨.backward,⟨2552,7776⟩⟩],[⟨.forward,⟨1700,5184⟩⟩,⟨.forward,⟨850,2592⟩⟩,⟨.forward,⟨425,1296⟩⟩,⟨.forward,⟨638,1944⟩⟩,⟨.backward,⟨1276,3888⟩⟩,⟨.backward,⟨2552,7776⟩⟩]⟩,
  ⟨⟨594,1728⟩,⟨334,972⟩,[⟨.forward,⟨890,2592⟩⟩,⟨.forward,⟨445,1296⟩⟩,⟨.forward,⟨668,1944⟩⟩,⟨.forward,⟨334,972⟩⟩],[⟨.forward,⟨1781,5184⟩⟩,⟨.forward,⟨2672,7776⟩⟩,⟨.forward,⟨1336,3888⟩⟩,⟨.forward,⟨668,1944⟩⟩,⟨.forward,⟨334,972⟩⟩]⟩,
  ⟨⟨621,1728⟩,⟨136,384⟩,[⟨.forward,⟨310,864⟩⟩,⟨.forward,⟨155,432⟩⟩,⟨.drop ⟨5,16⟩,⟨17,48⟩⟩,⟨.backward,⟨34,96⟩⟩,⟨.backward,⟨68,192⟩⟩,⟨.backward,⟨136,384⟩⟩],[⟨.forward,⟨1862,5184⟩⟩,⟨.forward,⟨931,2592⟩⟩,⟨.forward,⟨1397,3888⟩⟩,⟨.drop ⟨51,144⟩,⟨155,432⟩⟩,⟨.drop ⟨5,16⟩,⟨17,48⟩⟩,⟨.backward,⟨34,96⟩⟩,⟨.backward,⟨68,192⟩⟩,⟨.backward,⟨136,384⟩⟩]⟩,
  ⟨⟨648,1728⟩,⟨1640,4374⟩,[⟨.forward,⟨971,2592⟩⟩,⟨.forward,⟨1457,3888⟩⟩,⟨.forward,⟨2186,5832⟩⟩,⟨.forward,⟨1093,2916⟩⟩,⟨.forward,⟨1640,4374⟩⟩],[⟨.forward,⟨1943,5184⟩⟩,⟨.forward,⟨2915,7776⟩⟩,⟨.forward,⟨4373,11664⟩⟩,⟨.forward,⟨6560,17496⟩⟩,⟨.forward,⟨3280,8748⟩⟩,⟨.forward,⟨1640,4374⟩⟩]⟩,
  ⟨⟨675,1728⟩,⟨4048,10368⟩,[⟨.forward,⟨337,864⟩⟩,⟨.forward,⟨506,1296⟩⟩,⟨.backward,⟨1012,2592⟩⟩,⟨.backward,⟨2024,5184⟩⟩,⟨.backward,⟨4048,10368⟩⟩],[⟨.forward,⟨2024,5184⟩⟩,⟨.backward,⟨4048,10368⟩⟩]⟩,
  ⟨⟨702,1728⟩,⟨19,48⟩,[⟨.forward,⟨1052,2592⟩⟩,⟨.forward,⟨526,1296⟩⟩,⟨.forward,⟨263,648⟩⟩,⟨.drop ⟨9,24⟩,⟨29,72⟩⟩,⟨.backward,⟨19,48⟩⟩],[⟨.forward,⟨2105,5184⟩⟩,⟨.forward,⟨3158,7776⟩⟩,⟨.forward,⟨1579,3888⟩⟩,⟨.forward,⟨2369,5832⟩⟩,⟨.drop ⟨87,216⟩,⟨263,648⟩⟩,⟨.drop ⟨9,24⟩,⟨29,72⟩⟩,⟨.backward,⟨19,48⟩⟩]⟩,
  ⟨⟨729,1728⟩,⟨242,576⟩,[⟨.forward,⟨364,864⟩⟩,⟨.forward,⟨182,432⟩⟩,⟨.backward,⟨121,288⟩⟩,⟨.backward,⟨242,576⟩⟩],[⟨.forward,⟨2186,5184⟩⟩,⟨.forward,⟨1093,2592⟩⟩,⟨.forward,⟨1640,3888⟩⟩,⟨.drop ⟨60,144⟩,⟨182,432⟩⟩,⟨.backward,⟨121,288⟩⟩,⟨.backward,⟨242,576⟩⟩]⟩,
  ⟨⟨756,1728⟩,⟨2551,5832⟩,[⟨.forward,⟨1133,2592⟩⟩,⟨.forward,⟨1700,3888⟩⟩,⟨.forward,⟨850,1944⟩⟩,⟨.forward,⟨425,972⟩⟩,⟨.lift ⟨141,324⟩,⟨3827,8748⟩⟩,⟨.backward,⟨2551,5832⟩⟩],[⟨.forward,⟨2267,5184⟩⟩,⟨.forward,⟨3401,7776⟩⟩,⟨.forward,⟨5102,11664⟩⟩,⟨.forward,⟨2551,5832⟩⟩]⟩,
  ⟨⟨783,1728⟩,⟨587,1296⟩,[⟨.forward,⟨391,864⟩⟩,⟨.forward,⟨587,1296⟩⟩],[⟨.forward,⟨2348,5184⟩⟩,⟨.forward,⟨1174,2592⟩⟩,⟨.forward,⟨587,1296⟩⟩]⟩,
  ⟨⟨810,1728⟩,⟨7288,15552⟩,[⟨.forward,⟨1214,2592⟩⟩,⟨.forward,⟨607,1296⟩⟩,⟨.forward,⟨911,1944⟩⟩,⟨.backward,⟨1822,3888⟩⟩,⟨.backward,⟨3644,7776⟩⟩,⟨.backward,⟨7288,15552⟩⟩],[⟨.forward,⟨2429,5184⟩⟩,⟨.forward,⟨3644,7776⟩⟩,⟨.backward,⟨7288,15552⟩⟩]⟩,
  ⟨⟨837,1728⟩,⟨557,1152⟩,[⟨.backward,⟨557,1152⟩⟩],[⟨.forward,⟨2510,5184⟩⟩,⟨.forward,⟨1255,2592⟩⟩,⟨.forward,⟨1883,3888⟩⟩,⟨.drop ⟨69,144⟩,⟨209,432⟩⟩,⟨.backward,⟨418,864⟩⟩,⟨.backward,⟨836,1728⟩⟩,⟨.backward,⟨557,1152⟩⟩]⟩,
  ⟨⟨864,1728⟩,⟨1727,3456⟩,[⟨.lift ⟨287,576⟩,⟨7769,15552⟩⟩,⟨.backward,⟨5179,10368⟩⟩,⟨.backward,⟨10358,20736⟩⟩,⟨.backward,⟨6905,13824⟩⟩,⟨.drop ⟨255,512⟩,⟨767,1536⟩⟩,⟨.forward,⟨1151,2304⟩⟩,⟨.forward,⟨1727,3456⟩⟩],[]⟩,
  ⟨⟨891,1728⟩,⟨1780,3456⟩,[⟨.backward,⟨1780,3456⟩⟩],[⟨.forward,⟨2672,5184⟩⟩,⟨.forward,⟨1336,2592⟩⟩,⟨.forward,⟨668,1296⟩⟩,⟨.backward,⟨445,864⟩⟩,⟨.backward,⟨890,1728⟩⟩,⟨.backward,⟨1780,3456⟩⟩]⟩,
  ⟨⟨918,1728⟩,⟨2324,4374⟩,[⟨.forward,⟨1376,2592⟩⟩,⟨.forward,⟨688,1296⟩⟩,⟨.forward,⟨344,648⟩⟩,⟨.lift ⟨114,216⟩,⟨3098,5832⟩⟩,⟨.forward,⟨1549,2916⟩⟩,⟨.forward,⟨2324,4374⟩⟩],[⟨.forward,⟨2753,5184⟩⟩,⟨.forward,⟨4130,7776⟩⟩,⟨.forward,⟨2065,3888⟩⟩,⟨.forward,⟨3098,5832⟩⟩,⟨.forward,⟨1549,2916⟩⟩,⟨.forward,⟨2324,4374⟩⟩]⟩,
  ⟨⟨945,1728⟩,⟨8504,15552⟩,[⟨.forward,⟨472,864⟩⟩,⟨.forward,⟨236,432⟩⟩,⟨.lift ⟨78,144⟩,⟨2126,3888⟩⟩,⟨.backward,⟨4252,7776⟩⟩,⟨.backward,⟨8504,15552⟩⟩],[⟨.forward,⟨2834,5184⟩⟩,⟨.forward,⟨1417,2592⟩⟩,⟨.forward,⟨2126,3888⟩⟩,⟨.backward,⟨4252,7776⟩⟩,⟨.backward,⟨8504,15552⟩⟩]⟩,
  ⟨⟨972,1728⟩,⟨6560,11664⟩,[⟨.forward,⟨1457,2592⟩⟩,⟨.forward,⟨2186,3888⟩⟩,⟨.forward,⟨1093,1944⟩⟩,⟨.forward,⟨1640,2916⟩⟩,⟨.backward,⟨3280,5832⟩⟩,⟨.backward,⟨6560,11664⟩⟩],[⟨.forward,⟨2915,5184⟩⟩,⟨.forward,⟨4373,7776⟩⟩,⟨.forward,⟨6560,11664⟩⟩]⟩,
  ⟨⟨999,1728⟩,⟨11984,20736⟩,[⟨.forward,⟨499,864⟩⟩,⟨.forward,⟨749,1296⟩⟩,⟨.backward,⟨1498,2592⟩⟩,⟨.backward,⟨2996,5184⟩⟩,⟨.backward,⟨5992,10368⟩⟩,⟨.backward,⟨11984,20736⟩⟩],[⟨.forward,⟨2996,5184⟩⟩,⟨.backward,⟨5992,10368⟩⟩,⟨.backward,⟨11984,20736⟩⟩]⟩,
  ⟨⟨1026,1728⟩,⟨577,972⟩,[⟨.forward,⟨1538,2592⟩⟩,⟨.forward,⟨769,1296⟩⟩,⟨.forward,⟨1154,1944⟩⟩,⟨.forward,⟨577,972⟩⟩],[⟨.forward,⟨3077,5184⟩⟩,⟨.forward,⟨4616,7776⟩⟩,⟨.forward,⟨2308,3888⟩⟩,⟨.forward,⟨1154,1944⟩⟩,⟨.forward,⟨577,972⟩⟩]⟩,
  ⟨⟨1053,1728⟩,⟨7108,11664⟩,[⟨.forward,⟨526,864⟩⟩,⟨.forward,⟨263,432⟩⟩,⟨.lift ⟨87,144⟩,⟨2369,3888⟩⟩,⟨.forward,⟨3554,5832⟩⟩,⟨.backward,⟨7108,11664⟩⟩],[⟨.forward,⟨3158,5184⟩⟩,⟨.forward,⟨1579,2592⟩⟩,⟨.forward,⟨2369,3888⟩⟩,⟨.forward,⟨3554,5832⟩⟩,⟨.backward,⟨7108,11664⟩⟩]⟩,
  ⟨⟨1080,1728⟩,⟨5467,8748⟩,[⟨.forward,⟨1619,2592⟩⟩,⟨.forward,⟨2429,3888⟩⟩,⟨.forward,⟨3644,5832⟩⟩,⟨.forward,⟨1822,2916⟩⟩,⟨.forward,⟨911,1458⟩⟩,⟨.lift ⟨303,486⟩,⟨8201,13122⟩⟩,⟨.backward,⟨5467,8748⟩⟩],[⟨.forward,⟨3239,5184⟩⟩,⟨.forward,⟨4859,7776⟩⟩,⟨.forward,⟨7289,11664⟩⟩,⟨.forward,⟨10934,17496⟩⟩,⟨.forward,⟨5467,8748⟩⟩]⟩,
  ⟨⟨1107,1728⟩,⟨553,864⟩,[⟨.forward,⟨553,864⟩⟩],[⟨.forward,⟨3320,5184⟩⟩,⟨.forward,⟨1660,2592⟩⟩,⟨.forward,⟨830,1296⟩⟩,⟨.backward,⟨553,864⟩⟩]⟩,
  ⟨⟨1134,1728⟩,⟨566,864⟩,[⟨.forward,⟨1700,2592⟩⟩,⟨.forward,⟨850,1296⟩⟩,⟨.forward,⟨425,648⟩⟩,⟨.backward,⟨283,432⟩⟩,⟨.backward,⟨566,864⟩⟩],[⟨.forward,⟨3401,5184⟩⟩,⟨.forward,⟨5102,7776⟩⟩,⟨.forward,⟨2551,3888⟩⟩,⟨.forward,⟨3827,5832⟩⟩,⟨.drop ⟨141,216⟩,⟨425,648⟩⟩,⟨.backward,⟨283,432⟩⟩,⟨.backward,⟨566,864⟩⟩]⟩,
  ⟨⟨1161,1728⟩,⟨257,384⟩,[⟨.forward,⟨580,864⟩⟩,⟨.forward,⟨290,432⟩⟩,⟨.backward,⟨193,288⟩⟩,⟨.backward,⟨386,576⟩⟩,⟨.backward,⟨257,384⟩⟩],[⟨.forward,⟨3482,5184⟩⟩,⟨.forward,⟨1741,2592⟩⟩,⟨.forward,⟨2612,3888⟩⟩,⟨.drop ⟨96,144⟩,⟨290,432⟩⟩,⟨.backward,⟨193,288⟩⟩,⟨.backward,⟨386,576⟩⟩,⟨.backward,⟨257,384⟩⟩]⟩,
  ⟨⟨1188,1728⟩,⟨148,216⟩,[⟨.forward,⟨1781,2592⟩⟩,⟨.forward,⟨2672,3888⟩⟩,⟨.forward,⟨1336,1944⟩⟩,⟨.forward,⟨668,972⟩⟩,⟨.drop ⟨24,36⟩,⟨74,108⟩⟩,⟨.backward,⟨148,216⟩⟩],[⟨.forward,⟨3563,5184⟩⟩,⟨.forward,⟨5345,7776⟩⟩,⟨.forward,⟨8018,11664⟩⟩,⟨.forward,⟨4009,5832⟩⟩,⟨.forward,⟨6014,8748⟩⟩,⟨.drop ⟨222,324⟩,⟨668,972⟩⟩,⟨.drop ⟨24,36⟩,⟨74,108⟩⟩,⟨.backward,⟨148,216⟩⟩]⟩,
  ⟨⟨1215,1728⟩,⟨2429,3456⟩,[⟨.forward,⟨607,864⟩⟩,⟨.forward,⟨911,1296⟩⟩,⟨.backward,⟨1822,2592⟩⟩,⟨.backward,⟨3644,5184⟩⟩,⟨.backward,⟨2429,3456⟩⟩],[]⟩,
  ⟨⟨1242,1728⟩,⟨931,1296⟩,[⟨.forward,⟨1862,2592⟩⟩,⟨.forward,⟨931,1296⟩⟩],[⟨.forward,⟨3725,5184⟩⟩,⟨.forward,⟨5588,7776⟩⟩,⟨.forward,⟨2794,3888⟩⟩,⟨.forward,⟨1397,1944⟩⟩,⟨.backward,⟨931,1296⟩⟩]⟩,
  ⟨⟨1269,1728⟩,⟨212,288⟩,[⟨.forward,⟨634,864⟩⟩,⟨.forward,⟨317,432⟩⟩,⟨.drop ⟨11,16⟩,⟨35,48⟩⟩,⟨.forward,⟨53,72⟩⟩,⟨.backward,⟨106,144⟩⟩,⟨.backward,⟨212,288⟩⟩],[⟨.forward,⟨3806,5184⟩⟩,⟨.forward,⟨1903,2592⟩⟩,⟨.forward,⟨2855,3888⟩⟩,⟨.drop ⟨105,144⟩,⟨317,432⟩⟩,⟨.drop ⟨11,16⟩,⟨35,48⟩⟩,⟨.forward,⟨53,72⟩⟩,⟨.backward,⟨106,144⟩⟩,⟨.backward,⟨212,288⟩⟩]⟩,
  ⟨⟨1296,1728⟩,⟨863,1152⟩,[⟨.backward,⟨863,1152⟩⟩],[⟨.backward,⟨1727,2304⟩⟩,⟨.backward,⟨1151,1536⟩⟩,⟨.lift ⟨383,512⟩,⟨10361,13824⟩⟩,⟨.forward,⟨15542,20736⟩⟩,⟨.forward,⟨7771,10368⟩⟩,⟨.forward,⟨11657,15552⟩⟩,⟨.drop ⟨431,576⟩,⟨1295,1728⟩⟩,⟨.backward,⟨863,1152⟩⟩]⟩,
  ⟨⟨1323,1728⟩,⟨165,216⟩,[⟨.forward,⟨661,864⟩⟩,⟨.forward,⟨992,1296⟩⟩,⟨.forward,⟨496,648⟩⟩,⟨.forward,⟨248,324⟩⟩,⟨.backward,⟨165,216⟩⟩],[⟨.forward,⟨3968,5184⟩⟩,⟨.forward,⟨1984,2592⟩⟩,⟨.forward,⟨992,1296⟩⟩,⟨.forward,⟨496,648⟩⟩,⟨.forward,⟨248,324⟩⟩,⟨.backward,⟨165,216⟩⟩]⟩,
  ⟨⟨1350,1728⟩,⟨3422,4374⟩,[⟨.forward,⟨2024,2592⟩⟩,⟨.forward,⟨1012,1296⟩⟩,⟨.forward,⟨506,648⟩⟩,⟨.forward,⟨253,324⟩⟩,⟨.forward,⟨380,486⟩⟩,⟨.lift ⟨126,162⟩,⟨3422,4374⟩⟩],[⟨.forward,⟨4049,5184⟩⟩,⟨.forward,⟨6074,7776⟩⟩,⟨.forward,⟨3037,3888⟩⟩,⟨.forward,⟨4556,5832⟩⟩,⟨.drop ⟨168,216⟩,⟨506,648⟩⟩,⟨.forward,⟨253,324⟩⟩,⟨.forward,⟨380,486⟩⟩,⟨.lift ⟨126,162⟩,⟨3422,4374⟩⟩]⟩,
  ⟨⟨1377,1728⟩,⟨2324,2916⟩,[⟨.forward,⟨688,864⟩⟩,⟨.forward,⟨344,432⟩⟩,⟨.lift ⟨114,144⟩,⟨3098,3888⟩⟩,⟨.forward,⟨1549,1944⟩⟩,⟨.forward,⟨2324,2916⟩⟩],[⟨.forward,⟨4130,5184⟩⟩,⟨.forward,⟨2065,2592⟩⟩,⟨.forward,⟨3098,3888⟩⟩,⟨.forward,⟨1549,1944⟩⟩,⟨.forward,⟨2324,2916⟩⟩]⟩,
  ⟨⟨1404,1728⟩,⟨9476,11664⟩,[⟨.forward,⟨2105,2592⟩⟩,⟨.forward,⟨3158,3888⟩⟩,⟨.forward,⟨1579,1944⟩⟩,⟨.forward,⟨2369,2916⟩⟩,⟨.backward,⟨4738,5832⟩⟩,⟨.backward,⟨9476,11664⟩⟩],[⟨.forward,⟨4211,5184⟩⟩,⟨.forward,⟨6317,7776⟩⟩,⟨.forward,⟨9476,11664⟩⟩]⟩,
  ⟨⟨1431,1728⟩,⟨953,1152⟩,[⟨.backward,⟨953,1152⟩⟩],[⟨.forward,⟨4292,5184⟩⟩,⟨.forward,⟨2146,2592⟩⟩,⟨.forward,⟨1073,1296⟩⟩,⟨.backward,⟨715,864⟩⟩,⟨.backward,⟨1430,1728⟩⟩,⟨.backward,⟨953,1152⟩⟩]⟩,
  ⟨⟨1458,1728⟩,⟨3280,3888⟩,[⟨.forward,⟨2186,2592⟩⟩,⟨.forward,⟨1093,1296⟩⟩,⟨.forward,⟨1640,1944⟩⟩,⟨.backward,⟨3280,3888⟩⟩],[⟨.forward,⟨4373,5184⟩⟩,⟨.forward,⟨6560,7776⟩⟩,⟨.forward,⟨3280,3888⟩⟩]⟩,
  ⟨⟨1485,1728⟩,⟨62,72⟩,[⟨.forward,⟨742,864⟩⟩,⟨.forward,⟨371,432⟩⟩,⟨.drop ⟨13,16⟩,⟨41,48⟩⟩,⟨.forward,⟨62,72⟩⟩],[⟨.forward,⟨4454,5184⟩⟩,⟨.forward,⟨2227,2592⟩⟩,⟨.forward,⟨3341,3888⟩⟩,⟨.drop ⟨123,144⟩,⟨371,432⟩⟩,⟨.drop ⟨13,16⟩,⟨41,48⟩⟩,⟨.forward,⟨62,72⟩⟩]⟩,
  ⟨⟨1512,1728⟩,⟨7654,8748⟩,[⟨.forward,⟨2267,2592⟩⟩,⟨.forward,⟨3401,3888⟩⟩,⟨.forward,⟨5102,5832⟩⟩,⟨.forward,⟨2551,2916⟩⟩,⟨.forward,⟨3827,4374⟩⟩,⟨.backward,⟨7654,8748⟩⟩],[⟨.forward,⟨4535,5184⟩⟩,⟨.forward,⟨6803,7776⟩⟩,⟨.forward,⟨10205,11664⟩⟩,⟨.forward,⟨15308,17496⟩⟩,⟨.forward,⟨7654,8748⟩⟩]⟩,
  ⟨⟨1539,1728⟩,⟨4616,5184⟩,[⟨.forward,⟨769,864⟩⟩,⟨.forward,⟨1154,1296⟩⟩,⟨.backward,⟨2308,2592⟩⟩,⟨.backward,⟨4616,5184⟩⟩],[⟨.forward,⟨4616,5184⟩⟩]⟩,
  ⟨⟨1566,1728⟩,⟨1762,1944⟩,[⟨.forward,⟨2348,2592⟩⟩,⟨.forward,⟨1174,1296⟩⟩,⟨.forward,⟨587,648⟩⟩,⟨.forward,⟨881,972⟩⟩,⟨.backward,⟨1762,1944⟩⟩],[⟨.forward,⟨4697,5184⟩⟩,⟨.forward,⟨7046,7776⟩⟩,⟨.forward,⟨3523,3888⟩⟩,⟨.forward,⟨5285,5832⟩⟩,⟨.drop ⟨195,216⟩,⟨587,648⟩⟩,⟨.forward,⟨881,972⟩⟩,⟨.backward,⟨1762,1944⟩⟩]⟩,
  ⟨⟨1593,1728⟩,⟨9557,10368⟩,[⟨.forward,⟨796,864⟩⟩,⟨.forward,⟨398,432⟩⟩,⟨.lift ⟨132,144⟩,⟨3584,3888⟩⟩,⟨.backward,⟨7168,7776⟩⟩,⟨.backward,⟨14336,15552⟩⟩,⟨.backward,⟨9557,10368⟩⟩],[⟨.forward,⟨4778,5184⟩⟩,⟨.forward,⟨2389,2592⟩⟩,⟨.forward,⟨3584,3888⟩⟩,⟨.backward,⟨7168,7776⟩⟩,⟨.backward,⟨14336,15552⟩⟩,⟨.backward,⟨9557,10368⟩⟩]⟩,
  ⟨⟨1620,1728⟩,⟨5467,5832⟩,[⟨.forward,⟨2429,2592⟩⟩,⟨.forward,⟨3644,3888⟩⟩,⟨.forward,⟨1822,1944⟩⟩,⟨.forward,⟨911,972⟩⟩,⟨.lift ⟨303,324⟩,⟨8201,8748⟩⟩,⟨.backward,⟨5467,5832⟩⟩],[⟨.forward,⟨4859,5184⟩⟩,⟨.forward,⟨7289,7776⟩⟩,⟨.forward,⟨10934,11664⟩⟩,⟨.forward,⟨5467,5832⟩⟩]⟩,
  ⟨⟨1647,1728⟩,⟨2195,2304⟩,[⟨.forward,⟨823,864⟩⟩,⟨.forward,⟨1235,1296⟩⟩,⟨.backward,⟨2470,2592⟩⟩,⟨.backward,⟨4940,5184⟩⟩,⟨.backward,⟨3293,3456⟩⟩,⟨.backward,⟨2195,2304⟩⟩],[⟨.backward,⟨2195,2304⟩⟩]⟩,
  ⟨⟨1674,1728⟩,⟨5650,5832⟩,[⟨.forward,⟨2510,2592⟩⟩,⟨.forward,⟨1255,1296⟩⟩,⟨.forward,⟨1883,1944⟩⟩,⟨.forward,⟨2825,2916⟩⟩,⟨.backward,⟨5650,5832⟩⟩],[⟨.forward,⟨5021,5184⟩⟩,⟨.forward,⟨7532,7776⟩⟩,⟨.forward,⟨3766,3888⟩⟩,⟨.forward,⟨1883,1944⟩⟩,⟨.forward,⟨2825,2916⟩⟩,⟨.backward,⟨5650,5832⟩⟩]⟩,
  ⟨⟨1701,1728⟩,⟨425,432⟩,[⟨.forward,⟨850,864⟩⟩,⟨.forward,⟨425,432⟩⟩],[⟨.forward,⟨5102,5184⟩⟩,⟨.forward,⟨2551,2592⟩⟩,⟨.forward,⟨3827,3888⟩⟩,⟨.drop ⟨141,144⟩,⟨425,432⟩⟩]⟩,
  ⟨⟨1728,1728⟩,⟨4092,4096⟩,[⟨.lift ⟨575,576⟩,⟨15545,15552⟩⟩,⟨.backward,⟨10363,10368⟩⟩,⟨.backward,⟨20726,20736⟩⟩,⟨.backward,⟨13817,13824⟩⟩,⟨.drop ⟨511,512⟩,⟨1535,1536⟩⟩,⟨.backward,⟨1023,1024⟩⟩,⟨.backward,⟨2046,2048⟩⟩,⟨.backward,⟨4092,4096⟩⟩],[⟨.backward,⟨2303,2304⟩⟩,⟨.backward,⟨1535,1536⟩⟩,⟨.backward,⟨1023,1024⟩⟩,⟨.backward,⟨2046,2048⟩⟩,⟨.backward,⟨4092,4096⟩⟩]⟩
]
theorem goodOK : good.all (validN false)=true := by decide +kernel
theorem goodCover : (List.range 64).all (fun i => good.any (fun c => decide (c.v.a=27*(i+1) ∧ c.v.d=1728)))=true := by decide +kernel
def bad : List Row := [
  ⟨⟨27,1728⟩,⟨40,2592⟩,[⟨.forward,⟨13,864⟩⟩,⟨.forward,⟨20,1296⟩⟩,⟨.backward,⟨40,2592⟩⟩],[⟨.forward,⟨80,5184⟩⟩,⟨.forward,⟨40,2592⟩⟩]⟩,
  ⟨⟨54,1728⟩,⟨242,7776⟩,[⟨.forward,⟨80,2592⟩⟩,⟨.forward,⟨40,1296⟩⟩,⟨.forward,⟨20,648⟩⟩,⟨.lift ⟨6,216⟩,⟨182,5832⟩⟩,⟨.backward,⟨121,3888⟩⟩,⟨.backward,⟨242,7776⟩⟩],[⟨.forward,⟨161,5184⟩⟩,⟨.forward,⟨242,7776⟩⟩]⟩,
  ⟨⟨81,1728⟩,⟨53,1152⟩,[⟨.backward,⟨53,1152⟩⟩],[⟨.forward,⟨242,5184⟩⟩,⟨.forward,⟨121,2592⟩⟩,⟨.forward,⟨182,3888⟩⟩,⟨.drop ⟨6,144⟩,⟨20,432⟩⟩,⟨.backward,⟨40,864⟩⟩,⟨.backward,⟨80,1728⟩⟩,⟨.backward,⟨53,1152⟩⟩]⟩,
  ⟨⟨108,1728⟩,⟨91,1458⟩,[⟨.forward,⟨161,2592⟩⟩,⟨.forward,⟨242,3888⟩⟩,⟨.forward,⟨121,1944⟩⟩,⟨.forward,⟨182,2916⟩⟩,⟨.forward,⟨91,1458⟩⟩],[⟨.forward,⟨323,5184⟩⟩,⟨.forward,⟨485,7776⟩⟩,⟨.forward,⟨728,11664⟩⟩,⟨.forward,⟨364,5832⟩⟩,⟨.forward,⟨182,2916⟩⟩,⟨.forward,⟨91,1458⟩⟩]⟩,
  ⟨⟨135,1728⟩,⟨404,5184⟩,[⟨.forward,⟨67,864⟩⟩,⟨.forward,⟨101,1296⟩⟩,⟨.backward,⟨202,2592⟩⟩,⟨.backward,⟨404,5184⟩⟩],[⟨.forward,⟨404,5184⟩⟩]⟩,
  ⟨⟨162,1728⟩,⟨242,2592⟩,[⟨.forward,⟨242,2592⟩⟩],[⟨.forward,⟨485,5184⟩⟩,⟨.forward,⟨728,7776⟩⟩,⟨.forward,⟨364,3888⟩⟩,⟨.forward,⟨182,1944⟩⟩,⟨.backward,⟨121,1296⟩⟩,⟨.backward,⟨242,2592⟩⟩]⟩,
  ⟨⟨189,1728⟩,⟨71,648⟩,[⟨.forward,⟨94,864⟩⟩,⟨.forward,⟨47,432⟩⟩,⟨.forward,⟨71,648⟩⟩],[⟨.forward,⟨566,5184⟩⟩,⟨.forward,⟨283,2592⟩⟩,⟨.forward,⟨425,3888⟩⟩,⟨.drop ⟨15,144⟩,⟨47,432⟩⟩,⟨.forward,⟨71,648⟩⟩]⟩,
  ⟨⟨216,1728⟩,⟨1640,13122⟩,[⟨.forward,⟨323,2592⟩⟩,⟨.forward,⟨485,3888⟩⟩,⟨.forward,⟨728,5832⟩⟩,⟨.forward,⟨364,2916⟩⟩,⟨.forward,⟨182,1458⟩⟩,⟨.lift ⟨60,486⟩,⟨1640,13122⟩⟩],[⟨.forward,⟨647,5184⟩⟩,⟨.forward,⟨971,7776⟩⟩,⟨.forward,⟨1457,11664⟩⟩,⟨.forward,⟨2186,17496⟩⟩,⟨.forward,⟨1093,8748⟩⟩,⟨.forward,⟨1640,13122⟩⟩]⟩,
  ⟨⟨243,1728⟩,⟨206,1458⟩,[⟨.forward,⟨121,864⟩⟩,⟨.forward,⟨182,1296⟩⟩,⟨.forward,⟨91,648⟩⟩,⟨.forward,⟨137,972⟩⟩,⟨.forward,⟨206,1458⟩⟩],[⟨.forward,⟨728,5184⟩⟩,⟨.forward,⟨364,2592⟩⟩,⟨.forward,⟨182,1296⟩⟩,⟨.forward,⟨91,648⟩⟩,⟨.forward,⟨137,972⟩⟩,⟨.forward,⟨206,1458⟩⟩]⟩,
  ⟨⟨270,1728⟩,⟨202,1296⟩,[⟨.forward,⟨404,2592⟩⟩,⟨.forward,⟨202,1296⟩⟩],[⟨.forward,⟨809,5184⟩⟩,⟨.forward,⟨1214,7776⟩⟩,⟨.forward,⟨607,3888⟩⟩,⟨.forward,⟨911,5832⟩⟩,⟨.drop ⟨33,216⟩,⟨101,648⟩⟩,⟨.backward,⟨202,1296⟩⟩]⟩,
  ⟨⟨297,1728⟩,⟨49,288⟩,[⟨.forward,⟨148,864⟩⟩,⟨.forward,⟨74,432⟩⟩,⟨.backward,⟨49,288⟩⟩],[⟨.forward,⟨890,5184⟩⟩,⟨.forward,⟨445,2592⟩⟩,⟨.forward,⟨668,3888⟩⟩,⟨.drop ⟨24,144⟩,⟨74,432⟩⟩,⟨.backward,⟨49,288⟩⟩]⟩,
  ⟨⟨324,1728⟩,⟨1640,8748⟩,[⟨.forward,⟨485,2592⟩⟩,⟨.forward,⟨728,3888⟩⟩,⟨.forward,⟨364,1944⟩⟩,⟨.forward,⟨182,972⟩⟩,⟨.lift ⟨60,324⟩,⟨1640,8748⟩⟩],[⟨.forward,⟨971,5184⟩⟩,⟨.forward,⟨1457,7776⟩⟩,⟨.forward,⟨2186,11664⟩⟩,⟨.forward,⟨1093,5832⟩⟩,⟨.forward,⟨1640,8748⟩⟩]⟩,
  ⟨⟨351,1728⟩,⟨700,3456⟩,[⟨.backward,⟨700,3456⟩⟩],[⟨.forward,⟨1052,5184⟩⟩,⟨.forward,⟨526,2592⟩⟩,⟨.forward,⟨263,1296⟩⟩,⟨.backward,⟨175,864⟩⟩,⟨.backward,⟨350,1728⟩⟩,⟨.backward,⟨700,3456⟩⟩]⟩,
  ⟨⟨378,1728⟩,⟨566,2592⟩,[⟨.forward,⟨566,2592⟩⟩],[⟨.forward,⟨1133,5184⟩⟩,⟨.forward,⟨1700,7776⟩⟩,⟨.forward,⟨850,3888⟩⟩,⟨.forward,⟨425,1944⟩⟩,⟨.backward,⟨283,1296⟩⟩,⟨.backward,⟨566,2592⟩⟩]⟩,
  ⟨⟨405,1728⟩,⟨4102,17496⟩,[⟨.forward,⟨202,864⟩⟩,⟨.forward,⟨101,432⟩⟩,⟨.lift ⟨33,144⟩,⟨911,3888⟩⟩,⟨.forward,⟨1367,5832⟩⟩,⟨.forward,⟨2051,8748⟩⟩,⟨.backward,⟨4102,17496⟩⟩],[⟨.forward,⟨1214,5184⟩⟩,⟨.forward,⟨607,2592⟩⟩,⟨.forward,⟨911,3888⟩⟩,⟨.forward,⟨1367,5832⟩⟩,⟨.forward,⟨2051,8748⟩⟩,⟨.backward,⟨4102,17496⟩⟩]⟩,
  ⟨⟨432,1728⟩,⟨4598,18432⟩,[⟨.lift ⟨143,576⟩,⟨3881,15552⟩⟩,⟨.backward,⟨2587,10368⟩⟩,⟨.backward,⟨5174,20736⟩⟩,⟨.backward,⟨3449,13824⟩⟩,⟨.backward,⟨2299,9216⟩⟩,⟨.backward,⟨4598,18432⟩⟩],[⟨.backward,⟨575,2304⟩⟩,⟨.backward,⟨383,1536⟩⟩,⟨.lift ⟨127,512⟩,⟨3449,13824⟩⟩,⟨.backward,⟨2299,9216⟩⟩,⟨.backward,⟨4598,18432⟩⟩]⟩,
  ⟨⟨459,1728⟩,⟨2752,10368⟩,[⟨.forward,⟨229,864⟩⟩,⟨.forward,⟨344,1296⟩⟩,⟨.backward,⟨688,2592⟩⟩,⟨.backward,⟨1376,5184⟩⟩,⟨.backward,⟨2752,10368⟩⟩],[⟨.forward,⟨1376,5184⟩⟩,⟨.backward,⟨2752,10368⟩⟩]⟩,
  ⟨⟨486,1728⟩,⟨121,432⟩,[⟨.forward,⟨728,2592⟩⟩,⟨.forward,⟨364,1296⟩⟩,⟨.forward,⟨182,648⟩⟩,⟨.backward,⟨121,432⟩⟩],[⟨.forward,⟨1457,5184⟩⟩,⟨.forward,⟨2186,7776⟩⟩,⟨.forward,⟨1093,3888⟩⟩,⟨.forward,⟨1640,5832⟩⟩,⟨.drop ⟨60,216⟩,⟨182,648⟩⟩,⟨.backward,⟨121,432⟩⟩]⟩,
  ⟨⟨513,1728⟩,⟨112,384⟩,[⟨.forward,⟨256,864⟩⟩,⟨.forward,⟨128,432⟩⟩,⟨.drop ⟨4,16⟩,⟨14,48⟩⟩,⟨.backward,⟨28,96⟩⟩,⟨.backward,⟨56,192⟩⟩,⟨.backward,⟨112,384⟩⟩],[⟨.forward,⟨1538,5184⟩⟩,⟨.forward,⟨769,2592⟩⟩,⟨.forward,⟨1154,3888⟩⟩,⟨.drop ⟨42,144⟩,⟨128,432⟩⟩,⟨.drop ⟨4,16⟩,⟨14,48⟩⟩,⟨.backward,⟨28,96⟩⟩,⟨.backward,⟨56,192⟩⟩,⟨.backward,⟨112,384⟩⟩]⟩,
  ⟨⟨540,1728⟩,⟨1822,5832⟩,[⟨.forward,⟨809,2592⟩⟩,⟨.forward,⟨1214,3888⟩⟩,⟨.forward,⟨607,1944⟩⟩,⟨.forward,⟨911,2916⟩⟩,⟨.backward,⟨1822,5832⟩⟩],[⟨.forward,⟨1619,5184⟩⟩,⟨.forward,⟨2429,7776⟩⟩,⟨.forward,⟨3644,11664⟩⟩,⟨.forward,⟨1822,5832⟩⟩]⟩,
  ⟨⟨567,1728⟩,⟨2552,7776⟩,[⟨.forward,⟨283,864⟩⟩,⟨.forward,⟨425,1296⟩⟩,⟨.forward,⟨638,1944⟩⟩,⟨.backward,⟨1276,3888⟩⟩,⟨.backward,⟨2552,7776⟩⟩],[⟨.forward,⟨1700,5184⟩⟩,⟨.forward,⟨850,2592⟩⟩,⟨.forward,⟨425,1296⟩⟩,⟨.forward,⟨638,1944⟩⟩,⟨.backward,⟨1276,3888⟩⟩,⟨.backward,⟨2552,7776⟩⟩]⟩,
  ⟨⟨594,1728⟩,⟨334,972⟩,[⟨.forward,⟨890,2592⟩⟩,⟨.forward,⟨445,1296⟩⟩,⟨.forward,⟨668,1944⟩⟩,⟨.forward,⟨334,972⟩⟩],[⟨.forward,⟨1781,5184⟩⟩,⟨.forward,⟨2672,7776⟩⟩,⟨.forward,⟨1336,3888⟩⟩,⟨.forward,⟨668,1944⟩⟩,⟨.forward,⟨334,972⟩⟩]⟩,
  ⟨⟨621,1728⟩,⟨136,384⟩,[⟨.forward,⟨310,864⟩⟩,⟨.forward,⟨155,432⟩⟩,⟨.drop ⟨5,16⟩,⟨17,48⟩⟩,⟨.backward,⟨34,96⟩⟩,⟨.backward,⟨68,192⟩⟩,⟨.backward,⟨136,384⟩⟩],[⟨.forward,⟨1862,5184⟩⟩,⟨.forward,⟨931,2592⟩⟩,⟨.forward,⟨1397,3888⟩⟩,⟨.drop ⟨51,144⟩,⟨155,432⟩⟩,⟨.drop ⟨5,16⟩,⟨17,48⟩⟩,⟨.backward,⟨34,96⟩⟩,⟨.backward,⟨68,192⟩⟩,⟨.backward,⟨136,384⟩⟩]⟩,
  ⟨⟨648,1728⟩,⟨1640,4374⟩,[⟨.forward,⟨971,2592⟩⟩,⟨.forward,⟨1457,3888⟩⟩,⟨.forward,⟨2186,5832⟩⟩,⟨.forward,⟨1093,2916⟩⟩,⟨.forward,⟨1640,4374⟩⟩],[⟨.forward,⟨1943,5184⟩⟩,⟨.forward,⟨2915,7776⟩⟩,⟨.forward,⟨4373,11664⟩⟩,⟨.forward,⟨6560,17496⟩⟩,⟨.forward,⟨3280,8748⟩⟩,⟨.forward,⟨1640,4374⟩⟩]⟩,
  ⟨⟨675,1728⟩,⟨4048,10368⟩,[⟨.forward,⟨337,864⟩⟩,⟨.forward,⟨506,1296⟩⟩,⟨.backward,⟨1012,2592⟩⟩,⟨.backward,⟨2024,5184⟩⟩,⟨.backward,⟨4048,10368⟩⟩],[⟨.forward,⟨2024,5184⟩⟩,⟨.backward,⟨4048,10368⟩⟩]⟩,
  ⟨⟨702,1728⟩,⟨19,48⟩,[⟨.forward,⟨1052,2592⟩⟩,⟨.forward,⟨526,1296⟩⟩,⟨.forward,⟨263,648⟩⟩,⟨.drop ⟨9,24⟩,⟨29,72⟩⟩,⟨.backward,⟨19,48⟩⟩],[⟨.forward,⟨2105,5184⟩⟩,⟨.forward,⟨3158,7776⟩⟩,⟨.forward,⟨1579,3888⟩⟩,⟨.forward,⟨2369,5832⟩⟩,⟨.drop ⟨87,216⟩,⟨263,648⟩⟩,⟨.drop ⟨9,24⟩,⟨29,72⟩⟩,⟨.backward,⟨19,48⟩⟩]⟩,
  ⟨⟨729,1728⟩,⟨242,576⟩,[⟨.forward,⟨364,864⟩⟩,⟨.forward,⟨182,432⟩⟩,⟨.backward,⟨121,288⟩⟩,⟨.backward,⟨242,576⟩⟩],[⟨.forward,⟨2186,5184⟩⟩,⟨.forward,⟨1093,2592⟩⟩,⟨.forward,⟨1640,3888⟩⟩,⟨.drop ⟨60,144⟩,⟨182,432⟩⟩,⟨.backward,⟨121,288⟩⟩,⟨.backward,⟨242,576⟩⟩]⟩,
  ⟨⟨756,1728⟩,⟨2551,5832⟩,[⟨.forward,⟨1133,2592⟩⟩,⟨.forward,⟨1700,3888⟩⟩,⟨.forward,⟨850,1944⟩⟩,⟨.forward,⟨425,972⟩⟩,⟨.lift ⟨141,324⟩,⟨3827,8748⟩⟩,⟨.backward,⟨2551,5832⟩⟩],[⟨.forward,⟨2267,5184⟩⟩,⟨.forward,⟨3401,7776⟩⟩,⟨.forward,⟨5102,11664⟩⟩,⟨.forward,⟨2551,5832⟩⟩]⟩,
  ⟨⟨783,1728⟩,⟨587,1296⟩,[⟨.forward,⟨391,864⟩⟩,⟨.forward,⟨587,1296⟩⟩],[⟨.forward,⟨2348,5184⟩⟩,⟨.forward,⟨1174,2592⟩⟩,⟨.forward,⟨587,1296⟩⟩]⟩,
  ⟨⟨810,1728⟩,⟨7288,15552⟩,[⟨.forward,⟨1214,2592⟩⟩,⟨.forward,⟨607,1296⟩⟩,⟨.forward,⟨911,1944⟩⟩,⟨.backward,⟨1822,3888⟩⟩,⟨.backward,⟨3644,7776⟩⟩,⟨.backward,⟨7288,15552⟩⟩],[⟨.forward,⟨2429,5184⟩⟩,⟨.forward,⟨3644,7776⟩⟩,⟨.backward,⟨7288,15552⟩⟩]⟩,
  ⟨⟨837,1728⟩,⟨557,1152⟩,[⟨.backward,⟨557,1152⟩⟩],[⟨.forward,⟨2510,5184⟩⟩,⟨.forward,⟨1255,2592⟩⟩,⟨.forward,⟨1883,3888⟩⟩,⟨.drop ⟨69,144⟩,⟨209,432⟩⟩,⟨.backward,⟨418,864⟩⟩,⟨.backward,⟨836,1728⟩⟩,⟨.backward,⟨557,1152⟩⟩]⟩,
  ⟨⟨864,1728⟩,⟨1727,3456⟩,[⟨.lift ⟨287,576⟩,⟨7769,15552⟩⟩,⟨.backward,⟨5179,10368⟩⟩,⟨.backward,⟨10358,20736⟩⟩,⟨.backward,⟨6905,13824⟩⟩,⟨.drop ⟨255,512⟩,⟨767,1536⟩⟩,⟨.forward,⟨1151,2304⟩⟩,⟨.forward,⟨1727,3456⟩⟩],[]⟩,
  ⟨⟨891,1728⟩,⟨1780,3456⟩,[⟨.backward,⟨1780,3456⟩⟩],[⟨.forward,⟨2672,5184⟩⟩,⟨.forward,⟨1336,2592⟩⟩,⟨.forward,⟨668,1296⟩⟩,⟨.backward,⟨445,864⟩⟩,⟨.backward,⟨890,1728⟩⟩,⟨.backward,⟨1780,3456⟩⟩]⟩,
  ⟨⟨918,1728⟩,⟨2324,4374⟩,[⟨.forward,⟨1376,2592⟩⟩,⟨.forward,⟨688,1296⟩⟩,⟨.forward,⟨344,648⟩⟩,⟨.lift ⟨114,216⟩,⟨3098,5832⟩⟩,⟨.forward,⟨1549,2916⟩⟩,⟨.forward,⟨2324,4374⟩⟩],[⟨.forward,⟨2753,5184⟩⟩,⟨.forward,⟨4130,7776⟩⟩,⟨.forward,⟨2065,3888⟩⟩,⟨.forward,⟨3098,5832⟩⟩,⟨.forward,⟨1549,2916⟩⟩,⟨.forward,⟨2324,4374⟩⟩]⟩,
  ⟨⟨945,1728⟩,⟨8504,15552⟩,[⟨.forward,⟨472,864⟩⟩,⟨.forward,⟨236,432⟩⟩,⟨.lift ⟨78,144⟩,⟨2126,3888⟩⟩,⟨.backward,⟨4252,7776⟩⟩,⟨.backward,⟨8504,15552⟩⟩],[⟨.forward,⟨2834,5184⟩⟩,⟨.forward,⟨1417,2592⟩⟩,⟨.forward,⟨2126,3888⟩⟩,⟨.backward,⟨4252,7776⟩⟩,⟨.backward,⟨8504,15552⟩⟩]⟩,
  ⟨⟨972,1728⟩,⟨6560,11664⟩,[⟨.forward,⟨1457,2592⟩⟩,⟨.forward,⟨2186,3888⟩⟩,⟨.forward,⟨1093,1944⟩⟩,⟨.forward,⟨1640,2916⟩⟩,⟨.backward,⟨3280,5832⟩⟩,⟨.backward,⟨6560,11664⟩⟩],[⟨.forward,⟨2915,5184⟩⟩,⟨.forward,⟨4373,7776⟩⟩,⟨.forward,⟨6560,11664⟩⟩]⟩,
  ⟨⟨999,1728⟩,⟨11984,20736⟩,[⟨.forward,⟨499,864⟩⟩,⟨.forward,⟨749,1296⟩⟩,⟨.backward,⟨1498,2592⟩⟩,⟨.backward,⟨2996,5184⟩⟩,⟨.backward,⟨5992,10368⟩⟩,⟨.backward,⟨11984,20736⟩⟩],[⟨.forward,⟨2996,5184⟩⟩,⟨.backward,⟨5992,10368⟩⟩,⟨.backward,⟨11984,20736⟩⟩]⟩,
  ⟨⟨1026,1728⟩,⟨577,972⟩,[⟨.forward,⟨1538,2592⟩⟩,⟨.forward,⟨769,1296⟩⟩,⟨.forward,⟨1154,1944⟩⟩,⟨.forward,⟨577,972⟩⟩],[⟨.forward,⟨3077,5184⟩⟩,⟨.forward,⟨4616,7776⟩⟩,⟨.forward,⟨2308,3888⟩⟩,⟨.forward,⟨1154,1944⟩⟩,⟨.forward,⟨577,972⟩⟩]⟩,
  ⟨⟨1053,1728⟩,⟨7108,11664⟩,[⟨.forward,⟨526,864⟩⟩,⟨.forward,⟨263,432⟩⟩,⟨.lift ⟨87,144⟩,⟨2369,3888⟩⟩,⟨.forward,⟨3554,5832⟩⟩,⟨.backward,⟨7108,11664⟩⟩],[⟨.forward,⟨3158,5184⟩⟩,⟨.forward,⟨1579,2592⟩⟩,⟨.forward,⟨2369,3888⟩⟩,⟨.forward,⟨3554,5832⟩⟩,⟨.backward,⟨7108,11664⟩⟩]⟩,
  ⟨⟨1080,1728⟩,⟨5467,8748⟩,[⟨.forward,⟨1619,2592⟩⟩,⟨.forward,⟨2429,3888⟩⟩,⟨.forward,⟨3644,5832⟩⟩,⟨.forward,⟨1822,2916⟩⟩,⟨.forward,⟨911,1458⟩⟩,⟨.lift ⟨303,486⟩,⟨8201,13122⟩⟩,⟨.backward,⟨5467,8748⟩⟩],[⟨.forward,⟨3239,5184⟩⟩,⟨.forward,⟨4859,7776⟩⟩,⟨.forward,⟨7289,11664⟩⟩,⟨.forward,⟨10934,17496⟩⟩,⟨.forward,⟨5467,8748⟩⟩]⟩,
  ⟨⟨1107,1728⟩,⟨553,864⟩,[⟨.forward,⟨553,864⟩⟩],[⟨.forward,⟨3320,5184⟩⟩,⟨.forward,⟨1660,2592⟩⟩,⟨.forward,⟨830,1296⟩⟩,⟨.backward,⟨553,864⟩⟩]⟩,
  ⟨⟨1134,1728⟩,⟨566,864⟩,[⟨.forward,⟨1700,2592⟩⟩,⟨.forward,⟨850,1296⟩⟩,⟨.forward,⟨425,648⟩⟩,⟨.backward,⟨283,432⟩⟩,⟨.backward,⟨566,864⟩⟩],[⟨.forward,⟨3401,5184⟩⟩,⟨.forward,⟨5102,7776⟩⟩,⟨.forward,⟨2551,3888⟩⟩,⟨.forward,⟨3827,5832⟩⟩,⟨.drop ⟨141,216⟩,⟨425,648⟩⟩,⟨.backward,⟨283,432⟩⟩,⟨.backward,⟨566,864⟩⟩]⟩,
  ⟨⟨1161,1728⟩,⟨257,384⟩,[⟨.forward,⟨580,864⟩⟩,⟨.forward,⟨290,432⟩⟩,⟨.backward,⟨193,288⟩⟩,⟨.backward,⟨386,576⟩⟩,⟨.backward,⟨257,384⟩⟩],[⟨.forward,⟨3482,5184⟩⟩,⟨.forward,⟨1741,2592⟩⟩,⟨.forward,⟨2612,3888⟩⟩,⟨.drop ⟨96,144⟩,⟨290,432⟩⟩,⟨.backward,⟨193,288⟩⟩,⟨.backward,⟨386,576⟩⟩,⟨.backward,⟨257,384⟩⟩]⟩,
  ⟨⟨1188,1728⟩,⟨148,216⟩,[⟨.forward,⟨1781,2592⟩⟩,⟨.forward,⟨2672,3888⟩⟩,⟨.forward,⟨1336,1944⟩⟩,⟨.forward,⟨668,972⟩⟩,⟨.drop ⟨24,36⟩,⟨74,108⟩⟩,⟨.backward,⟨148,216⟩⟩],[⟨.forward,⟨3563,5184⟩⟩,⟨.forward,⟨5345,7776⟩⟩,⟨.forward,⟨8018,11664⟩⟩,⟨.forward,⟨4009,5832⟩⟩,⟨.forward,⟨6014,8748⟩⟩,⟨.drop ⟨222,324⟩,⟨668,972⟩⟩,⟨.drop ⟨24,36⟩,⟨74,108⟩⟩,⟨.backward,⟨148,216⟩⟩]⟩,
  ⟨⟨1215,1728⟩,⟨2429,3456⟩,[⟨.forward,⟨607,864⟩⟩,⟨.forward,⟨911,1296⟩⟩,⟨.backward,⟨1822,2592⟩⟩,⟨.backward,⟨3644,5184⟩⟩,⟨.backward,⟨2429,3456⟩⟩],[]⟩,
  ⟨⟨1242,1728⟩,⟨931,1296⟩,[⟨.forward,⟨1862,2592⟩⟩,⟨.forward,⟨931,1296⟩⟩],[⟨.forward,⟨3725,5184⟩⟩,⟨.forward,⟨5588,7776⟩⟩,⟨.forward,⟨2794,3888⟩⟩,⟨.forward,⟨1397,1944⟩⟩,⟨.backward,⟨931,1296⟩⟩]⟩,
  ⟨⟨1269,1728⟩,⟨212,288⟩,[⟨.forward,⟨634,864⟩⟩,⟨.forward,⟨317,432⟩⟩,⟨.drop ⟨11,16⟩,⟨35,48⟩⟩,⟨.forward,⟨53,72⟩⟩,⟨.backward,⟨106,144⟩⟩,⟨.backward,⟨212,288⟩⟩],[⟨.forward,⟨3806,5184⟩⟩,⟨.forward,⟨1903,2592⟩⟩,⟨.forward,⟨2855,3888⟩⟩,⟨.drop ⟨105,144⟩,⟨317,432⟩⟩,⟨.drop ⟨11,16⟩,⟨35,48⟩⟩,⟨.forward,⟨53,72⟩⟩,⟨.backward,⟨106,144⟩⟩,⟨.backward,⟨212,288⟩⟩]⟩,
  ⟨⟨1296,1728⟩,⟨863,1152⟩,[⟨.backward,⟨863,1152⟩⟩],[⟨.backward,⟨1727,2304⟩⟩,⟨.backward,⟨1151,1536⟩⟩,⟨.lift ⟨383,512⟩,⟨10361,13824⟩⟩,⟨.forward,⟨15542,20736⟩⟩,⟨.forward,⟨7771,10368⟩⟩,⟨.forward,⟨11657,15552⟩⟩,⟨.drop ⟨431,576⟩,⟨1295,1728⟩⟩,⟨.backward,⟨863,1152⟩⟩]⟩,
  ⟨⟨1323,1728⟩,⟨165,216⟩,[⟨.forward,⟨661,864⟩⟩,⟨.forward,⟨992,1296⟩⟩,⟨.forward,⟨496,648⟩⟩,⟨.forward,⟨248,324⟩⟩,⟨.backward,⟨165,216⟩⟩],[⟨.forward,⟨3968,5184⟩⟩,⟨.forward,⟨1984,2592⟩⟩,⟨.forward,⟨992,1296⟩⟩,⟨.forward,⟨496,648⟩⟩,⟨.forward,⟨248,324⟩⟩,⟨.backward,⟨165,216⟩⟩]⟩,
  ⟨⟨1350,1728⟩,⟨9112,11664⟩,[⟨.forward,⟨2024,2592⟩⟩,⟨.forward,⟨1012,1296⟩⟩,⟨.forward,⟨506,648⟩⟩,⟨.lift ⟨168,216⟩,⟨4556,5832⟩⟩,⟨.backward,⟨9112,11664⟩⟩],[⟨.forward,⟨4049,5184⟩⟩,⟨.forward,⟨6074,7776⟩⟩,⟨.forward,⟨3037,3888⟩⟩,⟨.forward,⟨4556,5832⟩⟩,⟨.backward,⟨9112,11664⟩⟩]⟩,
  ⟨⟨1377,1728⟩,⟨2324,2916⟩,[⟨.forward,⟨688,864⟩⟩,⟨.forward,⟨344,432⟩⟩,⟨.lift ⟨114,144⟩,⟨3098,3888⟩⟩,⟨.forward,⟨1549,1944⟩⟩,⟨.forward,⟨2324,2916⟩⟩],[⟨.forward,⟨4130,5184⟩⟩,⟨.forward,⟨2065,2592⟩⟩,⟨.forward,⟨3098,3888⟩⟩,⟨.forward,⟨1549,1944⟩⟩,⟨.forward,⟨2324,2916⟩⟩]⟩,
  ⟨⟨1404,1728⟩,⟨9476,11664⟩,[⟨.forward,⟨2105,2592⟩⟩,⟨.forward,⟨3158,3888⟩⟩,⟨.forward,⟨1579,1944⟩⟩,⟨.forward,⟨2369,2916⟩⟩,⟨.backward,⟨4738,5832⟩⟩,⟨.backward,⟨9476,11664⟩⟩],[⟨.forward,⟨4211,5184⟩⟩,⟨.forward,⟨6317,7776⟩⟩,⟨.forward,⟨9476,11664⟩⟩]⟩,
  ⟨⟨1431,1728⟩,⟨953,1152⟩,[⟨.backward,⟨953,1152⟩⟩],[⟨.forward,⟨4292,5184⟩⟩,⟨.forward,⟨2146,2592⟩⟩,⟨.forward,⟨1073,1296⟩⟩,⟨.backward,⟨715,864⟩⟩,⟨.backward,⟨1430,1728⟩⟩,⟨.backward,⟨953,1152⟩⟩]⟩,
  ⟨⟨1458,1728⟩,⟨3280,3888⟩,[⟨.forward,⟨2186,2592⟩⟩,⟨.forward,⟨1093,1296⟩⟩,⟨.forward,⟨1640,1944⟩⟩,⟨.backward,⟨3280,3888⟩⟩],[⟨.forward,⟨4373,5184⟩⟩,⟨.forward,⟨6560,7776⟩⟩,⟨.forward,⟨3280,3888⟩⟩]⟩,
  ⟨⟨1485,1728⟩,⟨62,72⟩,[⟨.forward,⟨742,864⟩⟩,⟨.forward,⟨371,432⟩⟩,⟨.drop ⟨13,16⟩,⟨41,48⟩⟩,⟨.forward,⟨62,72⟩⟩],[⟨.forward,⟨4454,5184⟩⟩,⟨.forward,⟨2227,2592⟩⟩,⟨.forward,⟨3341,3888⟩⟩,⟨.drop ⟨123,144⟩,⟨371,432⟩⟩,⟨.drop ⟨13,16⟩,⟨41,48⟩⟩,⟨.forward,⟨62,72⟩⟩]⟩,
  ⟨⟨1512,1728⟩,⟨7654,8748⟩,[⟨.forward,⟨2267,2592⟩⟩,⟨.forward,⟨3401,3888⟩⟩,⟨.forward,⟨5102,5832⟩⟩,⟨.forward,⟨2551,2916⟩⟩,⟨.forward,⟨3827,4374⟩⟩,⟨.backward,⟨7654,8748⟩⟩],[⟨.forward,⟨4535,5184⟩⟩,⟨.forward,⟨6803,7776⟩⟩,⟨.forward,⟨10205,11664⟩⟩,⟨.forward,⟨15308,17496⟩⟩,⟨.forward,⟨7654,8748⟩⟩]⟩,
  ⟨⟨1539,1728⟩,⟨4616,5184⟩,[⟨.forward,⟨769,864⟩⟩,⟨.forward,⟨1154,1296⟩⟩,⟨.backward,⟨2308,2592⟩⟩,⟨.backward,⟨4616,5184⟩⟩],[⟨.forward,⟨4616,5184⟩⟩]⟩,
  ⟨⟨1566,1728⟩,⟨1762,1944⟩,[⟨.forward,⟨2348,2592⟩⟩,⟨.forward,⟨1174,1296⟩⟩,⟨.forward,⟨587,648⟩⟩,⟨.forward,⟨881,972⟩⟩,⟨.backward,⟨1762,1944⟩⟩],[⟨.forward,⟨4697,5184⟩⟩,⟨.forward,⟨7046,7776⟩⟩,⟨.forward,⟨3523,3888⟩⟩,⟨.forward,⟨5285,5832⟩⟩,⟨.drop ⟨195,216⟩,⟨587,648⟩⟩,⟨.forward,⟨881,972⟩⟩,⟨.backward,⟨1762,1944⟩⟩]⟩,
  ⟨⟨1593,1728⟩,⟨9557,10368⟩,[⟨.forward,⟨796,864⟩⟩,⟨.forward,⟨398,432⟩⟩,⟨.lift ⟨132,144⟩,⟨3584,3888⟩⟩,⟨.backward,⟨7168,7776⟩⟩,⟨.backward,⟨14336,15552⟩⟩,⟨.backward,⟨9557,10368⟩⟩],[⟨.forward,⟨4778,5184⟩⟩,⟨.forward,⟨2389,2592⟩⟩,⟨.forward,⟨3584,3888⟩⟩,⟨.backward,⟨7168,7776⟩⟩,⟨.backward,⟨14336,15552⟩⟩,⟨.backward,⟨9557,10368⟩⟩]⟩,
  ⟨⟨1620,1728⟩,⟨5467,5832⟩,[⟨.forward,⟨2429,2592⟩⟩,⟨.forward,⟨3644,3888⟩⟩,⟨.forward,⟨1822,1944⟩⟩,⟨.forward,⟨911,972⟩⟩,⟨.lift ⟨303,324⟩,⟨8201,8748⟩⟩,⟨.backward,⟨5467,5832⟩⟩],[⟨.forward,⟨4859,5184⟩⟩,⟨.forward,⟨7289,7776⟩⟩,⟨.forward,⟨10934,11664⟩⟩,⟨.forward,⟨5467,5832⟩⟩]⟩,
  ⟨⟨1647,1728⟩,⟨2195,2304⟩,[⟨.forward,⟨823,864⟩⟩,⟨.forward,⟨1235,1296⟩⟩,⟨.backward,⟨2470,2592⟩⟩,⟨.backward,⟨4940,5184⟩⟩,⟨.backward,⟨3293,3456⟩⟩,⟨.backward,⟨2195,2304⟩⟩],[⟨.backward,⟨2195,2304⟩⟩]⟩,
  ⟨⟨1674,1728⟩,⟨5650,5832⟩,[⟨.forward,⟨2510,2592⟩⟩,⟨.forward,⟨1255,1296⟩⟩,⟨.forward,⟨1883,1944⟩⟩,⟨.forward,⟨2825,2916⟩⟩,⟨.backward,⟨5650,5832⟩⟩],[⟨.forward,⟨5021,5184⟩⟩,⟨.forward,⟨7532,7776⟩⟩,⟨.forward,⟨3766,3888⟩⟩,⟨.forward,⟨1883,1944⟩⟩,⟨.forward,⟨2825,2916⟩⟩,⟨.backward,⟨5650,5832⟩⟩]⟩,
  ⟨⟨1701,1728⟩,⟨425,432⟩,[⟨.forward,⟨850,864⟩⟩,⟨.forward,⟨425,432⟩⟩],[⟨.forward,⟨5102,5184⟩⟩,⟨.forward,⟨2551,2592⟩⟩,⟨.forward,⟨3827,3888⟩⟩,⟨.drop ⟨141,144⟩,⟨425,432⟩⟩]⟩,
  ⟨⟨1728,1728⟩,⟨4092,4096⟩,[⟨.lift ⟨575,576⟩,⟨15545,15552⟩⟩,⟨.backward,⟨10363,10368⟩⟩,⟨.backward,⟨20726,20736⟩⟩,⟨.backward,⟨13817,13824⟩⟩,⟨.drop ⟨511,512⟩,⟨1535,1536⟩⟩,⟨.backward,⟨1023,1024⟩⟩,⟨.backward,⟨2046,2048⟩⟩,⟨.backward,⟨4092,4096⟩⟩],[⟨.backward,⟨2303,2304⟩⟩,⟨.backward,⟨1535,1536⟩⟩,⟨.backward,⟨1023,1024⟩⟩,⟨.backward,⟨2046,2048⟩⟩,⟨.backward,⟨4092,4096⟩⟩]⟩
]
theorem badOK : bad.all (validN true)=true := by decide +kernel
theorem badCover : (List.range 64).all (fun i => bad.any (fun c => decide (c.v.a=27*(i+1) ∧ c.v.d=1728)))=true := by decide +kernel

theorem rowCover (rev : Bool) (i : Nat) (hi : i<64) :
    ∃ c : Row, validN rev c=true ∧ c.v.a=27*(i+1) ∧ c.v.d=1728 := by
  cases rev
  · have H := List.all_eq_true.mp goodCover i (List.mem_range.mpr hi)
    obtain ⟨c,hm,fit⟩ := List.any_eq_true.mp H
    simp only [decide_eq_true_eq] at fit
    exact ⟨c,List.all_eq_true.mp goodOK c hm,fit.1,fit.2⟩
  · have H := List.all_eq_true.mp badCover i (List.mem_range.mpr hi)
    obtain ⟨c,hm,fit⟩ := List.any_eq_true.mp H
    simp only [decide_eq_true_eq] at fit
    exact ⟨c,List.all_eq_true.mp badOK c hm,fit.1,fit.2⟩

theorem noDiscord {a : Nat} {rev : Bool} (LM : WMin a rev) (orient : Bool)
    (d : Nat) (hd : 0<d)
    (bound : 40*(27*d)≤ShadowOrientedPrice43NarrowDual.score a rev)
    (HX : if orient then ¬Converges (27*d-1) else Converges (27*d-1))
    (HY : if orient then Converges (2*(27*d)-1) else ¬Converges (2*(27*d)-1)) : False := by
  let i:=(d-1)%64
  let t:=(d-1)/64
  have I : i<64 := by unfold i; omega
  have D : d=i+1+64*t := by unfold i t; omega
  obtain ⟨c,ok,A,B⟩:=rowCover orient i I
  have D0 : 0<c.v.a := by rw [A]; omega
  have V : c.v.at t=27*d := by unfold Prog.at; rw [A,B,D]; omega
  have H0 : 4*(budgetN c.v).at t≤ShadowOrientedPrice43NarrowDual.score a rev := by
    rw [budgetAt,V]; omega
  have X0 : State (left c.v) orient t := by unfold State; rw [leftAt _ D0,V]; exact HX
  have Y0 : State (right c.v) (!orient) t := by
    unfold State
    rw [rightAt _ D0,V]
    cases orient <;> exact HY
  simp only [validN,Bool.and_eq_true] at ok
  have A0:=ShadowOrientedWeightedExternalPathV2.pathSound ok.1 t LM H0 X0
  have B0:=ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM H0 Y0
  cases orient
  · exact B0 A0
  · exact A0 B0

theorem pair {a : Nat} {rev : Bool} (LM : WMin a rev)
    (d : Nat) (hd : 0<d) (bound : 40*(27*d)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d-1) ↔ Converges (2*(27*d)-1) := by
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hy
    exact noDiscord LM false d hd bound hx hy
  · intro hy
    apply Classical.byContradiction
    intro hx
    exact noDiscord LM true d hd bound hx hy

theorem triple {a : Nat} {rev : Bool} (LM : WMin a rev)
    (d : Nat) (hd : 0<d) (bound : 40*(27*d)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d-1) ↔ Converges (3*(27*d)-1) := by
  have E : shortcut (2*(27*d)-1)=3*(27*d)-1 := by
    have H : (2*(27*d)-1)%2=1 := by omega
    have S := shortcut_odd H; omega
  have C := converges_shift (2*(27*d)-1) 1
  change Converges (shortcut (2*(27*d)-1)) ↔ Converges (2*(27*d)-1) at C
  rw [E] at C
  exact (pair LM d hd bound).trans C.symm

end ShadowOrientedNegativePairV2
