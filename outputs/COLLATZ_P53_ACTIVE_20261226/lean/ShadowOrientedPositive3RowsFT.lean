import ShadowOrientedPositive3RowsFF
namespace ShadowOrientedPositive3RowsFT
open ShadowOrientedExternalChecker ShadowOrientedChecker
open Phase85Unweighted
set_option maxHeartbeats 1500000

def rows : List Row := [
  ⟨⟨27,1728⟩,⟨188,11664⟩,[⟨.forward,⟨83,5184⟩⟩,⟨.forward,⟨125,7776⟩⟩,⟨.forward,⟨188,11664⟩⟩],[⟨.forward,⟨41,2592⟩⟩,⟨.forward,⟨62,3888⟩⟩,⟨.forward,⟨31,1944⟩⟩,⟨.forward,⟨47,2916⟩⟩,⟨.backward,⟨94,5832⟩⟩,⟨.backward,⟨188,11664⟩⟩]⟩,
  ⟨⟨81,1728⟩,⟨23,486⟩,[⟨.forward,⟨245,5184⟩⟩,⟨.forward,⟨368,7776⟩⟩,⟨.forward,⟨184,3888⟩⟩,⟨.forward,⟨92,1944⟩⟩,⟨.forward,⟨46,972⟩⟩,⟨.forward,⟨23,486⟩⟩],[⟨.forward,⟨122,2592⟩⟩,⟨.forward,⟨61,1296⟩⟩,⟨.forward,⟨92,1944⟩⟩,⟨.forward,⟨46,972⟩⟩,⟨.forward,⟨23,486⟩⟩]⟩,
  ⟨⟨135,1728⟩,⟨344,4374⟩,[⟨.forward,⟨407,5184⟩⟩,⟨.forward,⟨611,7776⟩⟩,⟨.forward,⟨917,11664⟩⟩,⟨.forward,⟨1376,17496⟩⟩,⟨.forward,⟨688,8748⟩⟩,⟨.forward,⟨344,4374⟩⟩],[⟨.forward,⟨203,2592⟩⟩,⟨.forward,⟨305,3888⟩⟩,⟨.forward,⟨458,5832⟩⟩,⟨.forward,⟨229,2916⟩⟩,⟨.forward,⟨344,4374⟩⟩]⟩,
  ⟨⟨189,1728⟩,⟨1282,11664⟩,[⟨.forward,⟨569,5184⟩⟩,⟨.forward,⟨854,7776⟩⟩,⟨.forward,⟨427,3888⟩⟩,⟨.forward,⟨641,5832⟩⟩,⟨.backward,⟨1282,11664⟩⟩],[⟨.forward,⟨284,2592⟩⟩,⟨.forward,⟨142,1296⟩⟩,⟨.forward,⟨71,648⟩⟩,⟨.lift ⟨23,216⟩,⟨641,5832⟩⟩,⟨.backward,⟨1282,11664⟩⟩]⟩,
  ⟨⟨243,1728⟩,⟨274,1944⟩,[⟨.backward,⟨974,6912⟩⟩,⟨.lift ⟨324,2304⟩,⟨8768,62208⟩⟩,⟨.forward,⟨4384,31104⟩⟩,⟨.forward,⟨2192,15552⟩⟩,⟨.forward,⟨1096,7776⟩⟩,⟨.forward,⟨548,3888⟩⟩,⟨.forward,⟨274,1944⟩⟩],[⟨.forward,⟨365,2592⟩⟩,⟨.forward,⟨548,3888⟩⟩,⟨.forward,⟨274,1944⟩⟩]⟩,
  ⟨⟨297,1728⟩,⟨755,4374⟩,[⟨.forward,⟨893,5184⟩⟩,⟨.forward,⟨1340,7776⟩⟩,⟨.forward,⟨670,3888⟩⟩,⟨.forward,⟨335,1944⟩⟩,⟨.forward,⟨503,2916⟩⟩,⟨.forward,⟨755,4374⟩⟩],[⟨.forward,⟨446,2592⟩⟩,⟨.forward,⟨223,1296⟩⟩,⟨.forward,⟨335,1944⟩⟩,⟨.forward,⟨503,2916⟩⟩,⟨.forward,⟨755,4374⟩⟩]⟩,
  ⟨⟨351,1728⟩,⟨1582,7776⟩,[⟨.backward,⟨1406,6912⟩⟩,⟨.lift ⟨468,2304⟩,⟨12656,62208⟩⟩,⟨.forward,⟨6328,31104⟩⟩,⟨.forward,⟨3164,15552⟩⟩,⟨.forward,⟨1582,7776⟩⟩],[⟨.forward,⟨527,2592⟩⟩,⟨.forward,⟨791,3888⟩⟩,⟨.backward,⟨1582,7776⟩⟩]⟩,
  ⟨⟨405,1728⟩,⟨1367,5832⟩,[⟨.forward,⟨1217,5184⟩⟩,⟨.forward,⟨1826,7776⟩⟩,⟨.forward,⟨913,3888⟩⟩,⟨.forward,⟨1370,5832⟩⟩,⟨.drop ⟨50,216⟩,⟨152,648⟩⟩,⟨.backward,⟨101,432⟩⟩,⟨.lift ⟨33,144⟩,⟨911,3888⟩⟩,⟨.forward,⟨1367,5832⟩⟩],[⟨.forward,⟨608,2592⟩⟩,⟨.forward,⟨304,1296⟩⟩,⟨.forward,⟨152,648⟩⟩,⟨.backward,⟨101,432⟩⟩,⟨.lift ⟨33,144⟩,⟨911,3888⟩⟩,⟨.forward,⟨1367,5832⟩⟩]⟩,
  ⟨⟨459,1728⟩,⟨3104,11664⟩,[⟨.forward,⟨1379,5184⟩⟩,⟨.forward,⟨2069,7776⟩⟩,⟨.forward,⟨3104,11664⟩⟩],[⟨.forward,⟨689,2592⟩⟩,⟨.forward,⟨1034,3888⟩⟩,⟨.forward,⟨517,1944⟩⟩,⟨.forward,⟨776,2916⟩⟩,⟨.backward,⟨1552,5832⟩⟩,⟨.backward,⟨3104,11664⟩⟩]⟩,
  ⟨⟨513,1728⟩,⟨385,1296⟩,[⟨.forward,⟨1541,5184⟩⟩,⟨.forward,⟨2312,7776⟩⟩,⟨.forward,⟨1156,3888⟩⟩,⟨.forward,⟨578,1944⟩⟩,⟨.backward,⟨385,1296⟩⟩],[⟨.forward,⟨770,2592⟩⟩,⟨.forward,⟨385,1296⟩⟩]⟩,
  ⟨⟨567,1728⟩,⟨5108,15552⟩,[⟨.backward,⟨2270,6912⟩⟩,⟨.lift ⟨756,2304⟩,⟨20432,62208⟩⟩,⟨.forward,⟨10216,31104⟩⟩,⟨.forward,⟨5108,15552⟩⟩],[⟨.forward,⟨851,2592⟩⟩,⟨.forward,⟨1277,3888⟩⟩,⟨.backward,⟨2554,7776⟩⟩,⟨.backward,⟨5108,15552⟩⟩]⟩,
  ⟨⟨621,1728⟩,⟨4198,11664⟩,[⟨.forward,⟨1865,5184⟩⟩,⟨.forward,⟨2798,7776⟩⟩,⟨.forward,⟨1399,3888⟩⟩,⟨.forward,⟨2099,5832⟩⟩,⟨.backward,⟨4198,11664⟩⟩],[⟨.forward,⟨932,2592⟩⟩,⟨.forward,⟨466,1296⟩⟩,⟨.forward,⟨233,648⟩⟩,⟨.lift ⟨77,216⟩,⟨2099,5832⟩⟩,⟨.backward,⟨4198,11664⟩⟩]⟩,
  ⟨⟨675,1728⟩,⟨8106,20736⟩,[⟨.backward,⟨2702,6912⟩⟩,⟨.lift ⟨900,2304⟩,⟨24320,62208⟩⟩,⟨.forward,⟨12160,31104⟩⟩,⟨.forward,⟨6080,15552⟩⟩,⟨.backward,⟨4053,10368⟩⟩,⟨.backward,⟨8106,20736⟩⟩],[⟨.forward,⟨1013,2592⟩⟩,⟨.forward,⟨1520,3888⟩⟩,⟨.backward,⟨3040,7776⟩⟩,⟨.backward,⟨6080,15552⟩⟩,⟨.backward,⟨4053,10368⟩⟩,⟨.backward,⟨8106,20736⟩⟩]⟩,
  ⟨⟨729,1728⟩,⟨1094,2592⟩,[⟨.forward,⟨2189,5184⟩⟩,⟨.forward,⟨3284,7776⟩⟩,⟨.forward,⟨1642,3888⟩⟩,⟨.forward,⟨821,1944⟩⟩,⟨.backward,⟨547,1296⟩⟩,⟨.backward,⟨1094,2592⟩⟩],[⟨.forward,⟨1094,2592⟩⟩]⟩,
  ⟨⟨783,1728⟩,⟨9402,20736⟩,[⟨.backward,⟨3134,6912⟩⟩,⟨.lift ⟨1044,2304⟩,⟨28208,62208⟩⟩,⟨.forward,⟨14104,31104⟩⟩,⟨.forward,⟨7052,15552⟩⟩,⟨.backward,⟨4701,10368⟩⟩,⟨.backward,⟨9402,20736⟩⟩],[⟨.forward,⟨1175,2592⟩⟩,⟨.forward,⟨1763,3888⟩⟩,⟨.backward,⟨3526,7776⟩⟩,⟨.backward,⟨7052,15552⟩⟩,⟨.backward,⟨4701,10368⟩⟩,⟨.backward,⟨9402,20736⟩⟩]⟩,
  ⟨⟨837,1728⟩,⟨3770,7776⟩,[⟨.forward,⟨2513,5184⟩⟩,⟨.forward,⟨3770,7776⟩⟩],[⟨.forward,⟨1256,2592⟩⟩,⟨.forward,⟨628,1296⟩⟩,⟨.forward,⟨314,648⟩⟩,⟨.lift ⟨104,216⟩,⟨2828,5832⟩⟩,⟨.backward,⟨1885,3888⟩⟩,⟨.backward,⟨3770,7776⟩⟩]⟩,
  ⟨⟨891,1728⟩,⟨2258,4374⟩,[⟨.forward,⟨2675,5184⟩⟩,⟨.forward,⟨4013,7776⟩⟩,⟨.forward,⟨6020,11664⟩⟩,⟨.forward,⟨3010,5832⟩⟩,⟨.forward,⟨1505,2916⟩⟩,⟨.forward,⟨2258,4374⟩⟩],[⟨.forward,⟨1337,2592⟩⟩,⟨.forward,⟨2006,3888⟩⟩,⟨.forward,⟨1003,1944⟩⟩,⟨.forward,⟨1505,2916⟩⟩,⟨.forward,⟨2258,4374⟩⟩]⟩,
  ⟨⟨945,1728⟩,⟨1064,1944⟩,[⟨.forward,⟨2837,5184⟩⟩,⟨.forward,⟨4256,7776⟩⟩,⟨.forward,⟨2128,3888⟩⟩,⟨.forward,⟨1064,1944⟩⟩],[⟨.forward,⟨1418,2592⟩⟩,⟨.forward,⟨709,1296⟩⟩,⟨.forward,⟨1064,1944⟩⟩]⟩,
  ⟨⟨999,1728⟩,⟨2531,4374⟩,[⟨.forward,⟨2999,5184⟩⟩,⟨.forward,⟨4499,7776⟩⟩,⟨.forward,⟨6749,11664⟩⟩,⟨.forward,⟨10124,17496⟩⟩,⟨.forward,⟨5062,8748⟩⟩,⟨.forward,⟨2531,4374⟩⟩],[⟨.forward,⟨1499,2592⟩⟩,⟨.forward,⟨2249,3888⟩⟩,⟨.forward,⟨3374,5832⟩⟩,⟨.forward,⟨1687,2916⟩⟩,⟨.forward,⟨2531,4374⟩⟩]⟩,
  ⟨⟨1053,1728⟩,⟨3557,5832⟩,[⟨.forward,⟨3161,5184⟩⟩,⟨.forward,⟨4742,7776⟩⟩,⟨.forward,⟨2371,3888⟩⟩,⟨.forward,⟨3557,5832⟩⟩],[⟨.forward,⟨1580,2592⟩⟩,⟨.forward,⟨790,1296⟩⟩,⟨.forward,⟨395,648⟩⟩,⟨.lift ⟨131,216⟩,⟨3557,5832⟩⟩]⟩,
  ⟨⟨1107,1728⟩,⟨6645,10368⟩,[⟨.backward,⟨4430,6912⟩⟩,⟨.lift ⟨1476,2304⟩,⟨39872,62208⟩⟩,⟨.forward,⟨19936,31104⟩⟩,⟨.forward,⟨9968,15552⟩⟩,⟨.backward,⟨6645,10368⟩⟩],[⟨.forward,⟨1661,2592⟩⟩,⟨.forward,⟨2492,3888⟩⟩,⟨.backward,⟨4984,7776⟩⟩,⟨.backward,⟨9968,15552⟩⟩,⟨.backward,⟨6645,10368⟩⟩]⟩,
  ⟨⟨1161,1728⟩,⟨3485,5184⟩,[⟨.forward,⟨3485,5184⟩⟩],[⟨.forward,⟨1742,2592⟩⟩,⟨.forward,⟨871,1296⟩⟩,⟨.forward,⟨1307,1944⟩⟩,⟨.backward,⟨2614,3888⟩⟩,⟨.backward,⟨5228,7776⟩⟩,⟨.backward,⟨3485,5184⟩⟩]⟩,
  ⟨⟨1215,1728⟩,⟨21880,31104⟩,[⟨.backward,⟨4862,6912⟩⟩,⟨.lift ⟨1620,2304⟩,⟨43760,62208⟩⟩,⟨.forward,⟨21880,31104⟩⟩],[⟨.forward,⟨1823,2592⟩⟩,⟨.forward,⟨2735,3888⟩⟩,⟨.backward,⟨5470,7776⟩⟩,⟨.backward,⟨10940,15552⟩⟩,⟨.backward,⟨21880,31104⟩⟩]⟩,
  ⟨⟨1269,1728⟩,⟨53,72⟩,[⟨.forward,⟨3809,5184⟩⟩,⟨.forward,⟨5714,7776⟩⟩,⟨.forward,⟨2857,3888⟩⟩,⟨.forward,⟨4286,5832⟩⟩,⟨.drop ⟨158,216⟩,⟨476,648⟩⟩,⟨.backward,⟨317,432⟩⟩,⟨.drop ⟨11,16⟩,⟨35,48⟩⟩,⟨.forward,⟨53,72⟩⟩],[⟨.forward,⟨1904,2592⟩⟩,⟨.forward,⟨952,1296⟩⟩,⟨.forward,⟨476,648⟩⟩,⟨.backward,⟨317,432⟩⟩,⟨.drop ⟨11,16⟩,⟨35,48⟩⟩,⟨.forward,⟨53,72⟩⟩]⟩,
  ⟨⟨1323,1728⟩,⟨1489,1944⟩,[⟨.forward,⟨3971,5184⟩⟩,⟨.forward,⟨5957,7776⟩⟩,⟨.forward,⟨8936,11664⟩⟩,⟨.forward,⟨4468,5832⟩⟩,⟨.forward,⟨2234,2916⟩⟩,⟨.backward,⟨1489,1944⟩⟩],[⟨.forward,⟨1985,2592⟩⟩,⟨.forward,⟨2978,3888⟩⟩,⟨.forward,⟨1489,1944⟩⟩]⟩,
  ⟨⟨1377,1728⟩,⟨775,972⟩,[⟨.forward,⟨4133,5184⟩⟩,⟨.forward,⟨6200,7776⟩⟩,⟨.forward,⟨3100,3888⟩⟩,⟨.forward,⟨1550,1944⟩⟩,⟨.forward,⟨775,972⟩⟩],[⟨.forward,⟨2066,2592⟩⟩,⟨.forward,⟨1033,1296⟩⟩,⟨.forward,⟨1550,1944⟩⟩,⟨.forward,⟨775,972⟩⟩]⟩,
  ⟨⟨1431,1728⟩,⟨12884,15552⟩,[⟨.backward,⟨5726,6912⟩⟩,⟨.lift ⟨1908,2304⟩,⟨51536,62208⟩⟩,⟨.forward,⟨25768,31104⟩⟩,⟨.forward,⟨12884,15552⟩⟩],[⟨.forward,⟨2147,2592⟩⟩,⟨.forward,⟨3221,3888⟩⟩,⟨.backward,⟨6442,7776⟩⟩,⟨.backward,⟨12884,15552⟩⟩]⟩,
  ⟨⟨1485,1728⟩,⟨62,72⟩,[⟨.forward,⟨4457,5184⟩⟩,⟨.forward,⟨6686,7776⟩⟩,⟨.forward,⟨3343,3888⟩⟩,⟨.forward,⟨5015,5832⟩⟩,⟨.drop ⟨185,216⟩,⟨557,648⟩⟩,⟨.backward,⟨371,432⟩⟩,⟨.drop ⟨13,16⟩,⟨41,48⟩⟩,⟨.forward,⟨62,72⟩⟩],[⟨.forward,⟨2228,2592⟩⟩,⟨.forward,⟨1114,1296⟩⟩,⟨.forward,⟨557,648⟩⟩,⟨.backward,⟨371,432⟩⟩,⟨.drop ⟨13,16⟩,⟨41,48⟩⟩,⟨.forward,⟨62,72⟩⟩]⟩,
  ⟨⟨1539,1728⟩,⟨2309,2592⟩,[⟨.backward,⟨6158,6912⟩⟩,⟨.lift ⟨2052,2304⟩,⟨55424,62208⟩⟩,⟨.forward,⟨27712,31104⟩⟩,⟨.forward,⟨13856,15552⟩⟩,⟨.forward,⟨6928,7776⟩⟩,⟨.forward,⟨3464,3888⟩⟩,⟨.backward,⟨2309,2592⟩⟩],[⟨.forward,⟨2309,2592⟩⟩]⟩,
  ⟨⟨1593,1728⟩,⟨3586,3888⟩,[⟨.forward,⟨4781,5184⟩⟩,⟨.forward,⟨7172,7776⟩⟩,⟨.forward,⟨3586,3888⟩⟩],[⟨.forward,⟨2390,2592⟩⟩,⟨.forward,⟨1195,1296⟩⟩,⟨.forward,⟨1793,1944⟩⟩,⟨.backward,⟨3586,3888⟩⟩]⟩,
  ⟨⟨1647,1728⟩,⟨3707,3888⟩,[⟨.backward,⟨6590,6912⟩⟩,⟨.lift ⟨2196,2304⟩,⟨59312,62208⟩⟩,⟨.forward,⟨29656,31104⟩⟩,⟨.forward,⟨14828,15552⟩⟩,⟨.forward,⟨7414,7776⟩⟩,⟨.forward,⟨3707,3888⟩⟩],[⟨.forward,⟨2471,2592⟩⟩,⟨.forward,⟨3707,3888⟩⟩]⟩,
  ⟨⟨1701,1728⟩,⟨425,432⟩,[⟨.forward,⟨5105,5184⟩⟩,⟨.forward,⟨7658,7776⟩⟩,⟨.forward,⟨3829,3888⟩⟩,⟨.forward,⟨5744,5832⟩⟩,⟨.drop ⟨212,216⟩,⟨638,648⟩⟩,⟨.backward,⟨425,432⟩⟩],[⟨.forward,⟨2552,2592⟩⟩,⟨.forward,⟨1276,1296⟩⟩,⟨.forward,⟨638,648⟩⟩,⟨.backward,⟨425,432⟩⟩]⟩
]
theorem ok : rows.all (ShadowOrientedPositiveTightChecker.valid false true)=true := by decide +kernel
def fits (i : Nat) (c : Row) : Bool := decide (c.v.a=27*(2*i+1) ∧ c.v.d=1728)
theorem covers : (List.range 32).all (fun i => rows.any (fits i))=true := by decide +kernel
theorem get (i : Nat) (hi : i<32) : ∃ c ∈ rows, c.v.a=27*(2*i+1) ∧ c.v.d=1728 := by
  have H := List.all_eq_true.mp covers i (List.mem_range.mpr hi)
  obtain ⟨c,hm,Hc⟩:=List.any_eq_true.mp H
  exact ⟨c,hm,of_decide_eq_true Hc⟩
end ShadowOrientedPositive3RowsFT
