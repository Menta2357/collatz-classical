import Terras92SmallControlCertificates

namespace Terras92SmallControlClosed

open TerrasClock
open Terras92SmallControlBase
open Terras92SmallControlCertificates

/-- Exact finite coverage of every source in `[2,100000)`. -/
theorem allSmallCross {N : Nat} (lower : 2 ≤ N) (upper : N < 100000) :
    crossesN N = true := by
  by_cases h000 : N < 1002
  · exact checkBlockAt block000 (by omega) h000
  by_cases h001 : N < 2002
  · exact checkBlockAt block001 (by omega) h001
  by_cases h002 : N < 3002
  · exact checkBlockAt block002 (by omega) h002
  by_cases h003 : N < 4002
  · exact checkBlockAt block003 (by omega) h003
  by_cases h004 : N < 5002
  · exact checkBlockAt block004 (by omega) h004
  by_cases h005 : N < 6002
  · exact checkBlockAt block005 (by omega) h005
  by_cases h006 : N < 7002
  · exact checkBlockAt block006 (by omega) h006
  by_cases h007 : N < 8002
  · exact checkBlockAt block007 (by omega) h007
  by_cases h008 : N < 9002
  · exact checkBlockAt block008 (by omega) h008
  by_cases h009 : N < 10002
  · exact checkBlockAt block009 (by omega) h009
  by_cases h010 : N < 11002
  · exact checkBlockAt block010 (by omega) h010
  by_cases h011 : N < 12002
  · exact checkBlockAt block011 (by omega) h011
  by_cases h012 : N < 13002
  · exact checkBlockAt block012 (by omega) h012
  by_cases h013 : N < 14002
  · exact checkBlockAt block013 (by omega) h013
  by_cases h014 : N < 15002
  · exact checkBlockAt block014 (by omega) h014
  by_cases h015 : N < 16002
  · exact checkBlockAt block015 (by omega) h015
  by_cases h016 : N < 17002
  · exact checkBlockAt block016 (by omega) h016
  by_cases h017 : N < 18002
  · exact checkBlockAt block017 (by omega) h017
  by_cases h018 : N < 19002
  · exact checkBlockAt block018 (by omega) h018
  by_cases h019 : N < 20002
  · exact checkBlockAt block019 (by omega) h019
  by_cases h020 : N < 21002
  · exact checkBlockAt block020 (by omega) h020
  by_cases h021 : N < 22002
  · exact checkBlockAt block021 (by omega) h021
  by_cases h022 : N < 23002
  · exact checkBlockAt block022 (by omega) h022
  by_cases h023 : N < 24002
  · exact checkBlockAt block023 (by omega) h023
  by_cases h024 : N < 25002
  · exact checkBlockAt block024 (by omega) h024
  by_cases h025 : N < 26002
  · exact checkBlockAt block025 (by omega) h025
  by_cases h026 : N < 27002
  · exact checkBlockAt block026 (by omega) h026
  by_cases h027 : N < 28002
  · exact checkBlockAt block027 (by omega) h027
  by_cases h028 : N < 29002
  · exact checkBlockAt block028 (by omega) h028
  by_cases h029 : N < 30002
  · exact checkBlockAt block029 (by omega) h029
  by_cases h030 : N < 31002
  · exact checkBlockAt block030 (by omega) h030
  by_cases h031 : N < 32002
  · exact checkBlockAt block031 (by omega) h031
  by_cases h032 : N < 33002
  · exact checkBlockAt block032 (by omega) h032
  by_cases h033 : N < 34002
  · exact checkBlockAt block033 (by omega) h033
  by_cases h034 : N < 35002
  · exact checkBlockAt block034 (by omega) h034
  by_cases h035 : N < 36002
  · exact checkBlockAt block035 (by omega) h035
  by_cases h036 : N < 37002
  · exact checkBlockAt block036 (by omega) h036
  by_cases h037 : N < 38002
  · exact checkBlockAt block037 (by omega) h037
  by_cases h038 : N < 39002
  · exact checkBlockAt block038 (by omega) h038
  by_cases h039 : N < 40002
  · exact checkBlockAt block039 (by omega) h039
  by_cases h040 : N < 41002
  · exact checkBlockAt block040 (by omega) h040
  by_cases h041 : N < 42002
  · exact checkBlockAt block041 (by omega) h041
  by_cases h042 : N < 43002
  · exact checkBlockAt block042 (by omega) h042
  by_cases h043 : N < 44002
  · exact checkBlockAt block043 (by omega) h043
  by_cases h044 : N < 45002
  · exact checkBlockAt block044 (by omega) h044
  by_cases h045 : N < 46002
  · exact checkBlockAt block045 (by omega) h045
  by_cases h046 : N < 47002
  · exact checkBlockAt block046 (by omega) h046
  by_cases h047 : N < 48002
  · exact checkBlockAt block047 (by omega) h047
  by_cases h048 : N < 49002
  · exact checkBlockAt block048 (by omega) h048
  by_cases h049 : N < 50002
  · exact checkBlockAt block049 (by omega) h049
  by_cases h050 : N < 51002
  · exact checkBlockAt block050 (by omega) h050
  by_cases h051 : N < 52002
  · exact checkBlockAt block051 (by omega) h051
  by_cases h052 : N < 53002
  · exact checkBlockAt block052 (by omega) h052
  by_cases h053 : N < 54002
  · exact checkBlockAt block053 (by omega) h053
  by_cases h054 : N < 55002
  · exact checkBlockAt block054 (by omega) h054
  by_cases h055 : N < 56002
  · exact checkBlockAt block055 (by omega) h055
  by_cases h056 : N < 57002
  · exact checkBlockAt block056 (by omega) h056
  by_cases h057 : N < 58002
  · exact checkBlockAt block057 (by omega) h057
  by_cases h058 : N < 59002
  · exact checkBlockAt block058 (by omega) h058
  by_cases h059 : N < 60002
  · exact checkBlockAt block059 (by omega) h059
  by_cases h060 : N < 61002
  · exact checkBlockAt block060 (by omega) h060
  by_cases h061 : N < 62002
  · exact checkBlockAt block061 (by omega) h061
  by_cases h062 : N < 63002
  · exact checkBlockAt block062 (by omega) h062
  by_cases h063 : N < 64002
  · exact checkBlockAt block063 (by omega) h063
  by_cases h064 : N < 65002
  · exact checkBlockAt block064 (by omega) h064
  by_cases h065 : N < 66002
  · exact checkBlockAt block065 (by omega) h065
  by_cases h066 : N < 67002
  · exact checkBlockAt block066 (by omega) h066
  by_cases h067 : N < 68002
  · exact checkBlockAt block067 (by omega) h067
  by_cases h068 : N < 69002
  · exact checkBlockAt block068 (by omega) h068
  by_cases h069 : N < 70002
  · exact checkBlockAt block069 (by omega) h069
  by_cases h070 : N < 71002
  · exact checkBlockAt block070 (by omega) h070
  by_cases h071 : N < 72002
  · exact checkBlockAt block071 (by omega) h071
  by_cases h072 : N < 73002
  · exact checkBlockAt block072 (by omega) h072
  by_cases h073 : N < 74002
  · exact checkBlockAt block073 (by omega) h073
  by_cases h074 : N < 75002
  · exact checkBlockAt block074 (by omega) h074
  by_cases h075 : N < 76002
  · exact checkBlockAt block075 (by omega) h075
  by_cases h076 : N < 77002
  · exact checkBlockAt block076 (by omega) h076
  by_cases h077 : N < 78002
  · exact checkBlockAt block077 (by omega) h077
  by_cases h078 : N < 79002
  · exact checkBlockAt block078 (by omega) h078
  by_cases h079 : N < 80002
  · exact checkBlockAt block079 (by omega) h079
  by_cases h080 : N < 81002
  · exact checkBlockAt block080 (by omega) h080
  by_cases h081 : N < 82002
  · exact checkBlockAt block081 (by omega) h081
  by_cases h082 : N < 83002
  · exact checkBlockAt block082 (by omega) h082
  by_cases h083 : N < 84002
  · exact checkBlockAt block083 (by omega) h083
  by_cases h084 : N < 85002
  · exact checkBlockAt block084 (by omega) h084
  by_cases h085 : N < 86002
  · exact checkBlockAt block085 (by omega) h085
  by_cases h086 : N < 87002
  · exact checkBlockAt block086 (by omega) h086
  by_cases h087 : N < 88002
  · exact checkBlockAt block087 (by omega) h087
  by_cases h088 : N < 89002
  · exact checkBlockAt block088 (by omega) h088
  by_cases h089 : N < 90002
  · exact checkBlockAt block089 (by omega) h089
  by_cases h090 : N < 91002
  · exact checkBlockAt block090 (by omega) h090
  by_cases h091 : N < 92002
  · exact checkBlockAt block091 (by omega) h091
  by_cases h092 : N < 93002
  · exact checkBlockAt block092 (by omega) h092
  by_cases h093 : N < 94002
  · exact checkBlockAt block093 (by omega) h093
  by_cases h094 : N < 95002
  · exact checkBlockAt block094 (by omega) h094
  by_cases h095 : N < 96002
  · exact checkBlockAt block095 (by omega) h095
  by_cases h096 : N < 97002
  · exact checkBlockAt block096 (by omega) h096
  by_cases h097 : N < 98002
  · exact checkBlockAt block097 (by omega) h097
  by_cases h098 : N < 99002
  · exact checkBlockAt block098 (by omega) h098
  exact checkBlockAt tail (by omega) (by omega)

/-- The small-range clock bound, now proved internally by the recurrent
finite verifier rather than assumed as an external premise. -/
theorem smallClockControl : Terras92Bounded2300.SmallClockControl := by
  intro N k lower upper first
  have checked : crossesN N = true := allSmallCross lower upper
  obtain ⟨τ, _, bounded, crossing⟩ := crossesNSound checked
  by_contra tooLate
  have prior : 2 ^ τ ≤ 3 ^ oddCount N τ := first.2 τ (by omega)
  exact (Nat.not_le_of_gt crossing) prior

/-- Bounded 92-run descent with no `SmallClockControl`, `Inputs`, or
Weaver premise in the signature.  The physical first crossing is supplied. -/
theorem firstDescentClosed {N k : Nat} (lower : 2 ≤ N)
    (first : FirstContraction N k) (runs : oddRuns N k = 92)
    (upper : oddCount N k ≤ 2300) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ oddCount N k * N + additive N k :=
  Terras92Bounded2300.firstDescentWithSmallControl
    smallClockControl lower first runs upper

end Terras92SmallControlClosed

#print axioms Terras92SmallControlClosed.allSmallCross
#print axioms Terras92SmallControlClosed.smallClockControl
#print axioms Terras92SmallControlClosed.firstDescentClosed
