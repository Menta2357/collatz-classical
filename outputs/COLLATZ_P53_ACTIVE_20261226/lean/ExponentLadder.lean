import ExponentDoubleReal
import ExponentLadderCore
namespace ExponentLadder
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
theorem real_finish (t k u : Nat) (no7 : k≠7)
    (pos : 0<u) (dy : 2^99∣u) (e : 128*4^k*u=9*Q19Second.z.at t+7)
    (get : Get (Q19Second.org t)) :
    Converges (3*u-1) → Converges (27*(4^k*u)-1) :=
  ExponentLadderCore.finish ExponentDoubleSkip.real_double t k u no7 pos dy e get
#print axioms real_finish
end ExponentLadder
