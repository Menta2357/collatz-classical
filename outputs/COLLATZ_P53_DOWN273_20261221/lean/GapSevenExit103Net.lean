import GapSevenUnion
import GapSevenExit103
import GapSevenRestored
namespace GapSevenExit103Net
open CollatzCharacterBridge.CoberturaInverted
open GapSelector
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
def rows : List Four.Row := [⟨857298112694858022997,7968993439842526298112,186676529631283,1735247072139264⟩,⟨4841794832616121172053,7968993439842526298112,1054300065700915,1735247072139264⟩,⟨27766715135761611360879699,87042659012253300578844672,44837221734842419,140555012843280384⟩,⟨71288044641888261650302035,87042659012253300578844672,115114728156482611,140555012843280384⟩]
def extras : List (Nat×Nat) := [(90749427319380639829,249031044995078946816),(1033398476236549806146643,2720083094132915643088896),(709435929729029898325,1992248359960631574528),(3030959498490409731540051,21760664753063325144711168)]
def neq (a d b s : Nat) := decide (a%Nat.gcd d s ≠ b%Nat.gcd d s)
theorem finiteDisjoint : rows.all (fun r =>
    ((Every85Net.prev ++ Every1107Net.prev).all (fun q => neq r.a r.d q.a q.d)) &&
    extras.all (fun q => neq r.a r.d q.1 q.2) &&
    neq r.a r.d 88244361363541 118747255799808 &&
    neq r.a r.d 11239179347 17179869184 &&
    (GapSevenNetControls.controls85 ++ GapSevenNetControls.controls1107).all
      (fun q => if (q.a,q.d) ∈ extras then true else neq r.a r.d q.a q.d)) = true := by decide +kernel
theorem no85_51 (k : Nat) :
    run k (X 56640252191592542109781) ≠ run k (Y 56640252191592542109781) :=
  AntiSync.obstruction (i:=307) (j:=350) (by decide +kernel) (by decide +kernel) (by decide) k
theorem no85_1075 (k : Nat) :
    run k (X 68593742351356331556949) ≠ run k (Y 68593742351356331556949) :=
  AntiSync.obstruction (i:=317) (j:=336) (by decide +kernel) (by decide +kernel) (by decide) k
theorem no1107_51 (k : Nat) :
    run k (X 114809374148014911939724371) ≠ run k (Y 114809374148014911939724371) :=
  AntiSync.obstruction (i:=342) (j:=407) (by decide +kernel) (by decide +kernel) (by decide) k
theorem no1107_1075 (k : Nat) :
    run k (X 158330703654141562229146707) ≠ run k (Y 158330703654141562229146707) :=
  AntiSync.obstruction (i:=450) (j:=287) (by decide +kernel) (by decide +kernel) (by decide) k
#print axioms finiteDisjoint
#print axioms no85_51
#print axioms no1107_1075
end GapSevenExit103Net

