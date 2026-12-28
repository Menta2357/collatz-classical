import Q19Exact
namespace MixedEvenCut167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def S : Prog := ⟨316154370082594187737287530009796303696662021787039942234239849951160053324344492508157,507276195857735090011450652430855200414148227882677601229910746599757247666820421648384⟩
def A : Prog := ⟨53369547917385576928933813462546742227605150257685432126935262071767955773426057657796443285671,85632538418196509017558313137315854963159791584429418930585947695481134705595430879038751637504⟩
#eval decide (Q19Exact.checkLeaf S)
#eval decide (Q19Exact.separate S)
#eval AutoRank.check weights522 ⟨A.a,A.d,S.a,S.d⟩
theorem leaf : Q19Exact.checkLeaf S := by decide +kernel
theorem sep : Q19Exact.separate S := by decide +kernel
theorem rank : AutoRank.check weights522 ⟨A.a,A.d,S.a,S.d⟩=true := by decide +kernel
#print axioms leaf
#print axioms sep
#print axioms rank
end MixedEvenCut167
