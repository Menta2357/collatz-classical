import Job46Red19Delta
namespace Common75Cut167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def S : Prog := ⟨7032938231786867261559788684743915944290445421033278984762988741932980527375798066173,7926190560277110781428916444232112506471066060666837519217355415621206994794069088256⟩
def A : Prog := ⟨1187219818797079246359216394494893109429652260923754966109450194834139312203841965882204006567,1338008412784320453399348642770560233799371743506709670790405432741892729774928607484980494336⟩
theorem leaf : Q19Exact.checkLeaf S := by decide +kernel
theorem sep : Q19Exact.separate S := by decide +kernel
theorem rank : AutoRank.check weights522 ⟨A.a,A.d,S.a,S.d⟩=true := by decide +kernel
#print axioms leaf
#print axioms sep
#print axioms rank
end Common75Cut167
