import CrossInverse1175CommonCore318Diag
namespace CrossInverse1175CommonCore318DiagV2
open CrossInverse1175CommonCore318Diag CrossInverse1175RefinedV3
set_option maxHeartbeats 15000000
def result (rows : List Row) :=
  rows.map (fun x => (x.phase%65536, decide (LeafOK x.phase x.period x.l), decide (LeafOK x.phase x.period x.r), decide (Good x)))
#eval result (rows0.take 40)
#eval result (rows0.drop 40)
#eval result (rows1.take 40)
#eval result (rows1.drop 40)
#eval result (rows2.take 40)
#eval result (rows2.drop 40)
#eval result (rows3.take 40)
#eval result (rows3.drop 40)
end CrossInverse1175CommonCore318DiagV2
