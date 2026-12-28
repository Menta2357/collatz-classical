import CrossInverse1175Gap240
namespace CrossInverse1175Gap18708Diag
open CrossInverse1175RefinedV3 TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def rows : List Row := [⟨1984788,2097152,⟨45405584905249750771,47976111050506371072⟩,⟨15135194968416583591,15992037016835457024⟩,16,16,21,21⟩,
⟨2509076,4194304,⟨57399612667876343539,95952222101012742144⟩,⟨19133204222625447847,31984074033670914048⟩,16,16,22,22⟩]
#eval rows.map (fun x => (x.phase, x.period, decide (LeafOK x.phase x.period x.l), decide (LeafOK x.phase x.period x.r), decide (Good x)))
end CrossInverse1175Gap18708Diag
