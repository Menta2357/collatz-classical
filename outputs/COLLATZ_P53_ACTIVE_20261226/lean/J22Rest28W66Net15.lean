import J22Rest28W66Partial2
namespace J22Rest28W66Net15
open CentralBridge CollatzCharacterBridge.CoberturaInverted
theorem pay (k : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (1209910267321384238603933839617021+1642875177895785304339727354167296*k)) :
    Transfer (243076842513465825222392353107+330061593551697137477502369792*k) := by
  have P := J22Rest28RankedCore.pay 1209910267321384238603933839617021 1642875177895785304339727354167296
    20256403542788818768532696061 27505132795974761456458530816 k ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  let q := 1364673459195615+1853020188851841*k
  have p : Transfer (Ports45.F1021 q) := by
    unfold q Ports45.F1021
    rw [show 1351138765821+14843406974976*(1364673459195615+1853020188851841*k)=20256403542788818768532696061+27505132795974761456458530816*k by omega]
    exact P
  have h := Ports45.bridge2 q p
  change Transfer (16213665190227+178120883699712*(1364673459195615+1853020188851841*k)) at h
  rw [show 16213665190227+178120883699712*(1364673459195615+1853020188851841*k)=243076842513465825222392353107+330061593551697137477502369792*k by omega] at h
  exact h

theorem payFrom (z : Nat) (hz : z%17179869184=12652269872)
    (ih : RankedUnion.Lower Joint1001.Candidate (J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*z)) :
    Transfer (J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*z) := by
  have eq : z=12652269872+17179869184*(z/17179869184) := by omega
  rw [show J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*z=1209910267321384238603933839617021+1642875177895785304339727354167296*(z/17179869184) by
    calc
      _ = J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*(12652269872+17179869184*(z/17179869184)) := congrArg (fun x => J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*x) eq
      _ = _ := by unfold J22Rest28W66Guard.a0 J22Rest28W66Guard.ad; omega] at ih
  rw [show J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*z=243076842513465825222392353107+330061593551697137477502369792*(z/17179869184) by
    calc
      _ = J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*(12652269872+17179869184*(z/17179869184)) := congrArg (fun x => J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*x) eq
      _ = _ := by unfold J22Rest28W66Guard.c0 J22Rest28W66Guard.cd; omega]
  exact pay _ ih
end J22Rest28W66Net15
