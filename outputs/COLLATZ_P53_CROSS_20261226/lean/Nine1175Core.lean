import Nine1175H8

namespace Nine1175Fast
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def q (k : Nat) := Shadow1175InverseNineV2.q k
def w (k : Nat) := Shadow1175InverseNineV2.w k

theorem hit37 (m : Nat) (phase : m%256=37) :
    Shadow1175Inverse1607.Hit (1+m) := by
  let t := m/256
  have rep : m=37+256*t := by dsimp [t]; omega
  have H := meet_sound ⟨112,768⟩ 5 ⟨38,256⟩ 5 (by decide +kernel) t
  change orbit (112+768*t) 5=orbit (38+256*t) 5 at H
  rw [show 112+768*t=3*(1+m)-2 by omega,
      show 38+256*t=1+m by omega] at H
  unfold Shadow1175Inverse1607.Hit
  change orbit (3*(1+m)-2) (5+11)=orbit (1+m) (5+11)
  rw [orbit_add,orbit_add]
  exact congrArg (fun x => orbit x 11) H

theorem normalIndex (k h b : Nat) (hh : 9≤h)
    (eq : 3*q k+1=2*(1+4^h*b)) :
    ∃ u : Nat, q k=174763+524288*u := by
  have hp : 4^h=262144*4^(h-9) := by
    calc
      4^h = 4^(9+(h-9)) := by congr 1; omega
      _ = 262144*4^(h-9) := by rw [Nat.pow_add,show (4:Nat)^9=262144 by decide]
  let c := 4^(h-9)*b
  have prod : 4^h*b=262144*c := by rw [hp]; dsimp [c]; ac_rfl
  have E : 3*q k+1=2+524288*c := by
    rw [prod] at eq
    omega
  have cm : c%3=1 := by omega
  let u := c/3
  have ce : c=1+3*u := by dsimp [u]; omega
  refine ⟨u,?_⟩
  omega

theorem transferHigh (k h b : Nat) (hh : 9≤h)
    (eq : 3*q k+1=2*(1+4^h*b))
    (phase : (3^h*b)%256=37) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (w k)) := by
  obtain ⟨u,qu⟩ := normalIndex k h b hh eq
  have odd : q k%2=1 := by rw [qu]; omega
  have norm := Shadow1175Inverse1607.inverseNormalize h b (hit37 (3^h*b) phase)
  have left : 1+3*(4^h*b)=3*(1+4^h*b)-2 := by omega
  rw [left] at norm
  exact Shadow1175InverseNineV2.transferOfTerminal k
    (Nine1175H8.oddTerminal (q k) (1+4^h*b) odd eq norm)

end Nine1175Fast
