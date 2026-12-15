import P53ThreeASide

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals

set_option maxHeartbeats 3000000

theorem transferRight (n : Nat) (need : P53Weighted.Need (y n))
    (ih : IH (y n)) : Transfer (y n) := by
  rcases coverA n with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35
  · have eqA : y n=4779+32768*(n/8) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact A00Transfer (n/8) ih
  · have eqA : y n=21163+32768*(n/8) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact A01Transfer (n/8) ih
  · have eqA : y n=25259+32768*(n/8) := by unfold y; omega
    have eqB : back n=4495+5832*(n/8) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A02Transfer (n/8) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=29355+32768*(n/8) := by unfold y; omega
    have eqB : back n=5224+5832*(n/8) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A03Transfer (n/8) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=683+65536*(n/16) := by unfold y; omega
    have eqB : back n=121+11664*(n/16) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A04Transfer (n/16) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=41643+65536*(n/16) := by unfold y; omega
    have eqB : back n=7411+11664*(n/16) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A05Transfer (n/16) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=45739+65536*(n/16) := by unfold y; omega
    have eqB : back n=8140+11664*(n/16) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A06Transfer (n/16) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=49835+65536*(n/16) := by unfold y; omega
    have eqB : back n=8869+11664*(n/16) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A07Transfer (n/16) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=33451+131072*(n/32) := by unfold y; omega
    have eqB : back n=5953+23328*(n/32) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A08Transfer (n/32) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=78507+131072*(n/32) := by unfold y; omega
    have eqB : back n=13972+23328*(n/32) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A09Transfer (n/32) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=82603+131072*(n/32) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact A10Transfer (n/32) ih
  · have eqA : y n=12971+262144*(n/64) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact A11Transfer (n/64) ih
  · have eqA : y n=74411+262144*(n/64) := by unfold y; omega
    have eqB : back n=13243+46656*(n/64) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A12Transfer (n/64) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=98987+262144*(n/64) := by unfold y; omega
    have eqB : back n=17617+46656*(n/64) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A13Transfer (n/64) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=139947+262144*(n/64) := by unfold y; omega
    have eqB : back n=24907+46656*(n/64) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A14Transfer (n/64) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=144043+262144*(n/64) := by unfold y; omega
    have eqB : back n=25636+46656*(n/64) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A15Transfer (n/64) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=148139+262144*(n/64) := by unfold y; omega
    have eqB : back n=26365+46656*(n/64) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A16Transfer (n/64) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=205483+524288*(n/128) := by unfold y; omega
    have eqB : back n=36571+93312*(n/128) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact A17Transfer (n/128) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=230059+524288*(n/128) := by unfold y; omega
    have eqB : back n=40945+93312*(n/128) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B00Transfer (n/128) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=271019+524288*(n/128) := by unfold y; omega
    have eqB : back n=48235+93312*(n/128) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B01Transfer (n/128) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=279211+524288*(n/128) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact B02Transfer (n/128) ih
  · have eqA : y n=8875+1048576*(n/256) := by unfold y; omega
    have eqB : back n=1579+186624*(n/256) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B03Transfer (n/256) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=17067+1048576*(n/256) := by unfold y; omega
    have eqB : back n=3037+186624*(n/256) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B04Transfer (n/256) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=492203+1048576*(n/256) := by unfold y; omega
    have eqB : back n=87601+186624*(n/256) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B05Transfer (n/256) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=541355+1048576*(n/256) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact B06Transfer (n/256) ih
  · have eqA : y n=991915+1048576*(n/256) := by unfold y; omega
    have eqB : back n=176539+186624*(n/256) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B07Transfer (n/256) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=1016491+1048576*(n/256) := by unfold y; omega
    have eqB : back n=180913+186624*(n/256) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B08Transfer (n/256) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=467627+2097152*(n/512) := by unfold y; omega
    have eqB : back n=83227+373248*(n/512) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B09Transfer (n/512) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=1581739+2097152*(n/512) := by unfold y; omega
    have eqB : back n=281515+373248*(n/512) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B10Transfer (n/512) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=533163+4194304*(n/1024) := by unfold y; omega
    rw [eqA] at ih ⊢
    exact B11Transfer (n/1024) ih
  · have eqA : y n=2630315+4194304*(n/1024) := by unfold y; omega
    have eqB : back n=468139+746496*(n/1024) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B12Transfer (n/1024) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=3613355+4194304*(n/1024) := by unfold y; omega
    have eqB : back n=643099+746496*(n/1024) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B13Transfer (n/1024) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=5710507+8388608*(n/2048) := by unfold y; omega
    have eqB : back n=1016347+1492992*(n/2048) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B14Transfer (n/2048) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=1516203+16777216*(n/4096) := by unfold y; omega
    have eqB : back n=269851+2985984*(n/4096) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B15Transfer (n/4096) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=9904811+33554432*(n/8192) := by unfold y; omega
    have eqB : back n=1762843+5971968*(n/8192) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B16Transfer (n/8192) ih
    exact rightFromSideBack n ps pb
  · have eqA : y n=26682027+33554432*(n/8192) := by unfold y; omega
    have eqB : back n=4748827+5971968*(n/8192) := by unfold back; omega
    have ps := paySide n need ih
    rw [eqA] at ih
    have pb : Transfer (back n) := by
      rw [eqB]
      exact B17Transfer (n/8192) ih
    exact rightFromSideBack n ps pb

end P53Three
