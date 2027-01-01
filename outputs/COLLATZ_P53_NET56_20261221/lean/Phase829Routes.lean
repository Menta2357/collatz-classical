import Phase829Sources

namespace Phase829Routes
open CollatzCharacterBridge.CoberturaInverted
open Phase829Books
open Phase829Sources
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

theorem transfer_r0 (rest : Phase829.Rest829) (u : Nat) : Transfer (r0_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r0_p0 u) (r0_p1 u)).mp hx
  have h2 := (Phase829.pay rest (r0_source1 u)) h1
  have h3 := (P53Three.meeting (r0_p2 u) (r0_p3 u)).mp h2
  have h4 := (Phase829.pay rest (r0_source2 u)) h3
  have h5 := (P53Three.meeting (r0_p4 u) (r0_p5 u)).mp h4
  have h6 := (Phase829.pay rest (r0_source3 u)) h5
  have h7 := (P53Three.meeting (r0_p6 u) (r0_p7 u)).mp h6
  have h8 := (Phase829.pay rest (r0_source4 u)) h7
  have h9 := (P53Three.meeting (r0_p8 u) (r0_p9 u)).mp h8
  have h10 := (Phase829.pay rest (r0_source5 u)) h9
  have h11 := (P53Three.meeting (r0_p10 u) (r0_p11 u)).mp h10
  have h12 := (Phase829.pay rest (r0_source6 u)) h11
  exact (P53Three.meeting (r0_p12 u) (r0_p13 u)).mp h12

theorem transfer_r1 (rest : Phase829.Rest829) (u : Nat) : Transfer (r1_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r1_p0 u) (r1_p1 u)).mp hx
  have h2 := (Phase829.pay rest (r1_source1 u)) h1
  have h3 := (P53Three.meeting (r1_p2 u) (r1_p3 u)).mp h2
  have h4 := (Phase829.pay rest (r1_source2 u)) h3
  exact (P53Three.meeting (r1_p4 u) (r1_p5 u)).mp h4

theorem transfer_even (rest : Phase829.Rest829) (u : Nat) : Transfer (even_a u) := by
  intro hx
  have h1 := (P53Three.meeting (even_p0 u) (even_p1 u)).mp hx
  have h2 := (Phase829.pay rest (even_source1 u)) h1
  have h3 := (P53Three.meeting (even_p2 u) (even_p3 u)).mp h2
  have h4 := (Phase829.pay rest (even_source2 u)) h3
  exact (P53Three.meeting (even_p4 u) (even_p5 u)).mp h4

theorem transfer_row308 (rest : Phase829.Rest829) (u : Nat) : Transfer (row308_a u) := by
  intro hx
  have h1 := (P53Three.meeting (row308_p0 u) (row308_p1 u)).mp hx
  have h2 := (Phase829.pay rest (row308_source1 u)) h1
  have h3 := (P53Three.meeting (row308_p2 u) (row308_p3 u)).mp h2
  have h4 := (Phase829.pay rest (row308_source2 u)) h3
  exact (P53Three.meeting (row308_p4 u) (row308_p5 u)).mp h4

end Phase829Routes
