import P28EvenBooks

namespace P28Block
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open P28BlockBooks P28EvenBooks
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem oddStep {x y j o c : Nat} {w : String}
    (input : Path x 2 (X j) 0 0 "EE")
    (output : Path y 2 (Y j) o c w)
    (tr : Transfer j) : Converges x → Converges y := by
  intro hx
  exact (P53Three.pathConv output).mpr (tr ((P53Three.pathConv input).mp hx))

private theorem evenStep {x y z o p c e : Nat} {w v : String}
    (input : Path x 2 z o c w) (output : Path y 2 z p e v) :
    Converges x → Converges y :=
  (P53Three.meeting input output).mp

theorem transport23 (k : Nat) (hk : 0<k) (tr : Transfer (v23 k)) :
    Transfer (j23 k) := by
  intro hx
  have hv := (P53Three.pathConv (xj23 k hk)).mp hx
  exact (P53Three.meeting (yj23 k hk) (yv23 k hk)).mpr (tr hv)

theorem transport27 (k : Nat) (hk : 0<k) (tr : Transfer (v27 k)) :
    Transfer (j27 k) := by
  intro hx
  have hv := (P53Three.meeting (xj27 k hk) (xv27 k hk)).mp hx
  exact (P53Three.meeting (yj27 k hk) (yv27 k hk)).mpr (tr hv)

theorem direct25 (k : Nat) (hk : 0<k) : Transfer (j25 k) :=
  (P53Three.meeting (meetX25 k hk) (meetY25 k hk)).mp

theorem direct29 (k : Nat) (hk : 0<k) : Transfer (j29 k) :=
  (P53Three.meeting (meetX29 k hk) (meetY29 k hk)).mp

/-- Four pointwise source requests; the 25 and 29 rows close by physical meetings. -/
theorem block (k : Nat) (hk : 0<k)
    (p19 : Transfer (P28Joint.first k))
    (p21 : Transfer (P28N21.v k))
    (p23 : Transfer (v23 k))
    (p27 : Transfer (v27 k)) :
    Converges (3^19*P28N19.d k-1) →
    Converges (3^31*P28N19.d k-1) := by
  have b19 := P28N19.in19 (P28N19.param k)
  rw [(P28N19.original k hk).2.2, ← Nat.mul_assoc] at b19
  intro h19
  have hx19 : Converges (X (P28Joint.origin k)) :=
    (P53Three.pathConv b19).mp h19
  have hy19 : Converges (Y (P28Joint.origin k)) :=
    (P28N19.transport (P28N19.param k)).mpr p19 hx19
  rw [P28Joint.join k hk] at hy19
  have hy21 : Converges (Y (P28N21.j k)) :=
    P28N21.transport k hk p21 hy19
  have h22 : Converges (3^22*P28N19.d k-1) :=
    (P53Three.pathConv (P28N21.rightBook k hk)).mpr hy21
  have h23 : Converges (3^23*P28N19.d k-1) :=
    evenStep (P28EvenBooks.left22 k hk) (P28EvenBooks.right22 k hk) h22
  have h24 : Converges (3^24*P28N19.d k-1) :=
    oddStep (in23 k hk) (out23 k hk) (transport23 k hk p23) h23
  have h25 : Converges (3^25*P28N19.d k-1) :=
    evenStep (P28EvenBooks.left24 k hk) (P28EvenBooks.right24 k hk) h24
  have h26 : Converges (3^26*P28N19.d k-1) :=
    oddStep (in25 k hk) (out25 k hk) (direct25 k hk) h25
  have h27 : Converges (3^27*P28N19.d k-1) :=
    evenStep (P28EvenBooks.left26 k hk) (P28EvenBooks.right26 k hk) h26
  have h28 : Converges (3^28*P28N19.d k-1) :=
    oddStep (in27 k hk) (out27 k hk) (transport27 k hk p27) h27
  have h29 : Converges (3^29*P28N19.d k-1) :=
    evenStep (P28EvenBooks.left28 k hk) (P28EvenBooks.right28 k hk) h28
  have h30 : Converges (3^30*P28N19.d k-1) :=
    oddStep (in29 k hk) (out29 k hk) (direct29 k hk) h29
  exact evenStep (P28EvenBooks.left30 k hk) (P28EvenBooks.right30 k hk) h30

end P28Block
