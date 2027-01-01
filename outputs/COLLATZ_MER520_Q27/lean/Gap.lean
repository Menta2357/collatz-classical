import Scale
namespace MCycle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384
def B : Nat := 2^1021
def S : Nat := 2^3136
def an : Nat := 506518533727620300399841817690515004452320413051300149111136561537387471998544227742200155156370000805205390468706686208385678093004107575571456865501490
def ad : Nat := 802812881878542361991041821609292499262671012895352562337273766211591798539811244794167019310497976915689133398223027419208658746464892961206848390574203
def cn : Nat := 5400643321923460865985921972273773385943644545884578936828372657658262137827481295484971374891911122606952215705100081082352387302334022699038545706058747
def cd : Nat := 8559817145018820658237170663925709598184464036682182240760679579009887051249209066494989814746705420434077085295425899735918241029719564346541859200485036

theorem determinant : cn*ad=an*cd+1 := by decide +kernel
theorem bpos : 0 < B := by decide +kernel

theorem lowerGap : (3*B+1)^an < 2^ad*B^an := by
  rw [Nat.mul_comm (2^ad) (B^an)]
  exact strict (s:=S) (n:=508) (by decide +kernel) bpos (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upperGap : 2^cd < 3^cn := by
  exact plain (s:=S) (n:=512) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem splitTest {q k p y b : Nat} (eq : b=2^k) (h : 2^(q+k*p)<y) : 2^q*b^p<y := by
  rw [eq]
  rwa [Nat.pow_add 2 q,Nat.pow_mul 2 k] at h

/-- Both product tests are compatible with the mediant. This gives no orbit. -/
theorem boundary :
    3^(an+cn)<2^(ad+cd) ∧ 2^(ad+cd)*B^(an+cn)<(3*B+1)^(an+cn) := by
  constructor
  · exact plain (s:=S) (n:=512) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h := plain (s:=S) (n:=521) (P:=2) (R:=3*B+1)
      (a:=ad+cd+1021*(an+cn)) (d:=an+cn)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact splitTest (k:=1021) (p:=an+cn) (q:=ad+cd) (y:=(3*B+1)^(an+cn)) (b:=B) rfl h
end MCycle
