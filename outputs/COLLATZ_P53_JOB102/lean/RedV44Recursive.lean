import AffineTrace
import RedV43Height
namespace RedV44Recursive
open TerrasClock
set_option maxHeartbeats 1500000
def K (t : Nat) :=19517+65536*t
def B (t : Nat) :=5863+19683*t
theorem left (t : Nat) : orbit (K t+2) 16=B t := by
  have E := AffineTrace.sound 16 19519 65536 5863 19683 (by decide +kernel) t
  dsimp [K,B]
  simpa only [show ∀ x:Nat,19517+65536*x+2=19519+65536*x by intro x;omega] using E
theorem right (t : Nat) : orbit (3*K t+2) 16=3*B t-2 := by
  have E := AffineTrace.sound 16 58553 196608 17587 59049 (by decide +kernel) t
  dsimp [K,B]
  have H1 : 3*(19517+65536*t)+2=58553+196608*t := by omega
  have H2 : 3*(5863+19683*t)-2=17587+59049*t := by omega
  rw [H1,H2]
  exact E
theorem meet (t k v : Nat) (hv:0<v) (e:B t=RedV43Height.A k v) (g:(3^(k+3)*v)%4=1) :
    orbit (K t+2) (16+(k+6))=orbit (3*K t+2) (16+(k+6)) := by
  rw [orbit_add (K t+2) 16 (k+6),orbit_add (3*K t+2) 16 (k+6),left,right,e]
  exact RedV43Height.meet k v hv g
#print axioms meet
end RedV44Recursive
