import Base0Q12H2Fusion
import Base65H0

namespace Base0Q12H2Two

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Q12H2Prefix (a g)
open Base0Q12H3Even (CleanOdd)
open Base0Q12H3Leaves (OutsideQ)
open Base0Corte58Q12 (aQ)
open Base0Direct27 (Book)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def w (m : Nat) := 62 + 2187*m
def u (m : Nat) := 115 + 4096*m
def v (m : Nat) := 348 + 12288*m
def offset (s : Nat) := 422141161772810048 + 1350851717672992089*s

theorem xu (m : Nat) : Path (X (u m)) 12 (w m) 6 989 "OOEOOOEOEEEE" := by
  have p : Path 347 12 62 6 989 "OOEOOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (u m)=347+12288*m by unfold X u; omega]
  exact liftAffine (z:=3) p (by decide) (by decide) m

theorem yu (m : Nat) : Path (Y (u m)) 12 (3*w m+2) 5 10673 "OEEEEOEEEOOO" := by
  have p : Path 3125 12 188 5 10673 "OEEEEOEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (u m)=3125+110592*m by unfold Y u; omega,
      show 3*w m+2=188+6561*m by unfold w; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) m

theorem xv (m : Nat) : Path (X (v m)) 12 (3*w m+2) 6 7514 "EOOEOEEOEEOO" := by
  have p : Path 1046 12 188 6 7514 "EOOEOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (v m)=1046+36864*m by unfold X v; omega,
      show 3*w m+2=188+6561*m by unfold w; omega]
  exact liftAffine (z:=9) p (by decide) (by decide) m

theorem yv (m : Nat) : Path (Y (v m)) 12 (9*w m+2) 5 5672 "EEEOEOOEEOEO" := by
  have p : Path 9416 12 560 5 5672 "EEEOEOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (v m)=9416+331776*m by unfold Y v; omega,
      show 9*w m+2=560+19683*m by unfold w; omega]
  exact liftAffine (z:=81) p (by decide) (by decide) m

private theorem toBook {x k y o B : Nat} {word : String}
    (p : Path x k y o B word) : Book x k y o B :=
  ⟨p.1,p.2.1,p.2.2.1⟩

private theorem follow {x y z k l o p B C : Nat}
    (left : Book x k y o B) (right : Book y l z p C) :
    Book x (k+l) z (o+p) (3^p*B+2^k*C) := by
  obtain ⟨hx,hxo,hxB⟩ := left
  obtain ⟨hy,hyo,hyB⟩ := right
  exact ⟨by rw [orbit_add,hx,hy],
    by rw [oddCount_add,hx,hxo,hyo],
    by rw [additive_add,hx,hyo,hxB,hyB]⟩

private theorem conv {x y k o B : Nat} (p : Book x k y o B) :
    Converges x ↔ Converges y := by
  have sh := converges_shift x k
  rw [p.1] at sh
  exact sh.symm

theorem payU (clean : CleanOdd) (m : Nat) (ok : m%3 ≠ 1) :
    Transfer (u m) := by
  apply clean
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · intro j; unfold u aQ; omega

theorem payV (clean : CleanOdd) (m : Nat) : Transfer (v m) := by
  exact Base0Q12H3EvenComplete.transferEvenDiv3 clean (v m)
    (by unfold v; omega) (by unfold v; omega)

/-- The only logical arrows point from X to Y. All other steps use
    equality of physical endpoints in the indicated direction. -/
theorem bridge (clean : CleanOdd) (m : Nat) (ok : m%3 ≠ 1) :
    Converges (w m) → Converges (9*w m+2) := by
  intro hw
  have hxu := (conv (toBook (xu m))).mpr hw
  have hyu := payU clean m ok hxu
  have hmid := (conv (toBook (yu m))).mp hyu
  have hxv := (conv (toBook (xv m))).mpr hmid
  exact (conv (toBook (yv m))).mp (payV clean m hxv)

private theorem ee (x : Nat) : Path (4*x) 2 x 0 0 "EE" := by
  have p : Path 0 2 0 0 0 "EE" := by unfold Path; decide +kernel
  simpa only [Nat.zero_add,Nat.one_mul] using
    (liftAffine (z:=1) (da:=4) (db:=1) p (by decide) (by decide) x)

private theorem oeo (x : Nat) : Path (8*x+1) 3 (9*x+2) 2 7 "OEO" := by
  have p : Path 1 3 2 2 7 "OEO" := by unfold Path; decide +kernel
  rw [Nat.add_comm (8*x),Nat.add_comm (9*x)]
  exact liftAffine (z:=1) p (by decide) (by decide) x

theorem gEnd (s : Nat) : Book (Y (g (1+4*s))) 8 (w (offset s)) 3 23 := by
  have p := toBook (Base0Q12H2Prefix.gy (1+4*s))
  rw [show 738578176637708601509+2954312706550833698643*(1+4*s)=
      4*w (offset s) by unfold w offset; omega] at p
  exact follow p (toBook (ee _))

theorem aEnd (s : Nat) :
    Book (Y (a (1+4*s))) 65 (9*w (offset s)+2) 40 85629166344503157601 := by
  have suffix := toBook (oeo (w (offset s)))
  have entry : 8*w (offset s)+1 =
      1477156353275417203019+5908625413101667397286*(1+4*s) := by
    unfold w offset
    omega
  rw [entry] at suffix
  have chain := follow (toBook (Base0Q12H2Prefix.ay (1+4*s))) suffix
  have cost : 3^2*5927484912834604697+2^62*7 = 85629166344503157601 := by decide
  rw [cost, show 62+3=65 by decide, show 38+2=40 by decide] at chain
  exact chain

/-- The auxiliaries exceed the original. Their justification is exterior. -/
theorem sourceOrder (s : Nat) :
    a (1+4*s) < u (offset s) ∧ u (offset s) < v (offset s) := by
  unfold a u v offset
  omega

/-- A direct alternative on the signed Base65 return domain. -/
def Signed (x : Nat) : Prop :=
  x%2=1 ∧ Base65H0.Guard ((3*x+1)/2)

theorem signedBooks {x : Nat} (ok : Signed x) : Base65H0.Join x (9*x+2) := by
  obtain ⟨odd,h⟩ := ok
  have p : Base65H0.Book x ((3*x+1)/2) 1 1 1 := by
    constructor
    · change Nexo701.F x=_
      unfold Nexo701.F
      split <;> omega
    · simp only [Nat.pow_one]; omega
  have q : Base65H0.Book (9*x+2) (9*((3*x+1)/2)-1) 1 1 1 := by
    constructor
    · change Nexo701.F (9*x+2)=_
      unfold Nexo701.F
      split <;> omega
    · simp only [Nat.pow_one]; omega
  exact Base65H0.Join.prepend p q (Base65H0.guarded_books h)

private theorem stable (x : Nat) : Converges x ↔ Converges (Nexo701.F x) := by
  have eq : Nexo701.F x=orbit x 1 := by
    change Nexo701.F x=shortcut x
    unfold Nexo701.F shortcut
    split <;> split <;> omega
  rw [eq]
  exact (converges_shift x 1).symm

theorem signedBridge {x : Nat} (ok : Signed x) :
    Converges x → Converges (9*x+2) := by
  obtain ⟨z,k,l,o,p,B,C,hx,hy⟩ := signedBooks ok
  have backwards : Base65H0.Join (9*x+2) x := ⟨z,l,k,p,o,C,B,hy,hx⟩
  exact Base65H0.Join.transfer backwards stable

theorem exit1 {x : Nat} (r : x%128=59) : Signed x := by
  refine ⟨by omega,?_⟩
  let k := (3*x+1)/2
  have eq : (3*x+1)/2=8*(k/8)+1 := by unfold k; omega
  rw [eq]
  apply Base65H0.Guard.exit1
  have ne : 9*(k/8)+2=8*((9*(k/8)+2)/8)+5 := by unfold k; omega
  rw [ne]
  exact Base65H0.NeighborGuard.close _

theorem exit15 {x : Nat} (r : x%1024=735) : Signed x := by
  refine ⟨by omega,?_⟩
  let k := (3*x+1)/2
  have eq : (3*x+1)/2=64*(k/64)+15 := by unfold k; omega
  rw [eq]
  apply Base65H0.Guard.exit15
  have ne : 81*(k/64)+20=8*((81*(k/64)+20)/8)+5 := by unfold k; omega
  rw [ne]
  exact Base65H0.NeighborGuard.close _

theorem signed1514 (j : Nat) : Signed (w (offset (47+128*j))) := by
  apply exit1
  unfold w offset
  omega

theorem signed20330 (j : Nat) : Signed (w (offset (635+1024*j))) := by
  apply exit15
  unfold w offset
  omega

/-- If the signed route is unavailable, the two forward transfers suffice. -/
theorem dispatch (clean : CleanOdd) (s : Nat) :
    Converges (w (offset s)) → Converges (9*w (offset s)+2) := by
  by_cases hit : Signed (w (offset s))
  · exact signedBridge hit
  · exact bridge clean (offset s) (by unfold offset; omega)

theorem transfer10 (rem : OutsideQ) (s : Nat) : Transfer (aQ (10+32*s)) := by
  have clean : CleanOdd := Base0Q12H3Leaves.underOutside rem
  rw [show 10+32*s=2+8*(1+4*s) by omega, ← Base0Q12H2Prefix.aEq]
  intro hx
  have hg := Base0Q12H2Fusion.carryG clean (1+4*s) hx
  have hw := (conv (gEnd s)).mp hg
  have paid := dispatch clean s hw
  exact (conv (aEnd s)).mpr paid

theorem transferFamily (rem : OutsideQ) (z : Nat) (guard : z%8=2) :
    Transfer (aQ z) := by
  by_cases h : z%32=10
  · have eq : z=10+32*(z/32) := by omega
    rw [eq]
    exact transfer10 rem (z/32)
  exact Base0Q12H2Fusion.transferFamily rem z (by omega)

end Base0Q12H2Two
