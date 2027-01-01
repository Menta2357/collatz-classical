import Job96PaletteGuardedIx2Delta1021
namespace NexoUniformIx2Historical
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open NexoPaletteHistoricalBridge63 (Good payLeaf leaf leaf_at meeting)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
structure Row where
  r : Nat
  b : Nat
  deriving DecidableEq, Repr
def lift (p : Prog) (g : Row) : Prog := ⟨p.at g.r,p.d*2^g.b⟩
def O (g : Row) := lift ⟨10976344567366118397,11673330234144325632⟩ g
def J2 (g : Row) := lift ⟨3097566112026117,3294258113514384⟩ g
def J0 (g : Row) := lift ⟨293363905320114771,311992186885373952⟩ g
def J (g : Row) := lift ⟨16520352597472627,17569376605410048⟩ g

theorem paidOf (g : Row) (p2 : ∀ v, Get ((O g).at v) → Transfer ((J2 g).at v))
    (gj : Good (O g) (J g)) (g0 : Good (O g) (J0 g))
    (hx : meet (xp (O g)) 53 (xp (J2 g)) 0 = true)
    (hm : meet (yp (J2 g)) 0 (xp (J g)) 4 = true)
    (hn : meet (yp (J g)) 8 (xp (J0 g)) 28 = true)
    (hy : meet (yp (J0 g)) 7 (yp (O g)) 36 = true)
    (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) := by
  have Hx := shift_meet (xp (O g)) 53 (xp (J2 g)) 0 hx v
  have Hm := shift_meet (yp (J2 g)) 0 (xp (J g)) 4 hm v
  have Hn := shift_meet (yp (J g)) 8 (xp (J0 g)) 28 hn v
  have Hy := shift_meet (yp (J0 g)) 7 (yp (O g)) 36 hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at Hm Hn
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (payLeaf (O g) (J0 g) g0 v get (Hn (payLeaf (O g) (J g) gj v get (Hm (p2 v get (Hx H))))))
theorem pay26 (v : Nat) (get : Get ((O ⟨26,7⟩).at v)) : Transfer ((J2 ⟨26,7⟩).at v) := by
  let t := 14444706553287+68630377364883*v
  have e : (J2 ⟨26,7⟩).at v = 4773+6144*t := by
    dsimp [J2,lift,Prog.at,t]
    omega
  rw [e]
  have p0 := payLeaf (O ⟨26,7⟩) (leaf 9547 12288 ⟨14444706553287,68630377364883⟩) (by decide +kernel) v get
  rw [leaf_at] at p0
  change Transfer (9547+12288*t) at p0
  have p1 := payLeaf (O ⟨26,7⟩) (leaf 76381 98304 ⟨14444706553287,68630377364883⟩) (by decide +kernel) v get
  rw [leaf_at] at p1
  change Transfer (76381+98304*t) at p1
  have p2 := payLeaf (O ⟨26,7⟩) (leaf 229141 294912 ⟨14444706553287,68630377364883⟩) (by decide +kernel) v get
  rw [leaf_at] at p2
  change Transfer (229141+294912*t) at p2
  intro hx
  have x0 := (meeting (P53Repair677.path2_0 t) (P53Repair677.path2_1 t)).mp hx
  have y0 := p0 x0
  have x1 := (meeting (P53Repair677.path2_2 t) (P53Repair677.path2_3 t)).mp y0
  have y1 := p1 x1
  have x2 := (meeting (P53Repair677.path2_4 t) (P53Repair677.path2_5 t)).mp y1
  have y2 := p2 x2
  exact (meeting (P53Repair677.path2_6 t) (P53Repair677.path2_7 t)).mp y2
theorem whole26 (v : Nat) (get : Get ((O ⟨26,7⟩).at v)) : Transfer ((O ⟨26,7⟩).at v) :=
  paidOf ⟨26,7⟩ pay26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v get
theorem pay68 (v : Nat) (get : Get ((O ⟨68,7⟩).at v)) : Transfer ((J2 ⟨68,7⟩).at v) := by
  let t := 36964049126140+68630377364883*v
  have e : (J2 ⟨68,7⟩).at v = 69+6144*t := by
    dsimp [J2,lift,Prog.at,t]
    omega
  rw [e]
  have p0 := payLeaf (O ⟨68,7⟩) (leaf 139 12288 ⟨36964049126140,68630377364883⟩) (by decide +kernel) v get
  rw [leaf_at] at p0
  change Transfer (139+12288*t) at p0
  have p1 := payLeaf (O ⟨68,7⟩) (leaf 1117 98304 ⟨36964049126140,68630377364883⟩) (by decide +kernel) v get
  rw [leaf_at] at p1
  change Transfer (1117+98304*t) at p1
  have p2 := payLeaf (O ⟨68,7⟩) (leaf 3349 294912 ⟨36964049126140,68630377364883⟩) (by decide +kernel) v get
  rw [leaf_at] at p2
  change Transfer (3349+294912*t) at p2
  intro hx
  have x0 := (meeting (P53Local521.path69_0 t) (P53Local521.path69_1 t)).mp hx
  have y0 := p0 x0
  have x1 := (meeting (P53Local521.path69_2 t) (P53Local521.path69_3 t)).mp y0
  have y1 := p1 x1
  have x2 := (meeting (P53Local521.path69_4 t) (P53Local521.path69_5 t)).mp y1
  have y2 := p2 x2
  exact (meeting (P53Local521.path69_6 t) (P53Local521.path69_7 t)).mp y2
theorem whole68 (v : Nat) (get : Get ((O ⟨68,7⟩).at v)) : Transfer ((O ⟨68,7⟩).at v) :=
  paidOf ⟨68,7⟩ pay68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v get
#print axioms whole26
#print axioms whole68
end NexoUniformIx2Historical
