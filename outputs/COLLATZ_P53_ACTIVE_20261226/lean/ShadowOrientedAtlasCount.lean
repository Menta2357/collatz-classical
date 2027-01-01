import ShadowOrientedAtlas1024Suffix
namespace ShadowOrientedAtlasCount
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def atlas128 := ShadowOrientedAtlas128.atlas ++ ShadowOrientedAtlas128Inverse.atlas ++ ShadowOrientedAtlas128Suffix.atlas
def atlas1024 := ShadowOrientedAtlas1024A.atlas ++ ShadowOrientedAtlas1024B.atlas ++
  ShadowOrientedAtlas1024C.atlas ++ ShadowOrientedAtlas1024D.atlas ++
  ShadowOrientedAtlas1024E.atlas ++ ShadowOrientedAtlas1024F.atlas ++ ShadowOrientedAtlas1024G.atlas ++ ShadowOrientedAtlas1024Suffix.atlas

theorem ok128 : atlas128.all valid=true := by
  simp only [atlas128,List.all_append,ShadowOrientedAtlas128.atlasOK,ShadowOrientedAtlas128Inverse.atlasOK,ShadowOrientedAtlas128Suffix.atlasOK,Bool.and_self]

theorem ok1024 : atlas1024.all valid=true := by
  simp only [atlas1024,List.all_append,ShadowOrientedAtlas1024A.atlasOK,ShadowOrientedAtlas1024B.atlasOK,
    ShadowOrientedAtlas1024C.atlasOK,ShadowOrientedAtlas1024D.atlasOK,ShadowOrientedAtlas1024E.atlasOK,
    ShadowOrientedAtlas1024F.atlasOK,ShadowOrientedAtlas1024G.atlasOK,ShadowOrientedAtlas1024Suffix.atlasOK,Bool.and_self]

def covered (cs : List Cert) (m a : Nat) (rev : Bool) : Bool :=
  cs.any (fun c => decide (c.root.a=a%m ∧ c.root.d=m ∧ c.rev=rev))

theorem coverSound {cs : List Cert} {m a : Nat} {rev : Bool}
    (ok : cs.all valid=true) (h : covered cs m a rev=true) : ¬Minimal a rev := by
  unfold covered at h
  obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp h
  obtain ⟨ha,hd,hr⟩ := of_decide_eq_true hit
  have P := sound c (List.all_eq_true.mp ok c hc) (a/m)
  have eq : c.root.at (a/m)=a := by
    change c.root.a+c.root.d*(a/m)=a
    rw [ha,hd]
    exact Nat.mod_add_div a m
  rw [eq,hr] at P
  exact P

def combined (a : Nat) (rev : Bool) : Bool :=
  covered atlas128 128 a rev || covered atlas1024 1024 a rev

theorem exclude {a : Nat} {rev : Bool} (h : combined a rev=true) : ¬Minimal a rev := by
  unfold combined at h
  cases e : covered atlas128 128 a rev with
  | false => rw [e,Bool.false_or] at h; exact coverSound ok1024 h
  | true => exact coverSound ok128 e

-- A lightweight exact arithmetic audit of the membership labels;
-- boolean scans of full Cert lists are not needed to count the distinct keys.
def cell (c : Cert) : Nat := c.root.a*2 + (if c.rev then 1 else 0)
def directCount (cs : List Cert) := (cs.filter fun c => !c.rev).length
def reverseCount (cs : List Cert) := (cs.filter fun c => c.rev).length
theorem counts128 : directCount atlas128=54 ∧ reverseCount atlas128=32 := by decide +kernel
theorem counts1024 : directCount atlas1024=394 ∧ reverseCount atlas1024=360 := by decide +kernel

end ShadowOrientedAtlasCount
