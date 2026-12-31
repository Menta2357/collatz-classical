import K2Book
import ShadowBurdaGenericCheck
namespace K2LiveBook
open K2Period CentralBridge ShadowBurdaGenericCheck
set_option exponentiation.threshold 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def Admitted (s : Row) (net : Bool) := ∀ z,
  s.num z=(3*s.j z+2)*3^s.d+s.minus ∧ s.j z%Q=s.residue ∧
  LiveNow (s.j z) ∧ s.j z%2048≠1137 ∧ (net=true → ¬CompressionDelta.Updated (s.j z))
theorem give (s : Row) (net : Bool) (a b : Nat) (ok : s.ok a b)
    (p : Nat) (hp : s.residue%2048=p) (off : p≠1137)
    (tr : s.residue%3≠2 ∧ s.residue%54≠9)
    (hc : (if net then check p else liveCheck p)=true) : Admitted s net := by
 intro z
 obtain ⟨eq,h⟩ := cert s a b ok z
 have lift : ∀ m : Nat, m ∣ Q → s.j z%m=s.residue%m := by
   intro m hm
   rw [← Nat.mod_mod_of_dvd (s.j z) hm,h]
 have e := (lift 2048 (by decide +kernel)).trans hp
 refine ⟨eq,h,?_,e.symm ▸ off,?_⟩
 · have h3 : s.j z%3≠2 := (lift 3 (by decide +kernel)).symm ▸ tr.1
   have h54 : s.j z%54≠9 := (lift 54 (by decide +kernel)).symm ▸ tr.2
   have ep : s.j z=p+2048*(s.j z/2048) := by rw [← e,Nat.mod_add_div]
   have g : ShadowBurdaGenericLiveV3.Guard p := by
     cases net
     · exact liveSound p hc
     · exact (sound p hc).1
   generalize s.j z/2048=t at ep
   rw [ep] at h3 h54 ⊢
   exact ShadowBurdaGenericLiveV3.live p t g h3 h54
 · intro ht
   subst net
   have h3 : s.j z%3≠2 := (lift 3 (by decide +kernel)).symm ▸ tr.1
   have h54 : s.j z%54≠9 := (lift 54 (by decide +kernel)).symm ▸ tr.2
   have ep : s.j z=p+2048*(s.j z/2048) := by rw [← e,Nat.mod_add_div]
   generalize s.j z/2048=t at ep
   rw [ep] at h3 h54 ⊢
   exact (ShadowBurdaGenericFreshV2.fresh p t (sound p hc) h3 h54).2
end K2LiveBook
