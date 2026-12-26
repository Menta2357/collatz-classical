import ShadowBurdaDyadicQuadOddNegative
namespace ShadowBurdaDyadicQuadOddNegativeDisjointV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase)
open ShadowBurdaDyadicEvenNet (uniqueRows)
set_option maxHeartbeats 200000
set_option maxRecDepth 32768
theorem sameBase (r f : Row) (rm : r∈entries) (fm : f∈entries) (n s : Nat)
    (eq : r.e.root.at n=f.e.root.at s) : r.e.base.at n+1=f.e.base.at s+1 := by
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change r.e.root.at n%2048=f.e.root.at s%2048 at ep
  rw [phase r rm n,phase f fm s] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows r rm) f fm)
  obtain ⟨S,A,D⟩ := H.resolve_left (by omega)
  have Hr := List.all_eq_true.mp entryOK r rm
  have Hf := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at Hr Hf
  have dr := (of_decide_eq_true Hr.1.2).2.1
  have df := (of_decide_eq_true Hf.1.2).2.1
  simp only [Prog.at] at eq
  rw [dr,df,ep] at eq
  have ns : n=s := by omega
  simp [Prog.at,A,D,ns]
theorem stepUnique (u v u' v' : Nat) (uu : u=u') (F : 3*u+1=2*v) (F' : 3*u'+1=2*v') : v=v' := by
  rw [←uu,F] at F'
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat)) F'
theorem fourUnique (u v w z p u' v' w' z' p' : Nat)
    (uu : u=u') (F : 3*u+1=2*v) (G : 3*v+1=2*w)
    (J : 3*w+1=2*z) (Q : 3*z+1=2*p)
    (F' : 3*u'+1=2*v') (G' : 3*v'+1=2*w')
    (J' : 3*w'+1=2*z') (Q' : 3*z'+1=2*p') : p=p' :=
  stepUnique z p z' p' (stepUnique w z w' z' (stepUnique v w v' w' (stepUnique u v u' v' uu F F') G G') J J') Q Q'
theorem notQuadCore (r f : Row) (rm : r∈entries) (fm : f∈entries)
    (n s u v w z p u' v' w' z' p' : Nat)
    (E : r.e.base.at n+1=2^0*u) (F : 3*u+1=2^1*v) (G : 3*v+1=2^1*w)
    (J : 3*w+1=2^1*z) (Q : 3*z+1=2^1*p) (op : p%2=1)
    (E' : f.e.base.at s+1=2^0*u') (F' : 3*u'+1=2^1*v') (G' : 3*v'+1=2^1*w')
    (J' : 3*w'+1=2^1*z') (Q' : 3*z'+1=2^1*p') (ep' : p'%2=0)
    (eq : r.e.root.at n=f.e.root.at s) : False := by
  have ex := sameBase r f rm fm n s eq
  have uu : u=u' := by
    simpa only [Nat.pow_zero,Nat.one_mul] using E.symm.trans (ex.trans E')
  have pp := fourUnique u v w z p u' v' w' z' p' uu F G J Q F' G' J' Q'
  have oneZero : 1=0 := op.symm.trans ((congrArg (fun n : Nat=>n%2) pp).trans ep')
  exact (by decide : ¬ (1:Nat)=0) oneZero
end ShadowBurdaDyadicQuadOddNegativeDisjointV2
