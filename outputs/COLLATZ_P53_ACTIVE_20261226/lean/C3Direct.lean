import Q19Low
namespace C3Direct
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Q19Second (z org)
open Q19Low (Data Guard Word start high)
open QAutomaton
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

def Extra (t : Nat) := ∃ h d bs, Data t h d bs ∧ 3^h*d%4=3 ∧ 3^h*d%16≠3

theorem transfer (t : Nat) (e : Extra t) : LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Rest28Triple.Get (org t) → Transfer (org t)) := by
  obtain ⟨h,d,bs,g,_⟩ := e
  exact Q19Low.result t ⟨h,d,bs,g⟩

theorem separate (t : Nat) (e : Extra t) : ¬Q19Pre.Guard t ∧ ¬Q19C1.Guard t ∧ ¬Q19All.Guard t ∧ ¬Q19Low.Extra t := by
  obtain ⟨h,d,bs,⟨hs,eq,odd,_⟩,res,nres⟩ := e
  have low : z.at t%8≠0 := by rcases hs with rfl|rfl <;> omega
  have ne : t%128≠74 := by dsimp [z,Prog.at] at low;omega
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨w,_,_,f,_⟩;unfold Q19Pre.T at f;omega
  · rintro ⟨w,_,_,_,f,_⟩;unfold Q19Pre.T at f;omega
  · rintro ⟨l,b,hl,f,g,lim⟩
    have le : l<3 := by
      by_cases a : l<3
      · exact a
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤l by omega)
      rw [Nat.pow_add,Nat.mul_assoc] at f
      omega
    have p : 3^l*b%16=3 := by
      rcases g with ⟨r,_⟩|⟨_,k⟩
      · exact r
      · have := lim (Q19C1.residue k);omega
    have ls : l=1 ∨ l=2 := by omega
    rcases hs with rfl|rfl <;> rcases ls with rfl|rfl <;> omega
  · rintro ⟨l,b,ws,⟨ls,f,ob,_⟩,p⟩
    rcases hs with rfl|rfl <;> rcases ls with rfl|rfl <;> omega

private def check (a : State) (x y : Nat) : List Bool → Bool
  | [] => true
  | b::bs => decide (x%2=b.toNat) &&
    (if swap a b then check (step a b) (F y) (F x) bs
     else check (step a b) (F x) (F y) bs)
private theorem checked (bs : List Bool) (a : State) (x y : Nat) :
    check a x y bs=true ↔ Tracks a x y bs := by
  induction bs generalizing a x y with
  | nil => simp [check,Tracks]
  | cons b bs ih =>
    by_cases sw : swap a b <;> simp only [check,Tracks,sw,if_true,if_false,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem crt {h r t : Nat} {bs : List Bool} (hs : h=1 ∨ h=2) (odd : r%2=1)
    (c : 3^h*r%4=3) (nc : 3^h*r%16≠3) (g : Word h r bs) (len : 4≤bs.length)
    (seed : z.at t=2^h*(r+2^bs.length*(z.at t/2^(h+bs.length)))) (v : Nat) :
    Extra (t+2^(h+bs.length)*v) := by
  let i := z.at t/2^(h+bs.length)+z.d*v
  have eq : z.at (t+2^(h+bs.length)*v)=2^h*(r+2^bs.length*i) := by
    have f : z.at (t+2^(h+bs.length)*v)=z.at t+z.d*(2^(h+bs.length)*v) := by
      dsimp only [Prog.at];rw [Nat.mul_add,Nat.add_assoc]
    rw [f]
    conv => lhs;lhs;rw [seed]
    unfold i
    conv => rhs;rw [Nat.mul_add (2^bs.length),← Nat.add_assoc r,Nat.mul_add (2^h)]
    rw [Nat.pow_add 2 h bs.length]
    congr 1
    ac_rfl
  refine ⟨h,r+2^bs.length*i,bs,⟨hs,eq,?_,Q19Low.propagate hs odd g i⟩,?_,?_⟩
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le len
    rw [e,Nat.pow_add,Nat.mul_assoc];omega
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le len
    rw [e,Nat.pow_add,Nat.mul_assoc,Nat.mul_add (3^h),← Nat.mul_assoc (3^h) (2^4),
      Nat.mul_comm (3^h) (2^4),Nat.mul_assoc (2^4)]
    omega
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le len
    rw [e,Nat.pow_add,Nat.mul_assoc,Nat.mul_add (3^h),← Nat.mul_assoc (3^h) (2^4),
      Nat.mul_comm (3^h) (2^4),Nat.mul_assoc (2^4)]
    omega

theorem family14760 (v : Nat) : Extra (14760+32768*v) := by
  let bs := [true,false,false,true,true,true,true,false,true,false,false,true,false,true]
  have g : Word 1 7293 bs := ⟨(checked _ _ _ _).mp (by unfold bs;decide +kernel),by unfold bs;decide +kernel⟩
  exact crt (h:=1) (t:=14760) (r:=7293) (by decide) (by decide) (by decide) (by decide) g (by unfold bs;decide) (by unfold bs;decide +kernel) v

theorem family4958 (v : Nat) : Extra (4958+65536*v) := by
  let bs := [true,true,true,true,true,true,true,false,false,false,false,true,false,true]
  have g : Word 2 2431 bs := ⟨(checked _ _ _ _).mp (by unfold bs;decide +kernel),by unfold bs;decide +kernel⟩
  exact crt (h:=2) (t:=4958) (r:=2431) (by decide) (by decide) (by decide) (by decide) g (by unfold bs;decide) (by unfold bs;decide +kernel) v
end C3Direct
