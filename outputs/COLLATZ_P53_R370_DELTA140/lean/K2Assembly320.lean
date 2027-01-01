import K2Hits320
import NexoRest51
namespace K2Assembly320
open K2Hits320 K2Origin112 NexoMatch42 NexoBase43 NexoPhysical44
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount)
open NexoRest51 (Corridor Outside leftRows)
open CentralBridge (LiveNow)
open P53Balance (newRank)
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
def rows : List Nat := [16, 47, 65, 70, 88, 107, 115, 121, 122, 129, 131, 141, 151, 158, 172, 174, 193, 200, 206, 213, 214, 221, 223, 235, 291, 316, 330, 333, 382, 401, 417, 419, 423, 426, 444, 446, 465, 470, 487, 524, 529, 535, 552, 554, 558, 559, 579, 580, 582, 587, 604, 620, 625, 644, 654, 658, 673, 675, 683, 694, 704, 712, 718, 735, 743, 758, 766, 775, 780, 781, 782, 785, 786, 800, 804, 805, 806, 807, 812, 813, 816, 818, 821, 824]
def keep (q : Nat) := hits.all (fun e => decide (q<e.1 ∨ e.2.1<q))
def Visible (p : Nat) : Prop := ∀ a b s t : Nat, (a,b,s,t)∈hits → p<a ∨ b≤p
def good (e : Nat×Nat×Nat×Nat) := decide (0<e.1 ∧ e.1<e.2.1 ∧ e.2.1≤824) &&
    hits.all (fun f => decide (e.2.1<f.1 ∨ f.2.1≤e.2.1))
theorem bounds : hits.length=70 ∧ hits.all good=true := by decide +kernel
theorem ends {a b s t : Nat} (mem : (a,b,s,t)∈hits) :
    (0<a ∧ a<b ∧ b≤824) ∧ Visible b := by
  have h := List.all_eq_true.mp bounds.2 _ mem
  simp only [good,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1,?_⟩
  intro u w l r f
  exact of_decide_eq_true (List.all_eq_true.mp h.2 (u,w,l,r) f)
theorem origin : Visible 0 := by
  intro a b s t mem
  exact Or.inl (ends mem).1.1
theorem walk {p : Nat} (hp : Visible p) (no : ¬∃ m s t : Nat,(p+1,m,s,t)∈hits) :
    Visible (p+1) ∧ keep (p+1)=true := by
  have g : ∀ a b s t : Nat, (a,b,s,t)∈hits → p+1<a ∨ b<p+1 := by
    intro a b s t mem
    have vis := hp a b s t mem
    have ne : a≠p+1 := by intro eq; subst a; exact no ⟨b,s,t,mem⟩
    omega
  constructor
  · intro a b s t mem; have := g a b s t mem; omega
  · unfold keep
    apply List.all_eq_true.mpr
    rintro ⟨a,b,s,t⟩ mem
    exact decide_eq_true (g a b s t mem)
theorem inventory : rows.Nodup ∧ rows.length=84 ∧ leftRows.length=244 ∧ leftRows.filter keep=rows := by decide +kernel
def Other84 (z : Nat) := Transfer (NexoCorridor50.J z) ∧ ∀ n ∈ rows, Transfer (label v n z)
theorem pay (rem : Outside) (i z : Nat) (root : Root i z) (ih : Below Corridor i) (h : Other84 z)
    (n : Nat) (pos : 0<n) (le : n≤824) (k : keep n=true) : Transfer (label v n z) := by
  by_cases hp : n∈K2Paid458.positions
  · exact NexoBase43.paid n hp z
  by_cases b : n∈K2Pending112.B
  · exact K2Pending112.pendingPay z (local112 NexoRest51.phase (NexoRest51.extra rem) root ih) n b
  have nt : n∈K2Pending112.T := (K2Pending112.memT n).mpr ⟨pos,le,hp,fun e => b ((K2Pending112.memB n).mpr e)⟩
  by_cases c : n∈K2Cone10.rows
  · exact K2Cone10.transfer Corridor NexoRest51.phase rem i z root ih n c
  have l : n∈leftRows := List.mem_filter.mpr ⟨nt,decide_eq_true c⟩
  apply h.2 n
  rw [←inventory.2.2.2]
  exact List.mem_filter.mpr ⟨l,k⟩
theorem start (links : Links) (z : Nat) (payAll : ∀ n, 0<n → n≤824 → keep n=true → Transfer (label v n z)) :
    Converges (X (idx 0 z)) := by
  have aux : ∀ d p : Nat, p≤824 → 824≤p+d → Visible p → Converges (X (idx p z)) := by
    intro d
    induction d with
    | zero =>
       intro p le ge _
       have e : p=824 := by omega
       rw [e,NexoChain45.terminal]
       exact NexoChain45.powConverges _
    | succ d ih =>
       intro p le ge vis
       by_cases eq : p=824
       · rw [eq,NexoChain45.terminal]
         exact NexoChain45.powConverges _
       apply (converges_shift _ (ticks p)).mp
       rw [NexoChain45.physical p z (by omega)]
       by_cases ex : ∃ m s t : Nat,(p+1,m,s,t)∈hits
       · obtain ⟨m,s,t,mem⟩ := ex
         obtain ⟨⟨_,gt,lm⟩,vm⟩ := ends mem
         have prev := ih m lm (by omega) vm
         have nz : m≠0 := by omega
         have nxt : idx m z = label v m z := by simp [idx,src,label,nz]
         rw [nxt] at prev
         apply (converges_shift _ s).mp
         rw [links _ _ _ _ mem z]
         exact (converges_shift _ t).mpr prev
       · obtain ⟨vn,ke⟩ := walk vis ex
         have prev := ih (p+1) (by omega) (by omega) vn
         have nxt : idx (p+1) z = label v (p+1) z := by simp [idx,src,label]
         rw [nxt] at prev
         exact payAll _ (by omega) (by omega) ke prev
  exact aux 824 0 (by decide) (by decide) origin

open NexoOrigin46 (R K L t kl)
private theorem add2 (n : Nat) : n+5449=266+(n+5183) := by omega
private theorem aff4 (t : Nat) : 155+3^5*t=27*(5+9*t)+20 := by ring
private theorem aff5 (l : Nat) : 2+3^2*(3*l+2)=27*l+20 := by ring
private theorem step9 (u : Nat) : orbit (323+512*u) 9 = Y (5+9*u) := by
  rw [show (512:Nat)=2^9 from rfl, (R370Cut149.liftOrbit 9 323 u).2,
      show orbit 323 9=155 by decide +kernel,show oddCount 323 9=5 by decide +kernel]
  exact aff4 u
private theorem step6 (k l : Nat) (e : X k=12+64*X l) : orbit (X k) 6 = Y l := by
  rw [e, show (64:Nat)=2^6 from rfl, (R370Cut149.liftOrbit 6 12 (X l)).2,
      show orbit 12 6=2 by decide +kernel,show oddCount 12 6=2 by decide +kernel]
  exact aff5 l
private theorem glue (u k l : Nat) (f : orbit u 9=Y k) (e : orbit (X k) 6=Y l)
    (pk : Transfer k) (pl : Transfer l) (cl : Converges (X l)) : Converges u :=
  (converges_shift u 9).mp (f.symm ▸ pk ((converges_shift (X k) 6).mp (e.symm ▸ pl cl)))
theorem reach (z : Nat) (initX : Converges (X (idx 0 z))) : Converges (R z) := by
  have g : (3^1101*R z+PrincipalJKL.D)%2^266=0 := by
    rw [NexoOrigin46.book,add2 (K2Period.exp z),Nat.pow_add,Nat.mul_mod_right]
  obtain ⟨_,_,pk,pl⟩ := PrincipalJKL.contacts (R z) (t z) (K z) (L z) g rfl rfl (kl z)
  exact glue (R z) (K z) (L z) (step9 (t z)) (step6 _ _ (kl z)) pk pl initX
open NexoCorridor50 (J jbook)
private theorem time (m s z : Nat) (h : 5335 ≤ m) :
    (m+s*z-5335)+5449=m+s*z+114 := by omega
theorem assemble (i z : Nat) (h : K2Origin112.Root i z)
    (initX : Converges (X (idx 0 z)))
    (pay : Transfer (J z)) : Transfer i := by
  have hr := NexoOrigin46.book z
  unfold K2Period.exp at hr
  rw [time K2Period.m0 K2Period.L z (by decide +kernel)] at hr
  have he : 2 ∣ K2Period.m0+K2Period.L*z :=
    Nat.dvd_add (by decide +kernel : 2 ∣ K2Period.m0)
      (dvd_mul_of_dvd_left (show 2 ∣ K2Period.L from ⟨3^1102,rfl⟩) z)
  exact NexoJoint49.reduce _ i (J z) (R z) h (jbook z) hr he
    (reach z initX) pay

theorem step (links : Links) (rem : Outside) (i z : Nat) (h : Root i z) (ih : Below Corridor i)
    (other : Other84 z) : Transfer i :=
  assemble i z h (start links z (pay rem i z h ih other)) other.1
def External84 := ∀ i z, LiveNow i → Root i z → Other84 z
theorem restore (links : Links) (pay : External84) (rem : Outside) : K2Golden149.Remaining := by
  have aux : ∀ b i, LiveNow i → Corridor i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i li ci hi
      obtain ⟨z,h⟩ := ci
      apply step links rem i z h _ (pay i z li h)
      intro j lj cj lt
      exact ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
  intro i li old
  by_cases ci : Corridor i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
theorem remaining_iff (links : Links) (pay : External84) : K2Golden149.Remaining ↔ Outside :=
  ⟨fun old i li off => old i li (fun u => off (.inl u)),restore links pay⟩
end K2Assembly320
