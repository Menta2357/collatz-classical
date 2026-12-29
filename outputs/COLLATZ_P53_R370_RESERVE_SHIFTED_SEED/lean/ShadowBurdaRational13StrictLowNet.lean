import ShadowBurdaRational13StrictLow
namespace ShadowBurdaRational13StrictLowNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13
open ShadowBurdaRational13Strict (StrictGet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ e : Row, e∈entries ∧ ∃ t q u w : Nat,
    i=e.root.at t ∧ (q=6 ∨ q=7) ∧ ShadowBurdaRational13StrictLow.good q e ∧ ¬ShadowBurdaRational13Low.good q e ∧ 13*e.base.at t=4+16^q*u ∧ 13*w=4+3^q*u
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ (StrictGet i → Transfer i) := by
  obtain ⟨h3,h54,e,em,t,q,u,w,rfl,hq,ok,no,E,R⟩ := g
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have safe := ShadowBurdaGenericCheck.sound e.phase H.2
  have eq := ShadowBurdaRational13NetV2.rootForm e em t
  rw [eq] at h3 h54
  obtain ⟨l,c,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l c x y z v
  refine ⟨l,c,x,y,z,v,ShadowBurdaRational13NetV2.outsideThree e em t,?_,?_,
    ShadowBurdaRational13StrictLow.allPaid e em t q u w hq ok E R⟩
  · intro G
    obtain ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj e em t f fm s eq
  · intro G
    obtain ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj e em t f fm s eq


theorem lowMono : entries.all (fun e => entries.all (fun f => decide
    (e.phase≠f.phase ∨
      ((ShadowBurdaRational13Low.good 6 f → ShadowBurdaRational13Low.good 6 e) ∧
       (ShadowBurdaRational13Low.good 6 f → ShadowBurdaRational13Low.good 7 e) ∧
       (ShadowBurdaRational13Low.good 7 f → ShadowBurdaRational13Low.good 7 e)))))=true := by decide +kernel

theorem noLow (e : Row) (em : e∈entries) (t q u w : Nat)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u)
    (W : w%2048=19) (hq : q=6 ∨ q=7) (no : ¬ShadowBurdaRational13Low.good q e) :
    ¬ShadowBurdaRational13LowNetV2.Guard (e.root.at t) := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,ok,EE,RR⟩
  have ep := congrArg (fun n : Nat => n%2048) eq
  change e.root.at t%2048=f.root.at s%2048 at ep
  rw [ShadowBurdaRational13NetV2.phase e em t,ShadowBurdaRational13NetV2.phase f fm s] at ep
  have F := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ShadowBurdaRational13HistoricalCRTV2.uniqueRows e em) f fm)
  obtain ⟨A,D,B,C,pos⟩ := F.resolve_left (by omega)
  simp only [Prog.at] at eq
  rw [←A,←D] at eq
  have ts : t=s := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have ex : e.base.at t=f.base.at s := by simp [Prog.at,B,C,ts]
  rw [←ex] at EE
  have U : u%2=1 := by
    have H := congrArg (fun n : Nat => n%2) R
    change (13*w)%2=(4+3^q*u)%2 at H
    rw [Nat.add_mod,Nat.mul_mod (3^q),ShadowBurdaAdjacentEvenCRTV3.odd3 q] at H
    have wodd : w%2=1 := by omega
    omega
  by_cases pgt : p>q
  · have pow : (16:Nat)^p=16^q*(16*16^(p-q-1)) := by
      rw [Nat.mul_comm 16,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
    rw [pow,Nat.mul_assoc] at EE
    have mul : 16^q*u=16^q*(16*16^(p-q-1)*v) := by omega
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) mul
    rw [Nat.mul_assoc] at eq
    omega
  have cond := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp lowMono e em) f fm)).resolve_left (by omega)
  rcases hq with h|h <;> subst q
  · have p6 : p=6 := by omega
    subst p
    exact no (cond.1 ok)
  · have p67 : p=6 ∨ p=7 := by omega
    rcases p67 with h|h <;> subst p
    · exact no (cond.2.1 ok)
    · exact no (cond.2.2 ok)

theorem families (e : Row) (em : e∈entries) (q : Nat) (hq : q=6 ∨ q=7)
    (ok : ShadowBurdaRational13StrictLow.good q e) (no : ¬ShadowBurdaRational13Low.good q e) :
    ∃ t₀ : Nat, t₀<2^(4*q+11) ∧
      (∀ v : Nat, let i := e.root.at (t₀+2^(4*q+11)*v)
        i%3≠2 → i%54≠9 → Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i ∧
          ¬ShadowBurdaRational13CheapNet.Guard i ∧ ¬ShadowBurdaRational13LowNetV2.Guard i) ∧
      (∃ v : Nat, v<3 ∧ Guard (e.root.at (t₀+2^(4*q+11)*v)) ∧
        ¬ShadowBurdaRational13NetV2.Guard (e.root.at (t₀+2^(4*q+11)*v)) ∧
        ¬ShadowBurdaRational13CheapNet.Guard (e.root.at (t₀+2^(4*q+11)*v)) ∧
        ¬ShadowBurdaRational13LowNetV2.Guard (e.root.at (t₀+2^(4*q+11)*v))) := by
  obtain ⟨t0,lt,all⟩ := ShadowBurdaRational13HistoricalCRTV2.uniform e em q 19 (by omega) rfl
  have A : ∀ v : Nat, let i:=e.root.at (t0+2^(4*q+11)*v)
      i%3≠2 → i%54≠9 → Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i ∧
        ¬ShadowBurdaRational13CheapNet.Guard i ∧ ¬ShadowBurdaRational13LowNetV2.Guard i := by
    intro v
    dsimp only
    intro h3 h54
    obtain ⟨u,w,E,W,rr⟩ := all v
    exact ⟨⟨h3,h54,e,em,_,q,u,w,rfl,hq,ok,no,E,W⟩,
      ShadowBurdaRational13HistoricalCRTV2.notOld e em _ q u w E W rr,
      ShadowBurdaRational13LowNetV2.notHigher e em _ q u w E W rr (by omega),
      noLow e em _ q u w E W rr hq no⟩
  refine ⟨t0,lt,A,?_⟩
  let d:=e.root.d*2^(4*q+11)
  have od := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaRational13HistoricalCRTV2.rootOdd3 e em)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases od with H|H <;> rcases ShadowBurdaAdjacentCRTV3.pow2mod (4*q+11) with J|J <;>
      rw [H,J] <;> decide
  obtain ⟨v,hv,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.root.at t0) d mod
  have E' : e.root.at (t0+2^(4*q+11)*v)%3=1 := by
    have ex : e.root.at (t0+2^(4*q+11)*v)=e.root.at t0+d*v := by
      simp [Prog.at,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨v,hv,A v (by omega) (by omega)⟩
end ShadowBurdaRational13StrictLowNet
