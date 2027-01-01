import ShadowBurdaDyadicSignedCut19
namespace ShadowBurdaDyadicHalfCenter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
structure Row where
  z : Nat
  k : Nat
  lo : Prog
  hi : Prog
  j : Nat
  pos : Nat
  neg : Nat
def rows : List Row := [
  ⟨0,5,⟨0,1⟩,⟨308,19683⟩,9,308,0⟩,
  ⟨1,3,⟨2,36⟩,⟨410,8748⟩,5,0,76⟩,
  ⟨2,5,⟨1,9⟩,⟨13841,177147⟩,9,0,5842⟩,
  ⟨3,3,⟨4,36⟩,⟨8612,78732⟩,7,0,136⟩,
  ⟨4,5,⟨2,9⟩,⟨2768,19683⟩,7,0,1606⟩,
  ⟨5,3,⟨2,12⟩,⟨4511,26244⟩,7,137,0⟩,
  ⟨6,5,⟨2,9⟩,⟨35984,177147⟩,9,0,3382⟩,
  ⟨7,3,⟨26,108⟩,⟨6151,26244⟩,5,0,167⟩,
  ⟨8,5,⟨1,3⟩,⟨15686,59049⟩,9,0,3997⟩,
  ⟨9,3,⟨11,36⟩,⟨2597,8748⟩,5,0,76⟩,
  ⟨10,5,⟨1,3⟩,⟨19376,59049⟩,9,0,307⟩,
  ⟨11,3,⟨13,36⟩,⟨28295,78732⟩,7,0,136⟩,
  ⟨12,5,⟨4,9⟩,⟨69200,177147⟩,9,0,9532⟩,
  ⟨13,3,⟨5,12⟩,⟨11072,26244⟩,7,137,0⟩,
  ⟨14,5,⟨13,27⟩,⟨240812,531441⟩,9,0,15067⟩,
  ⟨15,3,⟨53,108⟩,⟨12712,26244⟩,5,0,167⟩,
  ⟨16,5,⟨2,3⟩,⟨3383,6561⟩,7,0,991⟩,
  ⟨17,3,⟨20,36⟩,⟨4784,8748⟩,5,0,76⟩,
  ⟨18,5,⟨17,27⟩,⟨34138,59049⟩,7,0,3041⟩,
  ⟨19,3,⟨22,36⟩,⟨47978,78732⟩,7,0,136⟩,
  ⟨20,5,⟨2,3⟩,⟨37829,59049⟩,9,0,1537⟩,
  ⟨21,3,⟨8,12⟩,⟨17633,26244⟩,7,137,0⟩,
  ⟨22,5,⟨20,27⟩,⟨41519,59049⟩,7,0,2221⟩,
  ⟨23,3,⟨80,108⟩,⟨19273,26244⟩,5,0,167⟩,
  ⟨24,5,⟨8,9⟩,⟨15070,19683⟩,7,0,2426⟩,
  ⟨25,3,⟨29,36⟩,⟨6971,8748⟩,5,0,76⟩,
  ⟨26,5,⟨8,9⟩,⟨16300,19683⟩,7,0,1196⟩,
  ⟨27,3,⟨31,36⟩,⟨67661,78732⟩,7,0,136⟩,
  ⟨28,5,⟨26,27⟩,⟨52591,59049⟩,7,0,4271⟩,
  ⟨29,3,⟨11,12⟩,⟨24194,26244⟩,7,137,0⟩,
  ⟨30,5,⟨80,81⟩,⟨168844,177147⟩,7,0,6116⟩,
  ⟨31,3,⟨107,108⟩,⟨25834,26244⟩,5,0,167⟩
]
def valid (r:Row) : Bool :=
  meet ⟨r.z,32⟩ r.k r.lo 0 &&
  meet ⟨2187*r.z+1093,2187*32⟩ r.k r.hi 0 &&
  decide (r.hi.a+r.neg=3^r.j*r.lo.a+r.pos ∧ r.hi.d=3^r.j*r.lo.d ∧
    (r.j=5 ∨ r.j=7 ∨ r.j=9) ∧ r.k≤5)
theorem allOK : rows.all valid=true := by decide +kernel
theorem cover : (List.range 32).all (fun z=>rows.any (fun r=>decide (r.z=z)))=true := by decide +kernel
theorem counts : (rows.filter (fun r=>r.j==5)).length=8 ∧
    (rows.filter (fun r=>r.j==7)).length=16 ∧
    (rows.filter (fun r=>r.j==9)).length=8 := by decide +kernel
theorem normalize (z:Nat) : ∃ r : Row, r∈rows ∧ r.z=z%32 ∧ r.k≤5 ∧
    orbit (2187*z+1093) r.k+r.neg=3^r.j*orbit z r.k+r.pos ∧
    (r.j=5 ∨ r.j=7 ∨ r.j=9) := by
  have E : z%32∈List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨r,rm,R⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ E)
  have Z := of_decide_eq_true R
  have Q := List.all_eq_true.mp allOK r rm
  simp only [valid,Bool.and_eq_true] at Q
  obtain ⟨⟨L,H⟩,S⟩ := Q
  obtain ⟨A,B,C,K⟩ := of_decide_eq_true S
  let t:=z/32
  have eq : z=r.z+32*t := by dsimp [t]; rw [Z]; exact (Nat.mod_add_div z 32).symm
  have l := meet_sound ⟨r.z,32⟩ r.k r.lo 0 L t
  have h := meet_sound ⟨2187*r.z+1093,2187*32⟩ r.k r.hi 0 H t
  simp only [Prog.at,orbit] at l h
  rw [←eq] at l
  have U : 2187*r.z+1093+2187*32*t=2187*z+1093 := by rw [eq,Nat.mul_add]; omega
  rw [U] at h
  refine ⟨r,rm,Z,K,?_,C⟩
  rw [l,h,B,Nat.mul_add,Nat.mul_assoc]
  omega
end ShadowBurdaDyadicHalfCenter
