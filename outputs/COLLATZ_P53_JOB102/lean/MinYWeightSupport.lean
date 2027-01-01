import MinYGet
namespace MinYWeightSupport
structure Sector where
  m : Nat
  r : Nat
  w : Nat
def sectors : List Sector := [⟨32,3,17179869184⟩,
⟨256,199,68719476736⟩,
⟨2048,341,557918780⟩,
⟨2048,1075,63472558907⟩,
⟨2048,7,16547492⟩,
⟨2048,13,15553⟩,
⟨2048,941,4962⟩,
⟨2048,21,72311⟩,
⟨2048,25,558428⟩,
⟨2048,1,13961946⟩,
⟨2048,27,563126⟩,
⟨2048,31,279369⟩,
⟨2048,33,709996⟩,
⟨2048,37,49710⟩,
⟨2048,39,8730⟩,
⟨2048,677,69052⟩,
⟨2048,29,92072⟩,
⟨2048,217,10952⟩,
⟨2048,1557,828889⟩,
⟨2048,43,22025⟩,
⟨6144,2097,21849⟩,
⟨165888,98353,1619⟩,
⟨18432,49,846179⟩,
⟨18432,12337,61373⟩,
⟨165888,6193,2158⟩,
⟨165888,24625,2158⟩,
⟨165888,43057,2158⟩,
⟨165888,61489,2158⟩,
⟨165888,79921,2158⟩,
⟨165888,116785,2158⟩,
⟨165888,135217,2158⟩,
⟨165888,153649,2158⟩,
⟨6144,55,8683⟩,
⟨55296,45111,1619⟩,
⟨55296,2103,736567⟩,
⟨55296,8247,736479⟩,
⟨55296,14391,736466⟩,
⟨55296,20535,736461⟩,
⟨55296,26679,736458⟩,
⟨55296,32823,736457⟩,
⟨55296,38967,736455⟩,
⟨55296,51255,736454⟩,
⟨2048,57,92616⟩,
⟨2048,69,5755⟩,
⟨2048,73,16386⟩]
def excluded : List Nat := [1, 7, 13, 21, 25, 27, 29, 31, 33, 37, 39, 43, 49, 55, 57, 69, 73, 217, 341, 677, 1075, 1557, 941]
def supported (s : Sector) : Bool :=
  (s.m==32 && s.r==3) ||
  (s.m==256 && s.r==199) ||
  (s.m>0 && s.m%2048==0 && excluded.contains (s.r%2048))
theorem allSupported : sectors.all supported=true := by decide +kernel
def wt (i : Nat) : List Sector → Nat
  | [] => 1
  | s::ss => max (if i%s.m=s.r then s.w else 1) (wt i ss)
theorem noMatch (i : Nat) (N32 : i%32≠3) (N256 : i%256≠199)
    (N : i%2048∉excluded) (s : Sector) (H : supported s=true) :
    i%s.m≠s.r := by
  intro E
  simp only [supported,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.contains_eq_mem] at H
  rcases H with (⟨M,R⟩|⟨M,R⟩)|⟨⟨P,D⟩,K⟩
  · rw [M,R] at E
    exact N32 E
  · rw [M,R] at E
    exact N256 E
  · have V : 2048∣s.m := Nat.dvd_of_mod_eq_zero D
    have Q : i%2048=s.r%2048 := by
      rw [←E,Nat.mod_mod_of_dvd _ V]
    exact N (Q ▸ K)
theorem wtOneGeneric (i : Nat) (ss : List Sector) (H : ss.all supported=true)
    (N32 : i%32≠3) (N256 : i%256≠199) (N : i%2048∉excluded) : wt i ss=1 := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at H
    simp [wt,noMatch i N32 N256 N s H.1,ih H.2]
theorem weightOne (i : Nat) (N32 : i%32≠3) (N256 : i%256≠199)
    (N : i%2048∉excluded) : wt i sectors=1 :=
  wtOneGeneric i sectors allSupported N32 N256 N
end MinYWeightSupport
