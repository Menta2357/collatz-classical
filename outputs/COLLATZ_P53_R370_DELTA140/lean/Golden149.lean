import K2Live438
import GGHistory149
namespace GGOdd149
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoOddTernaryInverseRouter TerrasClock
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
def check (m k : Nat) : Bool :=
  let y := orbit (3*k+2) (4+m)
  if y%27=10 then
    (List.range 6).all fun q =>
      let c := 2^m*(5+16*(y/27))-3^q*k
      decide (1≤q → 2^m<3^q → c≤265 → c%2=1 →
        (c%3 = (2^m*2)%3 ∨ (m=3 ∧ q=2 ∧ c=3) ∨ (m=4 ∧ q=3 ∧ c=15) ∨ (m=5 ∧ q=4 ∧ c=57)))
  else true
theorem checked (m k : Nat) (_lo : 1≤m) (hi : m≤5) (lt : k<2^(4+m)) : check m k=true := by
  have B : (List.range 6).all (fun n => (List.range (2^(4+n))).all (check n))=true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp B m (List.mem_range.mpr (by omega))) k (List.mem_range.mpr lt)

theorem low (t : Nat) : orbit (X (5+16*t)) 4=10+27*t := by
  have h := meet_sound (xp ⟨5,16⟩) 4 ⟨10,27⟩ 0 (by decide +kernel) t
  rw [xp_at] at h
  exact h

private theorem atZero (x : Nat) : orbit x 0=x := rfl
attribute [local irreducible] TerrasClock.orbit
private theorem veto3 (i k : Nat) (full : i%65536=51349)
    (src : 9*k+3=8*i)
    (pair : orbit (Y k) 19=46268+59049*(i/65536)) : False := by
    have red : k%524288=511677 := by
      clear pair
      have e : k+524288*(4*k)=511677+524288*(233017*(i/65536)+182572) := by omega
      have g := congrArg (fun n : Nat => n%524288) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨511677,524288⟩) 19 ⟨57629,59049⟩ 0 (by decide +kernel) (k/524288)
    rw [yp_at,atZero] at H
    change orbit (Y (511677+524288*(k/524288))) 19=57629+59049*(k/524288) at H
    rw [show 511677+524288*(k/524288)=k by factsGG149 red; omega] at H
    change orbit (Y k) 19=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%59049) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 46268,Nat.mul_mod 59049] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto4 (i k : Nat) (full : i%65536=51349)
    (src : 27*k+15=16*i)
    (pair : orbit (Y k) 20=46268+59049*(i/65536)) : False := by
    have red : k%1048576=690643 := by
      clear pair
      have e : k+1048576*(20*k)=690643+1048576*(776723*(i/65536)+608569) := by omega
      have g := congrArg (fun n : Nat => n%1048576) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨690643,1048576⟩) 20 ⟨350041,531441⟩ 0 (by decide +kernel) (k/1048576)
    rw [yp_at,atZero] at H
    change orbit (Y (690643+1048576*(k/1048576))) 20=350041+531441*(k/1048576) at H
    rw [show 690643+1048576*(k/1048576)=k by factsGG149 red; omega] at H
    change orbit (Y k) 20=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%59049) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 46268,Nat.mul_mod 59049] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto5 (i k : Nat) (full : i%65536=51349)
    (src : 81*k+57=32*i)
    (pair : orbit (Y k) 21=46268+59049*(i/65536)) : False := by
    have red : k%2097152=1159479 := by
      clear pair
      have e : k+2097152*(64*k)=1159479+2097152*(1657009*(i/65536)+1298260) := by omega
      have g := congrArg (fun n : Nat => n%2097152) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨1159479,2097152⟩) 21 ⟨71399411,129140163⟩ 0 (by decide +kernel) (k/2097152)
    rw [yp_at,atZero] at H
    change orbit (Y (1159479+2097152*(k/2097152))) 21=71399411+129140163*(k/2097152) at H
    rw [show 1159479+2097152*(k/2097152)=k by factsGG149 red; omega] at H
    change orbit (Y k) 21=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%59049) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 46268,Nat.mul_mod 59049] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

theorem noCut (i : Nat) (full : i%65536=51349) (tri : i%3≠2) :
    ¬ R370OddTernaryInverseActive.Cut i := by
  rintro ⟨p,⟨g,_,mx,my⟩,v,hv⟩
  have ph : i%16=5 := by omega
  let k := (NexoOddTernaryInverseRouter.K p).at v
  let D := (O p).d
  let l := 4+p.m
  let z := k%2^l
  let w := k/2^l
  let t := i/16
  have ht : i=5+16*t := by unfold t; omega
  have hk : k=z+2^l*w := (Nat.mod_add_div k _).symm
  have pos : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have src : 3^p.q*k+p.c=2^p.m*i := by rw [hv]; exact NexoOddTernaryNoCut.sourceEq p v g
  let b := 3^p.q*16
  have iv : (O p).at (v+b)=5+16*(t+3^p.q*D) := by
    change (O p).a+D*(v+b)=_
    rw [Nat.mul_add,← Nat.add_assoc,show (O p).a+D*v=i from hv.symm,ht,Nat.mul_add,←Nat.add_assoc]
    unfold b
    congr 1
    ac_rfl
  have kv : (NexoOddTernaryInverseRouter.K p).at (v+b)=z+2^l*(w+D) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3^p.q by exact Nat.pow_pos (by decide))
    refine Nat.add_right_cancel (m:=p.c) ?_
    rw [NexoOddTernaryNoCut.sourceEq p (v+b) g,iv,Nat.mul_add 16,←Nat.add_assoc,←ht,
        Nat.mul_add (2^l),←Nat.add_assoc,←hk,Nat.mul_add (3^p.q),Nat.add_right_comm,src,
        Nat.mul_add (2^p.m),show 2^l=16*2^p.m by unfold l; rw [Nat.pow_add]]
    congr 1
    ac_rfl
  obtain ⟨_,_,_,_,_,hq,hq',hm,hm',rat,_,hc',hco,_,_,hy⟩ := g
  let y := orbit (3*z+2) l
  let e := 3^(oddCount (3*z+2) l)*3
  have high (u : Nat) : orbit (X (z+2^l*u)) l=y+e*u := by
    rw [show X (z+2^l*u)=3*z+2+2^l*(3*u) by unfold X; ring,
        (R370Cut149.liftOrbit l (3*z+2) (3*u)).2]
    unfold e y
    rw [Nat.mul_assoc]
  have h := meet_sound _ _ _ _ mx v
  have h' := meet_sound _ _ _ _ mx (v+b)
  rw [xp_at,xp_at,←hv,ht,low] at h
  change 10+27*t=orbit (X k) l at h
  rw [hk,high] at h
  rw [xp_at,xp_at,iv,kv,low,high,Nat.mul_add,Nat.mul_add e,←Nat.add_assoc,←Nat.add_assoc,h] at h'
  have sl : 27*3^p.q=e := Nat.eq_of_mul_eq_mul_right pos (by rw [Nat.mul_assoc]; exact Nat.add_left_cancel h')
  rw [←sl,Nat.mul_assoc] at h
  have yt : y%27=10 := by omega
  have tt : t=y/27+3^p.q*w := by omega
  have cp : 2^p.m*(5+16*(y/27))-3^p.q*z=p.c := by
    rw [hk,ht,tt,Nat.mul_add 16,←Nat.add_assoc,Nat.mul_add (2^p.m),Nat.mul_add (3^p.q),
        show 3^p.q*(2^l*w)=2^p.m*(16*(3^p.q*w)) by unfold l; rw [Nat.pow_add]; ring] at src
    omega
  have chk := checked p.m z hm hm' (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  unfold check at chk
  dsimp only at chk
  rw [if_pos yt] at chk
  have test := List.all_eq_true.mp chk p.q (List.mem_range.mpr (by omega))
  rw [cp] at test
  have alt := of_decide_eq_true test hq rat hc' hco
  have pair : orbit (Y k) (16+p.m)=orbit (Y i) 16 := by
    have H := meet_sound _ _ _ _ my v
    rw [yp_at,yp_at,←hv] at H
    rw [show 16+p.m=p.y+p.m+(16-p.y) by omega]
    have H' := congrArg (fun x => orbit x (16-p.y)) H
    dsimp only at H'
    rw [←orbit_add,←orbit_add,show p.y+(16-p.y)=16 by omega] at H'
    exact H'
  have yi : orbit (Y i) 16 = 46268+59049*(i/65536) := by
    have H := meet_sound (yp ⟨51349,65536⟩) 16 ⟨46268,59049⟩ 0 (by decide +kernel) (i/65536)
    rw [yp_at,atZero] at H
    change orbit (Y (51349+65536*(i/65536))) 16=_ at H
    rw [show 51349+65536*(i/65536)=i by factsGG149 full; omega] at H
    exact H
  rw [yi] at pair
  factsGG149 alt src pair tri full hm hm' hq;
  rcases alt with bad|⟨em,eq,ec⟩|⟨em,eq,ec⟩|⟨em,eq,ec⟩
  · have H := congrArg (fun x : Nat => x%3) src
    dsimp only at H
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd ((show 3 ∣ 3^p.q by rw [show p.q=p.q-1+1 by omega,Nat.pow_succ]; exact Nat.dvd_mul_left _ _)) _),
      Nat.zero_add,Nat.mod_mod,bad,Nat.mul_mod,Nat.mul_mod (2^p.m) i] at H
    have e : 2^p.m%3=1 ∨ 2^p.m%3=2 := by
      have casesM : p.m=1 ∨ p.m=2 ∨ p.m=3 ∨ p.m=4 ∨ p.m=5 := by omega
      rcases casesM with e|e|e|e|e <;> rw [e] <;> decide
    factsGG149 H tri e; rcases e with e|e <;> rw [e] at H <;> omega
  · rw [em,eq,ec] at src
    rw [em] at pair
    exact veto3 i k full src pair
  · rw [em,eq,ec] at src
    rw [em] at pair
    exact veto4 i k full src pair
  · rw [em,eq,ec] at src
    rw [em] at pair
    exact veto5 i k full src pair
end GGOdd149
namespace GGMid149
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoTernaryMidHeightRouter TerrasClock
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
private theorem atZero (x : Nat) : orbit x 0=x := rfl
attribute [local irreducible] TerrasClock.orbit
private theorem veto7 (i k : Nat) (ph : i%1048576=772245)
    (E : 6561*(k+1)=128*(4*i+3))
    (pair : orbit (Y k) 27=1565567+2125764*(i/1048576)) : False := by
    have red : k%134217728=112491391 := by
      clear pair
      have e : k+134217728*(5914*k)=112491391+134217728*(483928452*(i/1048576)+356393326) := by 
        have hi : i=772245+1048576*(i/1048576) := by rw [←ph,Nat.mod_add_div]
        refine Nat.add_right_cancel (m:=793763643393) ?_
        calc
          _ = 120982113*(6561*(k+1)) := by ring
          _ = 120982113*(128*(4*(772245+1048576*(i/1048576))+3)) := by rw [E,←hi]
          _ = _ := by ring
      have g := congrArg (fun n : Nat => n%134217728) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨112491391,134217728⟩) 27 ⟨36078584,43046721⟩ 0 (by decide +kernel) (k/134217728)
    rw [yp_at,atZero] at H
    change orbit (Y (112491391+134217728*(k/134217728))) 27=36078584+43046721*(k/134217728) at H
    rw [show 112491391+134217728*(k/134217728)=k by factsGG149 red; omega] at H
    change orbit (Y k) 27=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%27) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 1565567,Nat.mul_mod 2125764] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto8 (i k : Nat) (ph : i%1048576=772245)
    (E : 19683*(k+1)=256*(4*i+3))
    (pair : orbit (Y k) 28=1565567+2125764*(i/1048576)) : False := by
    have red : k%268435456=253951231 := by
      clear pair
      have e : k+268435456*(2957*k)=253951231+268435456*(161309484*(i/1048576)+118796789) := by 
        have hi : i=772245+1048576*(i/1048576) := by rw [←ph,Nat.mod_add_div]
        refine Nat.add_right_cancel (m:=793763643393) ?_
        calc
          _ = 40327371*(19683*(k+1)) := by ring
          _ = 40327371*(256*(4*(772245+1048576*(i/1048576))+3)) := by rw [E,←hi]
          _ = _ := by ring
      have g := congrArg (fun n : Nat => n%268435456) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨253951231,268435456⟩) 28 ⟨3298644719,3486784401⟩ 0 (by decide +kernel) (k/268435456)
    rw [yp_at,atZero] at H
    change orbit (Y (253951231+268435456*(k/268435456))) 28=3298644719+3486784401*(k/268435456) at H
    rw [show 253951231+268435456*(k/268435456)=k by factsGG149 red; omega] at H
    change orbit (Y k) 28=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%27) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 1565567,Nat.mul_mod 2125764] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto9 (i k : Nat) (ph : i%1048576=772245)
    (E : 59049*(k+1)=512*(4*i+3))
    (pair : orbit (Y k) 29=1565567+2125764*(i/1048576)) : False := by
    have red : k%536870912=348257791 := by
      clear pair
      have e : k+536870912*(31003*k)=348257791+536870912*(1127511652*(i/1048576)+830348560) := by 
        have hi : i=772245+1048576*(i/1048576) := by rw [←ph,Nat.mod_add_div]
        refine Nat.add_right_cancel (m:=16644608884737) ?_
        calc
          _ = 281877913*(59049*(k+1)) := by ring
          _ = 281877913*(512*(4*(772245+1048576*(i/1048576))+3)) := by rw [E,←hi]
          _ = _ := by ring
      have g := congrArg (fun n : Nat => n%536870912) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨348257791,536870912⟩) 29 ⟨251312189,387420489⟩ 0 (by decide +kernel) (k/536870912)
    rw [yp_at,atZero] at H
    change orbit (Y (348257791+536870912*(k/536870912))) 29=251312189+387420489*(k/536870912) at H
    rw [show 348257791+536870912*(k/536870912)=k by factsGG149 red; omega] at H
    change orbit (Y k) 29=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%27) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 1565567,Nat.mul_mod 2125764] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto10 (i k : Nat) (ph : i%1048576=772245)
    (E : 177147*(k+1)=1024*(4*i+3))
    (pair : orbit (Y k) 30=1565567+2125764*(i/1048576)) : False := by
    have red : k%1073741824=947999743 := by
      clear pair
      have e : k+1073741824*(45026*k)=947999743+1073741824*(1091665100*(i/1048576)+803934593) := by 
        have hi : i=772245+1048576*(i/1048576) := by rw [←ph,Nat.mod_add_div]
        refine Nat.add_right_cancel (m:=48346299367425) ?_
        calc
          _ = 272916275*(177147*(k+1)) := by ring
          _ = 272916275*(1024*(4*(772245+1048576*(i/1048576))+3)) := by rw [E,←hi]
          _ = _ := by ring
      have g := congrArg (fun n : Nat => n%1073741824) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨947999743,1073741824⟩) 30 ⟨83118406517,94143178827⟩ 0 (by decide +kernel) (k/1073741824)
    rw [yp_at,atZero] at H
    change orbit (Y (947999743+1073741824*(k/1073741824))) 30=83118406517+94143178827*(k/1073741824) at H
    rw [show 947999743+1073741824*(k/1073741824)=k by factsGG149 red; omega] at H
    change orbit (Y k) 30=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%27) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 1565567,Nat.mul_mod 2125764] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto11 (i k : Nat) (ph : i%1048576=772245)
    (E : 531441*(k+1)=2048*(4*i+3))
    (pair : orbit (Y k) 31=1565567+2125764*(i/1048576)) : False := by
    have red : k%2147483648=1347827711 := by
      clear pair
      have e : k+2147483648*(376807*k)=1347827711+2147483648*(6090511428*(i/1048576)+4485107855) := by 
        have hi : i=772245+1048576*(i/1048576) := by rw [←ph,Nat.mod_add_div]
        refine Nat.add_right_cancel (m:=809186870951937) ?_
        calc
          _ = 1522627857*(531441*(k+1)) := by ring
          _ = 1522627857*(2048*(4*(772245+1048576*(i/1048576))+3)) := by rw [E,←hi]
          _ = _ := by ring
      have g := congrArg (fun n : Nat => n%2147483648) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨1347827711,2147483648⟩) 31 ⟨59087195135,94143178827⟩ 0 (by decide +kernel) (k/2147483648)
    rw [yp_at,atZero] at H
    change orbit (Y (1347827711+2147483648*(k/2147483648))) 31=59087195135+94143178827*(k/2147483648) at H
    rw [show 1347827711+2147483648*(k/2147483648)=k by factsGG149 red; omega] at H
    change orbit (Y k) 31=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%27) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 1565567,Nat.mul_mod 2125764] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

private theorem veto12 (i k : Nat) (ph : i%1048576=772245)
    (E : 1594323*(k+1)=4096*(4*i+3))
    (pair : orbit (Y k) 32=1565567+2125764*(i/1048576)) : False := by
    have red : k%4294967296=898551807 := by
      clear pair
      have e : k+4294967296*(985565*k)=898551807+4294967296*(10620105068*(i/1048576)+7820413173) := by 
        have hi : i=772245+1048576*(i/1048576) := by rw [←ph,Nat.mod_add_div]
        refine Nat.add_right_cancel (m:=4232969443082241) ?_
        calc
          _ = 2655026267*(1594323*(k+1)) := by ring
          _ = 2655026267*(4096*(4*(772245+1048576*(i/1048576))+3)) := by rw [E,←hi]
          _ = _ := by ring
      have g := congrArg (fun n : Nat => n%4294967296) e
      dsimp only at g
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    have H := meet_sound (yp ⟨898551807,4294967296⟩) 32 ⟨59087195135,282429536481⟩ 0 (by decide +kernel) (k/4294967296)
    rw [yp_at,atZero] at H
    change orbit (Y (898551807+4294967296*(k/4294967296))) 32=59087195135+282429536481*(k/4294967296) at H
    rw [show 898551807+4294967296*(k/4294967296)=k by factsGG149 red; omega] at H
    change orbit (Y k) 32=_ at pair
    rw [H] at pair
    have contra := congrArg (fun x : Nat => x%27) pair
    dsimp only at contra
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod 1565567,Nat.mul_mod 2125764] at contra
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at contra; contradiction

theorem noCut (i : Nat) (ph : i%1048576=772245) : ¬R370MidHeightRouterActive.Cut i := by
  rintro ⟨p,g,v,eq⟩
  let k := (NexoTernaryMidHeightRouter.K p).at v
  obtain ⟨lo,hi,hu,_,_,_,tr,_,_,_,hy,_,_,my⟩ := g
  have E : 3^(p.r+1)*(k+1)=2^p.r*(4*i+3) := by
    have H : (3^(p.r+1)*(p.u+216*p.a))%8=7 := by
      rw [Nat.mul_add,show 3^(p.r+1)*(216*p.a)=8*(3^(p.r+1)*27*p.a) by ring,Nat.add_mul_mod_self_left]
      omega
    let B := 3^(p.r+1)*(p.u+216*p.a)
    have hB : 4*((B-3)/4)+3=B := by unfold B; omega
    have pos : 0<2^p.r*(p.u+216*p.a) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [eq]
    change 3^(p.r+1)*((2^p.r*(p.u+216*p.a)-1+216*2^p.r*2^p.b*v)+1)=
      2^p.r*(4*((B-3)/4+54*3^(p.r+1)*2^p.b*v)+3)
    rw [Nat.add_right_comm _ _ 1,Nat.sub_add_cancel pos,Nat.mul_add 4,Nat.add_right_comm _ _ 3,hB]
    unfold B
    ring
  have pair : orbit (Y k) (20+p.r)=orbit (Y i) 18 := by
    have H := meet_sound _ _ _ _ my v
    rw [yp_at,yp_at,←eq] at H
    have H' := congrArg (fun x => orbit x (18-p.y)) H
    dsimp only at H'
    rw [←orbit_add,←orbit_add,show p.y+(18-p.y)=18 by omega,
      show p.y+p.r+2+(18-p.y)=20+p.r by omega] at H'
    exact H'
  have yi := meet_sound (yp ⟨772245,1048576⟩) 18 ⟨1565567,2125764⟩ 0 (by decide +kernel) (i/1048576)
  rw [yp_at,atZero] at yi
  change orbit (Y (772245+1048576*(i/1048576))) 18=1565567+2125764*(i/1048576) at yi
  rw [show 772245+1048576*(i/1048576)=i by factsGG149 ph; omega] at yi
  rw [yi] at pair
  factsGG149 lo hi pair E ph;
  have casesR : p.r=7 ∨ p.r=8 ∨ p.r=9 ∨ p.r=10 ∨ p.r=11 ∨ p.r=12 := by omega
  rcases casesR with r|r|r|r|r|r
  · rw [r] at E pair
    exact veto7 i k ph E pair
  · rw [r] at E pair
    exact veto8 i k ph E pair
  · rw [r] at E pair
    exact veto9 i k ph E pair
  · rw [r] at E pair
    exact veto10 i k ph E pair
  · rw [r] at E pair
    exact veto11 i k ph E pair
  · rw [r] at E pair
    exact veto12 i k ph E pair
end GGMid149
namespace GG149
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open R370Y58Height (aPhase jPhase)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048
def family : Prog := ⟨42919486151991342425089315681404886465712447142795866242592440048252097046477822104455936440683308857478669346261141,2^385⟩
def I (t : Nat) := family.at t
def terminal : Prog := ⟨15116646187216059382382566040566613622201385340987634009379403202892487694555902275266766101420075242450618826303806410510484578674850772927014197741178981242831203674794028929536,3^374⟩
def U (t : Nat) := 914779+1679616*t
theorem physical (t : Nat) :
    orbit (X (I t)) 385=terminal.at t ∧ orbit (Y (I t)) 385=terminal.at t := by
  constructor
  · simpa only [xp_at,I] using meet_sound (xp family) 385 terminal 0 (by decide +kernel) t
  · simpa only [yp_at,I] using meet_sound (yp family) 385 terminal 0 (by decide +kernel) t

theorem transfer (t : Nat) : Transfer (I t) := by
  intro hx
  have E := (converges_shift (X (I t)) 385).mpr hx
  rw [(physical t).1, ←(physical t).2] at E
  exact (converges_shift (Y (I t)) 385).mp E

private theorem powOdd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem uniquePower (h k a b : Nat) (eq : 2^h*3^a=2^k*3^b) : h=k := by
  induction h generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      have u := powOdd a
      rw [eq,Nat.mul_mod_right] at u; contradiction
  | succ h ih =>
    cases k with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      have u := powOdd b
      rw [←eq,Nat.mul_mod_right] at u; contradiction
    | succ k =>
      rw [Nat.pow_succ',Nat.pow_succ' (n:=k),Nat.mul_assoc,Nat.mul_assoc 2 (2^k)] at eq
      exact congrArg Nat.succ (ih k (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq))

private theorem startX (t : Nat) :
    orbit (X (I t)) 15+1=2^362*3^3*U t := by
  have H := meet_sound (xp family) 15 ⟨232026923015344553728555206451838117149095546692042825844620452185904365096814170908754143452689395574211848104312831,426022167460491504456640326942147262861844517367257231499452901103632621744105002940686219742071420350462141638115328⟩ 0 (by decide +kernel) t
  rw [xp_at] at H
  change orbit (X (I t)) 15=232026923015344553728555206451838117149095546692042825844620452185904365096814170908754143452689395574211848104312831+426022167460491504456640326942147262861844517367257231499452901103632621744105002940686219742071420350462141638115328*t at H
  rw [H]
  unfold U
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

private theorem startY (t : Nat) :
    orbit (Y (I t)) 15+1=2^362*3^1*U t := by
  have H := meet_sound (yp family) 15 ⟨25780769223927172636506134050204235238788394076893647316068939131767151677423796767639349272521043952690205344923647,47335796384499056050737814104683029206871613040806359055494766789292513527122778104520691082452380038940237959790592⟩ 0 (by decide +kernel) t
  rw [yp_at] at H
  change orbit (Y (I t)) 15=25780769223927172636506134050204235238788394076893647316068939131767151677423796767639349272521043952690205344923647+47335796384499056050737814104683029206871613040806359055494766789292513527122778104520691082452380038940237959790592*t at H
  rw [H]
  unfold U
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

private theorem run (x a : Nat) (ha : orbit x 15+1=2^362*a) (r : Nat) (hr : r≤360) :
    orbit x (15+r)+1=2^(362-r)*3^r*a := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have H := ih (by omega)
    rw [show 362-r=362-(r+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2] at H
    rw [←Nat.mul_assoc (2^(362-(r+1))) (3^r) a] at H
    have e : orbit x (15+r)%2=1 := by omega
    rw [show 15+(r+1)=15+r+1 by omega,orbit,TerrasClock.shortcut,if_pos e,Nat.pow_succ 3,
      ←Nat.mul_assoc, Nat.mul_right_comm _ 3 a]
    omega

theorem noEarly (t : Nat) : ¬R370Async360.Meet 360 (I t) := by
  rintro ⟨r,s,hr,hs,eq⟩
  have hx := run (X (I t)) (3^3*U t) (by rw [←Nat.mul_assoc]; exact startX t) r hr
  have hy := run (Y (I t)) (3^1*U t) (by rw [←Nat.mul_assoc]; exact startY t) s hs
  rw [Nat.add_comm 15,orbit_add,eq,←orbit_add,Nat.add_comm s,hy] at hx
  simp only [←Nat.mul_assoc] at hx
  have h := Nat.eq_of_mul_eq_mul_right (show 0<U t by unfold U; omega) hx
  rw [Nat.mul_assoc,Nat.mul_assoc (2^(362-r)),←Nat.pow_add,←Nat.pow_add] at h
  have hs' := uniquePower _ _ _ _ h
  obtain rfl : r=s := by omega
  have L := Nat.eq_of_mul_eq_mul_left (show 0<2^(362-r) from Nat.pow_pos (by decide)) h
  rw [Nat.pow_add,Nat.pow_add] at L
  have : 0<3^r := Nat.pow_pos (by decide)
  omega

theorem outsideBase (j : Nat) (phase : j%2048=149 ∨ j%2048=149)
    (trit : j%3≠2 ∧ j%54≠9 ∧ j%65536=51349)
    (full : j%1048576=772245)
    (odd : ¬R370OddTernaryInverseActive.Cut j)
    (res : ¬R370ReserveShiftedSeedActive.Cut j) : LiveNow j ∧ ¬R370Direct64SwapDelta.Updated j := by
  have mid := GGMid149.noCut j full
  have noA : j%2048≠1021 := by rcases phase with hp|hp <;> rw [hp] <;> decide
  have noJ : j%2048≠1925 := by rcases phase with hp|hp <;> rw [hp] <;> decide
  obtain ⟨live,old⟩ := GGHistory149.freshScale2 phase trit
  refine ⟨live,?_⟩
  rintro ((((((((o|o1)|o2)|o3)|⟨u,eu⟩)|⟨v,ev⟩)|⟨x,ex⟩)|cyl)|⟨k,hk,h⟩)
  · exact old o
  · exact odd o1
  · exact mid o2
  · exact res o3
  · change j=R370Y58Height.a.at (4*R370Y58AP62.r u) at eu
    apply noA
    rw [eu,aPhase]
  · change j=R370Y58Height.a.at (4*R370Y58ReverseM5.r v) at ev
    apply noA
    rw [ev,aPhase]
  · change j=R370Y58Height.j.at (4*R370Y58ReverseM5.r x) at ex
    apply noJ
    rw [ex,jPhase]
  · change j%2^64=12912848999676903301 at cyl
    have H := congrArg (fun n : Nat => n%2048) cyl
    change (j%2^64)%2048=12912848999676903301%2048 at H
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64)] at H
    exact noJ H
  · have H := congrArg (fun n : Nat => n%2048) (R370Direct64Tower.onSwap hk h)
    change (j%2^64)%2048=3689476962822127493%2048 at H
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64)] at H
    exact noJ H

theorem outsideParent (j : Nat) (phase : j%2048=149 ∨ j%2048=149)
    (trit : j%3≠2 ∧ j%54≠9 ∧ j%65536=51349) (full : j%1048576=772245)
    (odd : ¬R370OddTernaryInverseActive.Cut j)
    (res : ¬R370ReserveShiftedSeedActive.Cut j)
    (off : ¬R370O2Short232.Cut j) : LiveNow j ∧ ¬R370O2Short232.Updated j := by
  obtain ⟨live,base⟩ := outsideBase j phase trit full odd res
  refine ⟨live,?_⟩
  rintro ((old|tower)|hit)
  · exact base old
  · have H := R370O2Short232.towerPhase j tower
    rw [H] at phase
    exact (by decide : ¬(1925=149 ∨ 1925=149)) phase
  · exact off hit


theorem trit (t : Nat) : (I t%3≠2 ↔ t%3=1 ∨ t%3=2) := by
  unfold I family Prog.at
  rw [Nat.add_mod,Nat.mul_mod]
  change ((2+2*(t%3)%3)%3≠2 ↔ _)
  omega

theorem historic (t : Nat) : I t%54=9 ↔ t%27=11 := by
  have hh : I t%54=(5+20*(t%54)%54)%54 := by
    unfold I family Prog.at
    rw [Nat.add_mod,Nat.mul_mod]
    rfl
  have ok : (List.range 54).all (fun n => decide ((5+20*n%54)%54=9 ↔ n%27=11))=true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp ok (t%54) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 54)] at h
  rw [hh]
  exact h

theorem live54 {i : Nat} (h : LiveNow i) : i%54≠9 := by
  have H : P53Local521.Live i := h.1.1.1.1
  have N := (P53Local521.liveSpec i).mp H
  have P : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := N.1.1.1.1
  unfold CollatzResidualBase0Rank0A11Favorable.PriorAdmitted at P
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, no1,no63,no117⟩ := P
  intro hi
  apply no117
  by_cases e : i%162=9
  · exact (no1 (i/162) (by unfold Base0Lift1Direct.a1; omega)).elim
  by_cases f : i%162=63
  · exact (no63 ⟨i/162,by unfold CollatzResidualBase0Rank0Phase63.a; omega⟩).elim
  exact ⟨i/162,by unfold CollatzResidualBase0Rank0Phase117.a; omega⟩

def Domain (t : Nat) := (t%3=1 ∨ t%3=2) ∧ t%27≠11

theorem residues (t : Nat) (ht : Domain t) :
    I t%2048=149 ∧ (I t%3≠2 ∧ I t%54≠9 ∧ I t%65536=51349) ∧ I t%1048576=772245 := by
  have h : I t%1048576=772245 := by
    unfold I family Prog.at
    rw [Nat.add_mod,Nat.mul_mod]
    simp only [Nat.reducePow,Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
  exact ⟨by omega,⟨(trit t).mpr ht.1,fun e => ht.2 ((historic t).mp e),by omega⟩,h⟩

theorem fresh149 (t : Nat) (ht : Domain t) :
    LiveNow (I t) ∧ ¬R370Cut149.Updated (I t) := by
  obtain ⟨ph,tr,mod⟩ := residues t ht
  have odd := GGOdd149.noCut (I t) tr.2.2 tr.1
  have res : ¬R370ReserveShiftedSeedActive.Cut (I t) :=
    fun cut => noEarly t ⟨155,155,by decide,by decide,O2Reserve232.cut_meets _ cut⟩
  have off : ¬R370O2Short232.Cut (I t) := by
    rintro ⟨v,e⟩
    rw [e,(R370O2Row232.residues v).1] at ph
    contradiction
  obtain ⟨live,old⟩ := outsideParent (I t) (.inl ph) tr mod odd res off
  have other (v : Nat) : I t ≠ K2LocalHistory.J v := by
    intro e
    rw [e] at ph
    unfold K2LocalHistory.J at ph
    omega
  refine ⟨live,?_⟩
  rintro ((((h|⟨v,e⟩)|⟨v,e⟩)|⟨v,e⟩)|⟨v,e,_⟩)
  · exact old h
  · rw [e,(R370O2Bits86.residues v).1] at ph
    contradiction
  · rw [e,(R370O2Band85.residues v).1] at ph
    contradiction
  · exact other _ (e.trans (R370Direct142.form v))
  · exact other _ e

theorem fresh (t : Nat) (ht : Domain t) :
    LiveNow (I t) ∧ ¬K2Live438.Updated (I t) := by
  have base := (R370Async360.residual_iff _).mpr
    ⟨(R370GlobalSync160.residual_iff _).mpr
      ⟨fresh149 t ht,fun eq => noEarly t ⟨160,160,by decide,by decide,eq⟩⟩,noEarly t⟩
  have other (v : Nat) : I t ≠ K2Delayed.I v := by
    intro e
    have ph := (residues t ht).1
    rw [e] at ph
    unfold K2Delayed.I K2Delayed.A K2Delayed.D at ph
    omega
  refine ⟨base.1,?_⟩
  rintro ((old|⟨_,_,v,_,e,_⟩)|⟨v,e⟩)
  · exact base.2 old
  · exact other _ e
  · exact other _ e

theorem fresh_iff (t : Nat) :
    (LiveNow (I t) ∧ ¬K2Live438.Updated (I t)) ↔ Domain t := by
  refine ⟨?_,fresh t⟩
  intro h
  exact ⟨(trit t).mp (ShadowOrientedGetAdmissionWallV2.liveNecessary h.1).2.1,
    fun e => live54 h.1 ((historic t).mpr e)⟩

theorem progression (n : Nat) :
    LiveNow (I (1+3*n)) ∧ ¬K2Live438.Updated (I (1+3*n)) ∧ Transfer (I (1+3*n)) := by
  have h := fresh (1+3*n) (by unfold Domain; omega)
  exact ⟨h.1,h.2,transfer _⟩
end GG149
