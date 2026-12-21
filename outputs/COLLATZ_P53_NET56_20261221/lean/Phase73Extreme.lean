import CollatzResidualBase0Rank0P53Phase829
import P53FlexAffine
namespace Phase73Extreme
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
open R107Adaptive (rows523)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def PatchRows : List Four.Row := [
  ⟨73,16384,1777,393216⟩,
  ⟨73,16384,14221,3145728⟩,
  ⟨73,16384,95997,21233664⟩,
  ⟨73,16384,42631,9437184⟩,
  ⟨73,16384,10653,2359296⟩,
  ⟨73,16384,1771,393216⟩,
  ⟨73,16384,21261,4718592⟩,
  ⟨73,16384,21255,4718592⟩,
  ⟨2121,4096,114661,221184⟩,
  ⟨2121,4096,14331,27648⟩,
  ⟨2121,4096,203749,393216⟩,
  ⟨2121,4096,5371,10368⟩,
  ⟨2121,4096,85945,165888⟩,
  ⟨2121,4096,3259435,6291456⟩,
  ⟨2121,4096,4889145,9437184⟩,
  ⟨2121,4096,1222267,2359296⟩,
  ⟨2121,4096,407419,786432⟩,
  ⟨2121,4096,1629625,3145728⟩,
  ⟨2121,4096,2749881,5308416⟩,
  ⟨2121,4096,4124821,7962624⟩,
  ⟨2121,4096,458311,884736⟩,
  ⟨4169,8192,781,1536⟩,
  ⟨4169,8192,2702041,5308416⟩,
  ⟨4169,8192,12159187,23887872⟩,
  ⟨4169,8192,1139923,2239488⟩,
  ⟨4169,8192,1200903,2359296⟩,
  ⟨8265,16384,198385,393216⟩,
  ⟨8265,16384,1587085,3145728⟩,
  ⟨8265,16384,14283771,28311552⟩,
  ⟨8265,16384,3174169,6291456⟩,
  ⟨8265,16384,4761223,9437184⟩,
  ⟨8265,16384,1190301,2359296⟩,
  ⟨8265,16384,1587067,3145728⟩,
  ⟨8265,16384,148785,294912⟩,
  ⟨8265,16384,7141713,14155776⟩,
  ⟨8265,16384,16068855,31850496⟩,
  ⟨8265,16384,892711,1769472⟩]
def RedirectRows : List Four.Row := [
  ⟨1,6144,1777,4718592⟩,
  ⟨1,6144,14221,37748736⟩,
  ⟨1,6144,95997,254803968⟩,
  ⟨1,6144,42631,113246208⟩,
  ⟨1,6144,10653,28311552⟩,
  ⟨1,6144,1771,4718592⟩,
  ⟨1,6144,21261,56623104⟩,
  ⟨1,6144,21255,56623104⟩]
def Candidate : List Four.Row := ((rows523.take 250 ++ (rows523.drop 251).take 271) ++ PatchRows) ++ RedirectRows

theorem incoming_exact :
    rows523.all (fun e => decide ((e.a=1 ∧ e.d=6144 ∧ e.b=73 ∧ e.s=196608) ∨ e.b%Nat.gcd e.s 2048 ≠ 73%Nat.gcd e.s 2048)) = true := by decide +kernel
theorem patched_count : Candidate.length = 566 := by decide +kernel
theorem patched_down : Candidate.all (AutoRank.check weights522) = true := by decide +kernel
theorem no_target73 : Candidate.all (fun e => decide (e.b%Nat.gcd e.s 2048 ≠ 73%Nat.gcd e.s 2048)) = true := by decide +kernel
theorem acyclic (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge Candidate) i i := AutoRank.noCycle patched_down i

def Extra (i : Nat) : Prop := i%2048≠73
def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → Extra j → Transfer j

private theorem s0l0 (t : Nat) : Path (X (73+16384*t)) 14 (91+19683*t) 8 40963 "OEEOOEEOOOOEOE" := by
  have book : Path 221 14 91 8 40963 "OEEOOEEOOOOEOE" := by unfold Path; decide +kernel
  rw [show X (73+16384*t)=221+49152*t by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

private theorem s0r0 (t : Nat) : Path (X (1777+393216*t)) 17 (91+19683*t) 7 264281 "OEEEEEEOEEOOOOEOE" := by
  have book : Path 5333 17 91 7 264281 "OEEEEEEOEEOOOOEOE" := by unfold Path; decide +kernel
  rw [show X (1777+393216*t)=5333+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s0l1 (t : Nat) : Path (Y (1777+393216*t)) 17 (583861+129140163*t) 13 1919315 "OOOOOOOEEOOOEOOOE" := by
  have book : Path 47999 17 583861 13 1919315 "OOOOOOOEEOOOEOOOE" := by unfold Path; decide +kernel
  rw [show Y (1777+393216*t)=47999+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s0r1 (t : Nat) : Path (X (14221+3145728*t)) 20 (583861+129140163*t) 15 26514781 "OEOOOOOOOOEEOOOEOOOE" := by
  have book : Path 42665 20 583861 15 26514781 "OEOOOOOOOOEEOOOEOOOE" := by unfold Path; decide +kernel
  rw [show X (14221+3145728*t)=42665+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s0l2 (t : Nat) : Path (Y (14221+3145728*t)) 20 (64874+14348907*t) 11 3174335 "OOEEOEOOEOEEEOOEOOEO" := by
  have book : Path 383987 20 64874 11 3174335 "OOEEOEOOEOEEEOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (14221+3145728*t)=383987+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s0r2 (t : Nat) : Path (X (95997+21233664*t)) 18 (64874+14348907*t) 10 631199 "OEOOEOOEEOEEOEOOEO" := by
  have book : Path 287993 18 64874 10 631199 "OEOOEOOEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (95997+21233664*t)=287993+63700992*t by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s0l3 (t : Nat) : Path (Y (95997+21233664*t)) 18 (7208+1594323*t) 6 10421 "OOEEEOOOEEEEEOEEEE" := by
  have book : Path 2591939 18 7208 6 10421 "OOEEEOOOEEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (95997+21233664*t)=2591939+573308928*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem s0r3 (t : Nat) : Path (X (42631+9437184*t)) 20 (7208+1594323*t) 10 6063953 "OOOEEEEEOEOEEEOEOOOO" := by
  have book : Path 127895 20 7208 10 6063953 "OOOEEEEEOEOEEEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (42631+9437184*t)=127895+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s0l4 (t : Nat) : Path (Y (42631+9437184*t)) 20 (2402+531441*t) 7 1317893 "OEOEEOOOEEEEEEEEEEOO" := by
  have book : Path 1151057 20 2402 7 1317893 "OEOEEOOOEEEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (42631+9437184*t)=1151057+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s0r4 (t : Nat) : Path (X (10653+2359296*t)) 18 (2402+531441*t) 9 581525 "OEOOEEEEOOEOEOEEOO" := by
  have book : Path 31961 18 2402 9 581525 "OEOOEEEEOOEOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (10653+2359296*t)=31961+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s0l5 (t : Nat) : Path (Y (10653+2359296*t)) 18 (800+177147*t) 6 17621 "OOEEEEOOEEEOEOEEEE" := by
  have book : Path 287651 18 800 6 17621 "OOEEEEOOEEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (10653+2359296*t)=287651+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s0r5 (t : Nat) : Path (X (1771+393216*t)) 17 (800+177147*t) 9 242455 "OOEEEOOOEEEOOOEEO" := by
  have book : Path 5315 17 800 9 242455 "OOEEEOOOEEEOOOEEO" := by unfold Path; decide +kernel
  rw [show X (1771+393216*t)=5315+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s0l6 (t : Nat) : Path (Y (1771+393216*t)) 17 (2395+531441*t) 8 58883 "OEEOOEEOOEOEOOEEE" := by
  have book : Path 47837 17 2395 8 58883 "OEEOOEEOOEOEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (1771+393216*t)=47837+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s0r6 (t : Nat) : Path (X (21261+4718592*t)) 19 (2395+531441*t) 9 189605 "OEOOOOOEEOEEEOEEEOE" := by
  have book : Path 63785 19 2395 9 189605 "OEOOOOOEEOEEEOEEEOE" := by unfold Path; decide +kernel
  rw [show X (21261+4718592*t)=63785+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s0l7 (t : Nat) : Path (Y (21261+4718592*t)) 19 (7184+1594323*t) 8 31405 "OOEEOEOEOOOEOEEEEEE" := by
  have book : Path 574067 19 7184 8 31405 "OOEEOEOEOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (21261+4718592*t)=574067+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s0r7 (t : Nat) : Path (X (21255+4718592*t)) 19 (7184+1594323*t) 10 1107409 "OOOEEEEOOEOEEOOEOEO" := by
  have book : Path 63767 19 7184 10 1107409 "OOOEEEEOOEOEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (21255+4718592*t)=63767+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s0l8 (t : Nat) : Path (Y (21255+4718592*t)) 19 (266+59049*t) 5 1693 "OEOEEOOEEEOEEEEEEEE" := by
  have book : Path 573905 19 266 5 1693 "OEOEEOOEEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (21255+4718592*t)=573905+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s0r8 (t : Nat) : Path (Y (73+16384*t)) 14 (266+59049*t) 7 3827 "OOOEOEOEOOEEEE" := by
  have book : Path 1991 14 266 7 3827 "OOOEOEOEOOEEEE" := by unfold Path; decide +kernel
  rw [show Y (73+16384*t)=1991+442368*t by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem route_0 (t : Nat)
    (h0 : Transfer (1777+393216*t))
    (h1 : Transfer (14221+3145728*t))
    (h2 : Transfer (95997+21233664*t))
    (h3 : Transfer (42631+9437184*t))
    (h4 : Transfer (10653+2359296*t))
    (h5 : Transfer (1771+393216*t))
    (h6 : Transfer (21261+4718592*t))
    (h7 : Transfer (21255+4718592*t)) :
    Transfer (73+16384*t) := by
  intro hx
  have x0 := (P53Three.meeting (s0l0 t) (s0r0 t)).mp hx
  have x1 := (P53Three.meeting (s0l1 t) (s0r1 t)).mp (h0 x0)
  have x2 := (P53Three.meeting (s0l2 t) (s0r2 t)).mp (h1 x1)
  have x3 := (P53Three.meeting (s0l3 t) (s0r3 t)).mp (h2 x2)
  have x4 := (P53Three.meeting (s0l4 t) (s0r4 t)).mp (h3 x3)
  have x5 := (P53Three.meeting (s0l5 t) (s0r5 t)).mp (h4 x4)
  have x6 := (P53Three.meeting (s0l6 t) (s0r6 t)).mp (h5 x5)
  have x7 := (P53Three.meeting (s0l7 t) (s0r7 t)).mp (h6 x6)
  have x8 := (P53Three.meeting (s0l8 t) (s0r8 t)).mp (h7 x7)
  exact x8

private theorem s1l0 (t : Nat) : Path (X (2121+4096*t)) 12 (10205+19683*t) 8 38915 "OEEOOEEOOOOO" := by
  have book : Path 6365 12 10205 8 38915 "OEEOOEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (2121+4096*t)=6365+12288*t by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

private theorem s1r0 (t : Nat) : Path (X (114661+221184*t)) 13 (10205+19683*t) 5 11005 "OEOEEEOEEEEOO" := by
  have book : Path 343985 13 10205 5 11005 "OEOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (114661+221184*t)=343985+663552*t by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1l1 (t : Nat) : Path (Y (114661+221184*t)) 13 (30611+59049*t) 4 85 "OOEOOEEEEEEEE" := by
  have book : Path 3095867 13 30611 4 85 "OOEOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (114661+221184*t)=3095867+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s1r1 (t : Nat) : Path (X (14331+27648*t)) 10 (30611+59049*t) 6 2309 "OOEEOEOOEO" := by
  have book : Path 42995 10 30611 6 2309 "OOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (14331+27648*t)=42995+82944*t by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1l2 (t : Nat) : Path (Y (14331+27648*t)) 10 (3401+6561*t) 2 11 "OEEOEEEEEE" := by
  have book : Path 386957 10 3401 2 11 "OEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (14331+27648*t)=386957+746496*t by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s1r2 (t : Nat) : Path (X (203749+393216*t)) 17 (3401+6561*t) 6 175351 "OEOEEEOEEEOEEEEOO" := by
  have book : Path 611249 17 3401 6 175351 "OEOEEEOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (203749+393216*t)=611249+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s1l3 (t : Nat) : Path (Y (203749+393216*t)) 17 (10199+19683*t) 5 1279 "OOEOOEEEEEOEEEEEE" := by
  have book : Path 5501243 17 10199 5 1279 "OOEOOEEEEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (203749+393216*t)=5501243+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1r3 (t : Nat) : Path (X (5371+10368*t)) 7 (10199+19683*t) 4 157 "OOEEOEO" := by
  have book : Path 16115 7 10199 4 157 "OOEEOEO" := by unfold Path; decide +kernel
  rw [show X (5371+10368*t)=16115+31104*t by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s1l4 (t : Nat) : Path (Y (5371+10368*t)) 7 (10198+19683*t) 2 11 "OEEOEEE" := by
  have book : Path 145037 7 10198 2 11 "OEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (5371+10368*t)=145037+279936*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem s1r4 (t : Nat) : Path (X (85945+165888*t)) 11 (10198+19683*t) 4 707 "OEEOEOEEEOE" := by
  have book : Path 257837 11 10198 4 707 "OEEOEOEEEOE" := by unfold Path; decide +kernel
  rw [show X (85945+165888*t)=257837+497664*t by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s1l5 (t : Nat) : Path (Y (85945+165888*t)) 11 (30593+59049*t) 3 19 "OOOEEEEEEEE" := by
  have book : Path 2320535 11 30593 3 19 "OOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (85945+165888*t)=2320535+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem s1r5 (t : Nat) : Path (X (3259435+6291456*t)) 21 (30593+59049*t) 8 2698909 "OOEEEOEEEOEEEOEEOEOEO" := by
  have book : Path 9778307 21 30593 8 2698909 "OOEEEOEEEOEEEOEEOEOEO" := by unfold Path; decide +kernel
  rw [show X (3259435+6291456*t)=9778307+18874368*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s1l6 (t : Nat) : Path (Y (3259435+6291456*t)) 21 (825977+1594323*t) 9 1528009 "OEEOOEOOEEEEEOEEOOOEE" := by
  have book : Path 88004765 21 825977 9 1528009 "OEEOOEOOEEEEEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (3259435+6291456*t)=88004765+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1r6 (t : Nat) : Path (X (4889145+9437184*t)) 20 (825977+1594323*t) 10 2171339 "OEEOEOEOEOOEEOEEOOEO" := by
  have book : Path 14667437 20 825977 10 2171339 "OEEOEOEOEOOEEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (4889145+9437184*t)=14667437+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s1l7 (t : Nat) : Path (Y (4889145+9437184*t)) 20 (91775+177147*t) 6 6785 "OOOEEEEOEEOOEEEEEEEE" := by
  have book : Path 132006935 20 91775 6 6785 "OOOEEEEOEEOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4889145+9437184*t)=132006935+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s1r7 (t : Nat) : Path (X (1222267+2359296*t)) 18 (91775+177147*t) 8 371117 "OOEEOEOEEEEOEOEOEO" := by
  have book : Path 3666803 18 91775 8 371117 "OOEEOEOEEEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (1222267+2359296*t)=3666803+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s1l8 (t : Nat) : Path (Y (1222267+2359296*t)) 18 (275321+531441*t) 7 60401 "OEEOEEEOOOOEEEEOEE" := by
  have book : Path 33001229 18 275321 7 60401 "OEEOEEEOOOOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (1222267+2359296*t)=33001229+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s1r8 (t : Nat) : Path (X (407419+786432*t)) 18 (275321+531441*t) 10 576533 "OOEEOEOEOOEOEOEOEO" := by
  have book : Path 1222259 18 275321 10 576533 "OOEEOEOEOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (407419+786432*t)=1222259+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s1l9 (t : Nat) : Path (Y (407419+786432*t)) 18 (1133+2187*t) 3 161 "OEEOEEEOEEEEEEEEEE" := by
  have book : Path 11000333 18 1133 3 161 "OEEOEEEOEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (407419+786432*t)=11000333+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1r9 (t : Nat) : Path (X (1629625+3145728*t)) 20 (1133+2187*t) 5 39497 "OEEOEOEEEEEOEEEOEEEE" := by
  have book : Path 4888877 20 1133 5 39497 "OEEOEOEEEEEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (1629625+3145728*t)=4888877+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s1l10 (t : Nat) : Path (Y (1629625+3145728*t)) 20 (30590+59049*t) 6 16385 "OOOEEEEEEOOEEOEEEEEE" := by
  have book : Path 43999895 20 30590 6 16385 "OOOEEEEEEOOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1629625+3145728*t)=43999895+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1r10 (t : Nat) : Path (X (2749881+5308416*t)) 16 (30590+59049*t) 5 82505 "OEEOEOEEEEEEEEOO" := by
  have book : Path 8249645 16 30590 5 82505 "OEEOEOEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (2749881+5308416*t)=8249645+15925248*t by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s1l11 (t : Nat) : Path (Y (2749881+5308416*t)) 16 (7433066+14348907*t) 8 112649 "OOOEEEEEEOOOOOEE" := by
  have book : Path 74246807 16 7433066 8 112649 "OOOEEEEEEOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (2749881+5308416*t)=74246807+143327232*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem s1r11 (t : Nat) : Path (X (4124821+7962624*t)) 15 (7433066+14348907*t) 9 112093 "OEOEOEEOOOOOOEE" := by
  have book : Path 12374465 15 7433066 9 112093 "OEOEOEEOOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (4124821+7962624*t)=12374465+23887872*t by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s1l12 (t : Nat) : Path (Y (4124821+7962624*t)) 15 (825896+1594323*t) 5 4687 "OOEOEEEOEEEEOEE" := by
  have book : Path 111370187 15 825896 5 4687 "OOEOEEEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (4124821+7962624*t)=111370187+214990848*t by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) t

private theorem s1r12 (t : Nat) : Path (X (458311+884736*t)) 15 (825896+1594323*t) 9 114523 "OOOEEEOOEEOOOEO" := by
  have book : Path 1374935 15 825896 9 114523 "OOOEEEOOEEOOOEO" := by unfold Path; decide +kernel
  rw [show X (458311+884736*t)=1374935+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s1l13 (t : Nat) : Path (Y (458311+884736*t)) 15 (91766+177147*t) 5 4957 "OEOEEOEOEEEEOEE" := by
  have book : Path 12374417 15 91766 5 4957 "OEOEEOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (458311+884736*t)=12374417+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s1r13 (t : Nat) : Path (Y (2121+4096*t)) 12 (91766+177147*t) 8 13529 "OOOEOEOEOOEO" := by
  have book : Path 57287 12 91766 8 13529 "OOOEOEOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (2121+4096*t)=57287+110592*t by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem route_1 (t : Nat)
    (h0 : Transfer (114661+221184*t))
    (h1 : Transfer (14331+27648*t))
    (h2 : Transfer (203749+393216*t))
    (h3 : Transfer (5371+10368*t))
    (h4 : Transfer (85945+165888*t))
    (h5 : Transfer (3259435+6291456*t))
    (h6 : Transfer (4889145+9437184*t))
    (h7 : Transfer (1222267+2359296*t))
    (h8 : Transfer (407419+786432*t))
    (h9 : Transfer (1629625+3145728*t))
    (h10 : Transfer (2749881+5308416*t))
    (h11 : Transfer (4124821+7962624*t))
    (h12 : Transfer (458311+884736*t)) :
    Transfer (2121+4096*t) := by
  intro hx
  have x0 := (P53Three.meeting (s1l0 t) (s1r0 t)).mp hx
  have x1 := (P53Three.meeting (s1l1 t) (s1r1 t)).mp (h0 x0)
  have x2 := (P53Three.meeting (s1l2 t) (s1r2 t)).mp (h1 x1)
  have x3 := (P53Three.meeting (s1l3 t) (s1r3 t)).mp (h2 x2)
  have x4 := (P53Three.meeting (s1l4 t) (s1r4 t)).mp (h3 x3)
  have x5 := (P53Three.meeting (s1l5 t) (s1r5 t)).mp (h4 x4)
  have x6 := (P53Three.meeting (s1l6 t) (s1r6 t)).mp (h5 x5)
  have x7 := (P53Three.meeting (s1l7 t) (s1r7 t)).mp (h6 x6)
  have x8 := (P53Three.meeting (s1l8 t) (s1r8 t)).mp (h7 x7)
  have x9 := (P53Three.meeting (s1l9 t) (s1r9 t)).mp (h8 x8)
  have x10 := (P53Three.meeting (s1l10 t) (s1r10 t)).mp (h9 x9)
  have x11 := (P53Three.meeting (s1l11 t) (s1r11 t)).mp (h10 x10)
  have x12 := (P53Three.meeting (s1l12 t) (s1r12 t)).mp (h11 x11)
  have x13 := (P53Three.meeting (s1l13 t) (s1r13 t)).mp (h12 x12)
  exact x13

private theorem s2l0 (t : Nat) : Path (X (4169+8192*t)) 13 (3341+6561*t) 7 12289 "OEEOOEEOOOOEE" := by
  have book : Path 12509 13 3341 7 12289 "OEEOOEEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (4169+8192*t)=12509+24576*t by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

private theorem s2r0 (t : Nat) : Path (X (781+1536*t)) 9 (3341+6561*t) 6 1087 "OEOOOOOEE" := by
  have book : Path 2345 9 3341 6 1087 "OEOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (781+1536*t)=2345+4608*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s2l1 (t : Nat) : Path (Y (781+1536*t)) 9 (10019+19683*t) 5 727 "OOEEOEOEO" := by
  have book : Path 21107 9 10019 5 727 "OOEEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (781+1536*t)=21107+41472*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s2r1 (t : Nat) : Path (X (2702041+5308416*t)) 16 (10019+19683*t) 4 9059 "OEEOEEEEOEEEEOEE" := by
  have book : Path 8106125 16 10019 4 9059 "OEEOEEEEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (2702041+5308416*t)=8106125+15925248*t by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s2l2 (t : Nat) : Path (Y (2702041+5308416*t)) 16 (21911255+43046721*t) 9 242939 "OOOEEOEOEEEOEOOO" := by
  have book : Path 72955127 16 21911255 9 242939 "OOOEEOEOEEEOEOOO" := by unfold Path; decide +kernel
  rw [show Y (2702041+5308416*t)=72955127+143327232*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem s2r2 (t : Nat) : Path (X (12159187+23887872*t)) 15 (21911255+43046721*t) 9 131311 "OOEOOEOEEEOEOOO" := by
  have book : Path 36477563 15 21911255 9 131311 "OOEOOEOEEEOEOOO" := by unfold Path; decide +kernel
  rw [show X (12159187+23887872*t)=36477563+71663616*t by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem s2l3 (t : Nat) : Path (Y (12159187+23887872*t)) 15 (811528+1594323*t) 4 5915 "OEEEEEEEOOEOEEE" := by
  have book : Path 328298069 15 811528 4 5915 "OEEEEEEEOOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (12159187+23887872*t)=328298069+644972544*t by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) t

private theorem s2r3 (t : Nat) : Path (X (1139923+2239488*t)) 10 (811528+1594323*t) 5 319 "OOEOOEOEEE" := by
  have book : Path 3419771 10 811528 5 319 "OOEOOEOEEE" := by unfold Path; decide +kernel
  rw [show X (1139923+2239488*t)=3419771+6718464*t by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) t

private theorem s2l4 (t : Nat) : Path (Y (1139923+2239488*t)) 10 (811529+1594323*t) 3 1289 "OEEEEEEEOO" := by
  have book : Path 30777941 10 811529 3 1289 "OEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (1139923+2239488*t)=30777941+60466176*t by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) t

private theorem s2r4 (t : Nat) : Path (X (1200903+2359296*t)) 18 (811529+1594323*t) 10 976337 "OOOEEEEOOEOEEOOEOO" := by
  have book : Path 3602711 18 811529 10 976337 "OOOEEEEOOEOEEOOEOO" := by unfold Path; decide +kernel
  rw [show X (1200903+2359296*t)=3602711+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s2l5 (t : Nat) : Path (Y (1200903+2359296*t)) 18 (90170+177147*t) 6 136151 "OEOEEOOEEEOEEEEEEO" := by
  have book : Path 32424401 18 90170 6 136151 "OEOEEOOEEEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (1200903+2359296*t)=32424401+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s2r5 (t : Nat) : Path (Y (4169+8192*t)) 13 (90170+177147*t) 8 15577 "OOOEOEOEOOEEO" := by
  have book : Path 112583 13 90170 8 15577 "OOOEOEOEOOEEO" := by unfold Path; decide +kernel
  rw [show Y (4169+8192*t)=112583+221184*t by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem route_2 (t : Nat)
    (h0 : Transfer (781+1536*t))
    (h1 : Transfer (2702041+5308416*t))
    (h2 : Transfer (12159187+23887872*t))
    (h3 : Transfer (1139923+2239488*t))
    (h4 : Transfer (1200903+2359296*t)) :
    Transfer (4169+8192*t) := by
  intro hx
  have x0 := (P53Three.meeting (s2l0 t) (s2r0 t)).mp hx
  have x1 := (P53Three.meeting (s2l1 t) (s2r1 t)).mp (h0 x0)
  have x2 := (P53Three.meeting (s2l2 t) (s2r2 t)).mp (h1 x1)
  have x3 := (P53Three.meeting (s2l3 t) (s2r3 t)).mp (h2 x2)
  have x4 := (P53Three.meeting (s2l4 t) (s2r4 t)).mp (h3 x3)
  have x5 := (P53Three.meeting (s2l5 t) (s2r5 t)).mp (h4 x4)
  exact x5

private theorem s3l0 (t : Nat) : Path (X (8265+16384*t)) 14 (29798+59049*t) 9 131081 "OEEOOEEOOOOEOO" := by
  have book : Path 24797 14 29798 9 131081 "OEEOOEEOOOOEOO" := by unfold Path; decide +kernel
  rw [show X (8265+16384*t)=24797+49152*t by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

private theorem s3r0 (t : Nat) : Path (X (198385+393216*t)) 17 (29798+59049*t) 8 858379 "OEEEEEEOEEOOOOEOO" := by
  have book : Path 595157 17 29798 8 858379 "OEEEEEEOEEOOOOEOO" := by unfold Path; decide +kernel
  rw [show X (198385+393216*t)=595157+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s3l1 (t : Nat) : Path (Y (198385+393216*t)) 17 (195461828+387420489*t) 14 5823481 "OOOOOOOEEOOOEOOOO" := by
  have book : Path 5356415 17 195461828 14 5823481 "OOOOOOOEEOOOEOOOO" := by unfold Path; decide +kernel
  rw [show Y (198385+393216*t)=5356415+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3r1 (t : Nat) : Path (X (1587085+3145728*t)) 20 (195461828+387420489*t) 16 80068631 "OEOOOOOOOOEEOOOEOOOO" := by
  have book : Path 4761257 20 195461828 16 80068631 "OEOOOOOOOOEEOOOEOOOO" := by unfold Path; decide +kernel
  rw [show X (1587085+3145728*t)=4761257+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s3l2 (t : Nat) : Path (Y (1587085+3145728*t)) 20 (2413109+4782969*t) 10 883349 "OOEEOEOOEOEEEOOEOOEE" := by
  have book : Path 42851315 20 2413109 10 883349 "OOEEOEOOEOEEEOOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1587085+3145728*t)=42851315+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3r2 (t : Nat) : Path (X (14283771+28311552*t)) 20 (2413109+4782969*t) 10 883349 "OOEEOEOOEOEEEOOEOOEE" := by
  have book : Path 42851315 20 2413109 10 883349 "OOEEOEOOEOEEEOOEOOEE" := by unfold Path; decide +kernel
  rw [show X (14283771+28311552*t)=42851315+84934656*t by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3l3 (t : Nat) : Path (Y (14283771+28311552*t)) 20 (2413111+4782969*t) 8 2967379 "OEEOEEEEEEEOOEEOOOOE" := by
  have book : Path 385661837 20 2413111 8 2967379 "OEEOEEEEEEEOOEEOOOOE" := by unfold Path; decide +kernel
  rw [show Y (14283771+28311552*t)=385661837+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s3r3 (t : Nat) : Path (X (3174169+6291456*t)) 21 (2413111+4782969*t) 12 8854403 "OEEOEEOOOOOEEOEEOOOOE" := by
  have book : Path 9522509 21 2413111 12 8854403 "OEEOEEOOOOOEEOEEOOOOE" := by unfold Path; decide +kernel
  rw [show X (3174169+6291456*t)=9522509+18874368*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s3l4 (t : Nat) : Path (Y (3174169+6291456*t)) 21 (268123+531441*t) 8 38633 "OOOEEOOEEEOEOOEEEEEEE" := by
  have book : Path 85702583 21 268123 8 38633 "OOOEEOOEEEOEOOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3174169+6291456*t)=85702583+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3r4 (t : Nat) : Path (X (4761223+9437184*t)) 20 (268123+531441*t) 9 1846555 "OOOEEEEEOEOEEEOEOOOE" := by
  have book : Path 14283671 20 268123 9 1846555 "OOOEEEEEOEOEEEOEOOOE" := by unfold Path; decide +kernel
  rw [show X (4761223+9437184*t)=14283671+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s3l5 (t : Nat) : Path (Y (4761223+9437184*t)) 20 (89374+177147*t) 6 264535 "OEOEEOOOEEEEEEEEEEOE" := by
  have book : Path 128553041 20 89374 6 264535 "OEOEEOOOEEEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (4761223+9437184*t)=128553041+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s3r5 (t : Nat) : Path (X (1190301+2359296*t)) 18 (89374+177147*t) 8 150151 "OEOOEEEEOOEOEOEEOE" := by
  have book : Path 3570905 18 89374 8 150151 "OEOOEEEEOOEOEOEEOE" := by unfold Path; decide +kernel
  rw [show X (1190301+2359296*t)=3570905+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s3l6 (t : Nat) : Path (Y (1190301+2359296*t)) 18 (268121+531441*t) 7 183935 "OOEEEEOOEEEOEOEEEO" := by
  have book : Path 32138147 18 268121 7 183935 "OOEEEEOOEEEOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (1190301+2359296*t)=32138147+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s3r6 (t : Nat) : Path (X (1587067+3145728*t)) 20 (268121+531441*t) 10 969749 "OOEEOEOEOOEOEOEOEEEO" := by
  have book : Path 4761203 20 268121 10 969749 "OOEEOEOEOOEOEOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (1587067+3145728*t)=4761203+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

private theorem s3l7 (t : Nat) : Path (Y (1587067+3145728*t)) 20 (9931+19683*t) 5 656809 "OEEOEEEOEEEEEEEEEOOE" := by
  have book : Path 42850829 20 9931 5 656809 "OEEOEEEOEEEEEEEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (1587067+3145728*t)=42850829+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3r7 (t : Nat) : Path (X (148785+294912*t)) 15 (9931+19683*t) 6 24755 "OEEEEEOOEOOEEOE" := by
  have book : Path 446357 15 9931 6 24755 "OEEEEEOOEOOEEOE" := by unfold Path; decide +kernel
  rw [show X (148785+294912*t)=446357+884736*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem s3l8 (t : Nat) : Path (Y (148785+294912*t)) 15 (2413052+4782969*t) 9 45091 "OOOOOOEEEOEOEEO" := by
  have book : Path 4017215 15 2413052 9 45091 "OOOOOOEEEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (148785+294912*t)=4017215+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) t

private theorem s3r8 (t : Nat) : Path (X (7141713+14155776*t)) 19 (2413052+4782969*t) 10 1056067 "OEEEEOOOOOEOEOEOEEO" := by
  have book : Path 21425141 19 2413052 10 1056067 "OEEEEOOOOOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (7141713+14155776*t)=21425141+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3l9 (t : Nat) : Path (Y (7141713+14155776*t)) 19 (65152352+129140163*t) 11 896539 "OOOOOEOOEEEEOEOEOEO" := by
  have book : Path 192826271 19 65152352 11 896539 "OOOOOEOOEEEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (7141713+14155776*t)=192826271+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s3r9 (t : Nat) : Path (X (16068855+31850496*t)) 17 (65152352+129140163*t) 11 356995 "OOOEOOOEOOOEEEOEO" := by
  have book : Path 48206567 17 65152352 11 356995 "OOOEOOOEOOOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (16068855+31850496*t)=48206567+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s3l10 (t : Nat) : Path (Y (16068855+31850496*t)) 17 (804350+1594323*t) 5 685 "OEOEOOEEOEEEEEEEE" := by
  have book : Path 433859105 17 804350 5 685 "OEOEOOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (16068855+31850496*t)=433859105+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) t

private theorem s3r10 (t : Nat) : Path (X (892711+1769472*t)) 16 (804350+1594323*t) 9 150395 "OOOEEOEEOOEEOOEO" := by
  have book : Path 2678135 16 804350 9 150395 "OOOEEOEEOOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (892711+1769472*t)=2678135+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

private theorem s3l11 (t : Nat) : Path (Y (892711+1769472*t)) 16 (89372+177147*t) 5 1661 "OEOEEEOOEOEEEEEE" := by
  have book : Path 24103217 16 89372 5 1661 "OEOEEEOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (892711+1769472*t)=24103217+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

private theorem s3r11 (t : Nat) : Path (Y (8265+16384*t)) 14 (89372+177147*t) 8 19673 "OOOEOEOEOOEEEO" := by
  have book : Path 223175 14 89372 8 19673 "OOOEOEOEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (8265+16384*t)=223175+442368*t by unfold Y; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem route_3 (t : Nat)
    (h0 : Transfer (198385+393216*t))
    (h1 : Transfer (1587085+3145728*t))
    (h2 : Transfer (14283771+28311552*t))
    (h3 : Transfer (3174169+6291456*t))
    (h4 : Transfer (4761223+9437184*t))
    (h5 : Transfer (1190301+2359296*t))
    (h6 : Transfer (1587067+3145728*t))
    (h7 : Transfer (148785+294912*t))
    (h8 : Transfer (7141713+14155776*t))
    (h9 : Transfer (16068855+31850496*t))
    (h10 : Transfer (892711+1769472*t)) :
    Transfer (8265+16384*t) := by
  intro hx
  have x0 := (P53Three.meeting (s3l0 t) (s3r0 t)).mp hx
  have x1 := (P53Three.meeting (s3l1 t) (s3r1 t)).mp (h0 x0)
  have x2 := (P53Three.meeting (s3l2 t) (s3r2 t)).mp (h1 x1)
  have x3 := (P53Three.meeting (s3l3 t) (s3r3 t)).mp (h2 x2)
  have x4 := (P53Three.meeting (s3l4 t) (s3r4 t)).mp (h3 x3)
  have x5 := (P53Three.meeting (s3l5 t) (s3r5 t)).mp (h4 x4)
  have x6 := (P53Three.meeting (s3l6 t) (s3r6 t)).mp (h5 x5)
  have x7 := (P53Three.meeting (s3l7 t) (s3r7 t)).mp (h6 x6)
  have x8 := (P53Three.meeting (s3l8 t) (s3r8 t)).mp (h7 x7)
  have x9 := (P53Three.meeting (s3l9 t) (s3r9 t)).mp (h8 x8)
  have x10 := (P53Three.meeting (s3l10 t) (s3r10 t)).mp (h9 x9)
  have x11 := (P53Three.meeting (s3l11 t) (s3r11 t)).mp (h10 x10)
  exact x11

theorem historicDomain (t : Nat) : 73+196608*t = 73+16384*(12*t) := by omega
theorem historicSplice (t : Nat)
    (h0 : Transfer (1777+4718592*t))
    (h1 : Transfer (14221+37748736*t))
    (h2 : Transfer (95997+254803968*t))
    (h3 : Transfer (42631+113246208*t))
    (h4 : Transfer (10653+28311552*t))
    (h5 : Transfer (1771+4718592*t))
    (h6 : Transfer (21261+56623104*t))
    (h7 : Transfer (21255+56623104*t)) :
    Transfer (73+196608*t) := by
  rw [historicDomain]
  apply route_0 (12*t)
  · rw [show 1777+393216*(12*t) = 1777+4718592*t by omega]
    exact h0
  · rw [show 14221+3145728*(12*t) = 14221+37748736*t by omega]
    exact h1
  · rw [show 95997+21233664*(12*t) = 95997+254803968*t by omega]
    exact h2
  · rw [show 42631+9437184*(12*t) = 42631+113246208*t by omega]
    exact h3
  · rw [show 10653+2359296*(12*t) = 10653+28311552*t by omega]
    exact h4
  · rw [show 1771+393216*(12*t) = 1771+4718592*t by omega]
    exact h5
  · rw [show 21261+4718592*(12*t) = 21261+56623104*t by omega]
    exact h6
  · rw [show 21255+4718592*(12*t) = 21255+56623104*t by omega]
    exact h7

end Phase73Extreme

