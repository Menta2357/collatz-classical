import Selector370Good
import Pruned370Final
open Pruned370 Selector370Data Selector370Good
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Selector370Coverage
theorem cover0 : covers root Pruned370Piece00.cert = true := by decide
theorem cover1 : covers root Pruned370Piece01.cert = true := by decide
theorem cover2 : covers root Pruned370Piece02.cert = true := by decide
theorem cover3 : covers root Pruned370Piece03.cert = true := by decide
theorem cover4 : covers root Pruned370Piece04.cert = true := by decide
theorem cover5 : covers root Pruned370Piece05.cert = true := by decide
theorem cover6 : covers root Pruned370Piece06.cert = true := by decide
theorem cover7 : covers root Pruned370Piece07.cert = true := by decide
theorem cover8 : covers root Pruned370Piece08.cert = true := by decide
theorem cover9 : covers root Pruned370Piece09.cert = true := by decide
theorem cover10 : covers root Pruned370Piece10.cert = true := by decide
theorem cover11 : covers root Pruned370Piece11.cert = true := by decide
theorem cover12 : covers root Pruned370Piece12.cert = true := by decide
theorem cover13 : covers root Pruned370Piece13.cert = true := by decide
theorem cover14 : covers root Pruned370Piece14.cert = true := by decide
theorem cover15 : covers root Pruned370Piece15.cert = true := by decide
theorem cover16 : covers root Pruned370Piece16.cert = true := by decide
theorem cover17 : covers root Pruned370Piece17.cert = true := by decide
theorem cover18 : covers root Pruned370Piece18.cert = true := by decide
theorem cover19 : covers root Pruned370Piece19.cert = true := by decide
theorem cover20 : covers root Pruned370Piece20.cert = true := by decide
theorem cover21 : covers root Pruned370Piece21.cert = true := by decide
theorem cover22 : covers root Pruned370Piece22.cert = true := by decide
theorem cover23 : covers root Pruned370Piece23.cert = true := by decide
theorem cover24 : covers root Pruned370Piece24.cert = true := by decide
theorem cover25 : covers root Pruned370Piece25.cert = true := by decide
theorem cover26 : covers root Pruned370Piece26.cert = true := by decide
theorem cover27 : covers root Pruned370Piece27.cert = true := by decide
theorem cover28 : covers root Pruned370Piece28.cert = true := by decide
theorem cover29 : covers root Pruned370Piece29.cert = true := by decide
theorem cover30 : covers root Pruned370Piece30.cert = true := by decide
theorem cover31 : covers root Pruned370Piece31.cert = true := by decide
theorem cover32 : covers root Pruned370Piece32.cert = true := by decide
theorem cover33 : covers root Pruned370Piece33.cert = true := by decide
theorem cover34 : covers root Pruned370Piece34.cert = true := by decide
theorem cover35 : covers root Pruned370Piece35.cert = true := by decide
theorem cover36 : covers root Pruned370Piece36.cert = true := by decide
theorem cover37 : covers root Pruned370Piece37.cert = true := by decide
theorem cover38 : covers root Pruned370Piece38.cert = true := by decide
theorem cover39 : covers root Pruned370Piece39.cert = true := by decide
theorem cover40 : covers root Pruned370Piece40.cert = true := by decide
theorem cover41 : covers root Pruned370Piece41.cert = true := by decide
theorem cover42 : covers root Pruned370Piece42.cert = true := by decide
theorem cover43 : covers root Pruned370Piece43.cert = true := by decide
theorem cover44 : covers root Pruned370Piece44.cert = true := by decide
theorem cover45 : covers root Pruned370Piece45.cert = true := by decide
theorem cover46 : covers root Pruned370Piece46.cert = true := by decide
theorem cover47 : covers root Pruned370Piece47.cert = true := by decide
theorem cover48 : covers root Pruned370Piece48.cert = true := by decide
theorem cover49 : covers root Pruned370Piece49.cert = true := by decide
theorem cover50 : covers root Pruned370Piece50.cert = true := by decide
theorem cover51 : covers root Pruned370Piece51.cert = true := by decide
theorem cover52 : covers root Pruned370Piece52.cert = true := by decide
theorem cover53 : covers root Pruned370Piece53.cert = true := by decide
theorem cover54 : covers root Pruned370Piece54.cert = true := by decide
theorem cover55 : covers root Pruned370Piece55.cert = true := by decide
theorem cover56 : covers root Pruned370Piece56.cert = true := by decide
theorem cover57 : covers root Pruned370Piece57.cert = true := by decide
theorem cover58 : covers root Pruned370Piece58.cert = true := by decide
theorem cover59 : covers root Pruned370Piece59.cert = true := by decide
theorem cover60 : covers root Pruned370Piece60.cert = true := by decide
theorem allCover (k : Fin 61) : covers root (Pruned370Final.cert k) = true := by
  rcases k with ⟨k,hk⟩
  by_cases e0 : k = 0
  · subst k; exact cover0
  by_cases e1 : k = 1
  · subst k; exact cover1
  by_cases e2 : k = 2
  · subst k; exact cover2
  by_cases e3 : k = 3
  · subst k; exact cover3
  by_cases e4 : k = 4
  · subst k; exact cover4
  by_cases e5 : k = 5
  · subst k; exact cover5
  by_cases e6 : k = 6
  · subst k; exact cover6
  by_cases e7 : k = 7
  · subst k; exact cover7
  by_cases e8 : k = 8
  · subst k; exact cover8
  by_cases e9 : k = 9
  · subst k; exact cover9
  by_cases e10 : k = 10
  · subst k; exact cover10
  by_cases e11 : k = 11
  · subst k; exact cover11
  by_cases e12 : k = 12
  · subst k; exact cover12
  by_cases e13 : k = 13
  · subst k; exact cover13
  by_cases e14 : k = 14
  · subst k; exact cover14
  by_cases e15 : k = 15
  · subst k; exact cover15
  by_cases e16 : k = 16
  · subst k; exact cover16
  by_cases e17 : k = 17
  · subst k; exact cover17
  by_cases e18 : k = 18
  · subst k; exact cover18
  by_cases e19 : k = 19
  · subst k; exact cover19
  by_cases e20 : k = 20
  · subst k; exact cover20
  by_cases e21 : k = 21
  · subst k; exact cover21
  by_cases e22 : k = 22
  · subst k; exact cover22
  by_cases e23 : k = 23
  · subst k; exact cover23
  by_cases e24 : k = 24
  · subst k; exact cover24
  by_cases e25 : k = 25
  · subst k; exact cover25
  by_cases e26 : k = 26
  · subst k; exact cover26
  by_cases e27 : k = 27
  · subst k; exact cover27
  by_cases e28 : k = 28
  · subst k; exact cover28
  by_cases e29 : k = 29
  · subst k; exact cover29
  by_cases e30 : k = 30
  · subst k; exact cover30
  by_cases e31 : k = 31
  · subst k; exact cover31
  by_cases e32 : k = 32
  · subst k; exact cover32
  by_cases e33 : k = 33
  · subst k; exact cover33
  by_cases e34 : k = 34
  · subst k; exact cover34
  by_cases e35 : k = 35
  · subst k; exact cover35
  by_cases e36 : k = 36
  · subst k; exact cover36
  by_cases e37 : k = 37
  · subst k; exact cover37
  by_cases e38 : k = 38
  · subst k; exact cover38
  by_cases e39 : k = 39
  · subst k; exact cover39
  by_cases e40 : k = 40
  · subst k; exact cover40
  by_cases e41 : k = 41
  · subst k; exact cover41
  by_cases e42 : k = 42
  · subst k; exact cover42
  by_cases e43 : k = 43
  · subst k; exact cover43
  by_cases e44 : k = 44
  · subst k; exact cover44
  by_cases e45 : k = 45
  · subst k; exact cover45
  by_cases e46 : k = 46
  · subst k; exact cover46
  by_cases e47 : k = 47
  · subst k; exact cover47
  by_cases e48 : k = 48
  · subst k; exact cover48
  by_cases e49 : k = 49
  · subst k; exact cover49
  by_cases e50 : k = 50
  · subst k; exact cover50
  by_cases e51 : k = 51
  · subst k; exact cover51
  by_cases e52 : k = 52
  · subst k; exact cover52
  by_cases e53 : k = 53
  · subst k; exact cover53
  by_cases e54 : k = 54
  · subst k; exact cover54
  by_cases e55 : k = 55
  · subst k; exact cover55
  by_cases e56 : k = 56
  · subst k; exact cover56
  by_cases e57 : k = 57
  · subst k; exact cover57
  by_cases e58 : k = 58
  · subst k; exact cover58
  by_cases e59 : k = 59
  · subst k; exact cover59
  have e : k=60 := by omega
  subst k; exact cover60
theorem reduced (test : ∀ s, Rem root s → Transfer (27*s)) : ∀ n : Nat, 0<n → Conv n := by
  apply Pruned370Final.equivalent.mp
  intro s h
  obtain ⟨k,used⟩:=h
  exact reduce_index root rootGood test s (covers_sound root _ (allCover k) s used)
#print axioms reduced
end Selector370Coverage
