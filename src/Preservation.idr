module Preservation

import Configuration
import public WellFormed
import Data.Bool
import Data.Bool.Xor
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total

||| 自然数が偶数かどうか
isEven : Nat -> Bool
isEven Z     = True
isEven (S n) = not (isEven n)

------------------------------------------------------------
-- 位置の交換の回数の偶奇
------------------------------------------------------------

||| 異なる 2 つの自然数 a と b では、a > b であることと、b > a でないことは同じである
compareBothWays : (a, b : Nat) -> Not (a = b) -> (a > b) = not ((b > a))
compareBothWays Z     Z     different = absurd (different Refl)
compareBothWays Z     (S _) different = Refl
compareBothWays (S _) Z     different = Refl
compareBothWays (S a) (S b) different = compareBothWays a b (\same => different (cong S same))

||| xor p (xor q r) は、p と q を入れ替えても値が変わらない
swapXor : (p, q, r : Bool) -> xor p (xor q r) = xor q (xor p r)
swapXor p q r =
  rewrite xorAssociative p q r in rewrite xorCommutative p q in sym (xorAssociative q p r)

||| xor p (not q) は not (xor p q) と等しい
pullNot : (p, q : Bool) -> xor p (not q) = not (xor p q)
pullNot p q = rewrite xorCommutative p (not q) in rewrite xorCommutative p q in sym (notXor q p)

||| 4 つの真偽値の xor で、p と q を入れ替え、g の否定を外に出しても、値は変わらない
rearrange : (g, p, q, r : Bool) -> xor (xor (not g) p) (xor q r) = not (xor (xor g q) (xor p r))
rearrange False False False False = Refl
rearrange False False False True  = Refl
rearrange False False True  False = Refl
rearrange False False True  True  = Refl
rearrange False True  False False = Refl
rearrange False True  False True  = Refl
rearrange False True  True  False = Refl
rearrange False True  True  True  = Refl
rearrange True  False False False = Refl
rearrange True  False False True  = Refl
rearrange True  False True  False = Refl
rearrange True  False True  True  = Refl
rearrange True  True  False False = Refl
rearrange True  True  False True  = Refl
rearrange True  True  True  False = Refl
rearrange True  True  True  True  = Refl

||| 列の中で隣り合う 2 つの番号の位置を交換しても、x より小さい番号が奇数個あるかどうかは変わらない
keepOthers : (x : Nat) -> (front : List Nat) -> (a, b : Nat) -> (back : List Nat) ->
             hasOddSmaller x (front ++ a :: b :: back) = hasOddSmaller x (front ++ b :: a :: back)
keepOthers x []            a b back = swapXor ((x > a)) ((x > b)) (hasOddSmaller x back)
keepOthers x (y :: front)  a b back = cong (xor ((x > y))) (keepOthers x front a b back)

||| 列の中で隣り合う異なる 2 つの番号の位置を交換すると、needsOddSwaps の値が逆になる
swapAdjacent : (front : List Nat) -> (a, b : Nat) -> (back : List Nat) -> Not (a = b) ->
               needsOddSwaps (front ++ a :: b :: back) = not (needsOddSwaps (front ++ b :: a :: back))
swapAdjacent [] a b back different =
  rewrite compareBothWays a b different in
  rearrange ((b > a)) (hasOddSmaller a back) (hasOddSmaller b back) (needsOddSwaps back)
swapAdjacent (x :: front) a b back different =
  rewrite keepOthers x front a b back in
  rewrite swapAdjacent front a b back different in
  pullNot (hasOddSmaller x (front ++ b :: a :: back)) (needsOddSwaps (front ++ b :: a :: back))

||| 列の中の異なる 2 つの番号 a と b の位置を交換すると、needsOddSwaps の値が逆になる。
||| 間にある番号は、どれも a とも b とも異なるものとする
swapAny : (front : List Nat) -> (a : Nat) -> (between : List Nat) -> (b : Nat) -> (back : List Nat) ->
          Not (a = b) -> All (\m => Not (a = m)) between -> All (\m => Not (m = b)) between ->
          needsOddSwaps (front ++ a :: between ++ b :: back)
            = not (needsOddSwaps (front ++ b :: between ++ a :: back))
swapAny front a [] b back different _ _ = swapAdjacent front a b back different
swapAny front a (m :: ms) b back different (am :: ams) (mb :: mbs) =
  let first  = swapAdjacent front a m (ms ++ b :: back) am
      middle = swapAny (front ++ [m]) a ms b back different ams mbs
      middle' : (needsOddSwaps (front ++ m :: a :: ms ++ b :: back) = not (needsOddSwaps (front ++ m :: b :: ms ++ a :: back)))
              = rewrite appendAssociative front [m] (a :: ms ++ b :: back) in
                rewrite appendAssociative front [m] (b :: ms ++ a :: back) in middle
      final  = swapAdjacent front m b (ms ++ a :: back) mb
  in rewrite first in rewrite middle' in rewrite final in notInvolutive (not (needsOddSwaps (front ++ b :: m :: ms ++ a :: back)))

||| 自然数が奇数かどうか
isOdd : Nat -> Bool
isOdd Z     = False
isOdd (S n) = not (isOdd n)

||| xor p False は p と等しい
dropFalse : (p : Bool) -> xor p False = p
dropFalse p = trans (xorCommutative p False) (xorFalseNeutral p)

||| 列 start の中の異なる 2 つの番号の位置を交換すると、列 next になる
data Swap : List Nat -> List Nat -> Type where
  MkSwap : (front : List Nat) -> (a : Nat) -> (between : List Nat) -> (b : Nat) -> (back : List Nat) ->
           Not (a = b) -> All (\m => Not (a = m)) between -> All (\m => Not (m = b)) between ->
           Swap (front ++ a :: between ++ b :: back) (front ++ b :: between ++ a :: back)

||| 位置の交換を times 回続けると、列 start が列 goal になる
data Swaps : (times : Nat) -> (start, goal : List Nat) -> Type where
  Done : Swaps Z goal goal
  Next : Swap start next -> Swaps times next goal -> Swaps (S times) start goal

||| 位置の交換を 1 回すると、needsOddSwaps の値が逆になる
flipBySwap : Swap start next -> needsOddSwaps start = not (needsOddSwaps next)
flipBySwap (MkSwap front a between b back different fromA fromB) = swapAny front a between b back different fromA fromB

||| 位置の交換を times 回続けて列 start を列 goal にできるなら、
||| needsOddSwaps の値は、times が奇数のときだけ start と goal で異なる
flipBySwaps : {times : Nat} -> {goal : List Nat} -> Swaps times start goal ->
              needsOddSwaps start = xor (isOdd times) (needsOddSwaps goal)
flipBySwaps Done = sym (xorFalseNeutral (needsOddSwaps goal))
flipBySwaps {times = S n} (Next swap rest) =
  trans (flipBySwap swap) (trans (cong not (flipBySwaps rest)) (notXor (isOdd n) (needsOddSwaps goal)))

||| xor p r と xor q r が等しいなら、p と q は等しい
cancelRight : (p, q, r : Bool) -> xor p r = xor q r -> p = q
cancelRight p q r same = trans (sym (undo p)) (trans (cong (\x => xor x r) same) (undo q))
  where
    ||| xor (xor x r) r は x と等しい
    undo : (x : Bool) -> xor (xor x r) r = x
    undo x = rewrite sym (xorAssociative x r r) in rewrite xorSameFalse r in
             rewrite xorCommutative x False in xorFalseNeutral x

||| 列 start を列 goal にする位置の交換の回数は、どの交換の仕方でも偶奇が同じである
keepParity : {m, n : Nat} -> {goal : List Nat} -> Swaps m start goal -> Swaps n start goal -> isOdd m = isOdd n
keepParity one other =
  cancelRight (isOdd m) (isOdd n) (needsOddSwaps goal) (trans (sym (flipBySwaps one)) (flipBySwaps other))

||| 位置の交換 m 回で start を middle に、n 回で middle を goal にできるなら、m + n 回で start を goal にできる
joinSwaps : Swaps m start middle -> Swaps n middle goal -> Swaps (m + n) start goal
joinSwaps Done rest = rest
joinSwaps (Next swap swaps) rest = Next swap (joinSwaps swaps rest)

||| 番号に重複のない列
data Distinct : List Nat -> Type where
  Nil  : Distinct []
  (::) : All (\y => Not (x = y)) xs -> Distinct xs -> Distinct (x :: xs)

||| 番号 v に、u と w の付け替えを行った結果。u は w に、w は u になり、ほかの番号は変わらない
swapNumber : (u, w, v : Nat) -> Nat
swapNumber u w v = case decEq v u of
  Yes _ => w
  No _  => case decEq v w of
    Yes _ => u
    No _  => v

||| u と w の付け替えで、u は w になる
swapFirst : (u, w : Nat) -> swapNumber u w u = w
swapFirst u w with (decEq u u)
  _ | Yes _ = Refl
  _ | No no = absurd (no Refl)

||| u と w の付け替えで、w は u になる
swapSecond : (u, w : Nat) -> swapNumber u w w = u
swapSecond u w with (decEq w u)
  _ | Yes same = same
  _ | No _ with (decEq w w)
    _ | Yes _ = Refl
    _ | No no = absurd (no Refl)

||| u でも w でもない番号は、u と w の付け替えで変わらない
swapOther : (u, w, v : Nat) -> Not (v = u) -> Not (v = w) -> swapNumber u w v = v
swapOther u w v notU notW with (decEq v u)
  _ | Yes same = absurd (notU same)
  _ | No _ with (decEq v w)
    _ | Yes same = absurd (notW same)
    _ | No _ = Refl

||| u と w の付け替えを 2 回行うと、もとの番号に戻る
swapTwice : (u, w, v : Nat) -> swapNumber u w (swapNumber u w v) = v
swapTwice u w v with (decEq v u)
  _ | Yes same = rewrite same in swapSecond u w
  _ | No notU with (decEq v w)
    _ | Yes same = rewrite same in swapFirst u w
    _ | No notW = swapOther u w v notU notW

||| u と w の付け替えの結果が等しい 2 つの番号は、もとから等しい
swapInjective : (u, w, x, y : Nat) -> swapNumber u w x = swapNumber u w y -> x = y
swapInjective u w x y same =
  trans (sym (swapTwice u w x)) (trans (cong (swapNumber u w) same) (swapTwice u w y))

||| 重複のない列のどの番号に u と w の付け替えを行っても、重複のないままである
mapKeepsDistinct : (u, w : Nat) -> {numbers : List Nat} -> Distinct numbers -> Distinct (map (swapNumber u w) numbers)
mapKeepsDistinct u w [] = []
mapKeepsDistinct u w {numbers = x :: xs} (new :: rest) = go new :: mapKeepsDistinct u w rest
  where
    ||| x が ys のどの番号とも異なるなら、付け替えのあとも、x の結果は ys の番号の結果のどれとも異なる
    go : {ys : List Nat} -> All (\y => Not (x = y)) ys -> All (\y => Not (swapNumber u w x = y)) (map (swapNumber u w) ys)
    go [] = []
    go {ys = y :: _} (no :: nos) = (\same => no (swapInjective u w x y same)) :: go nos

||| 列に a と b があり、a が b より前にある
data HasPair : (a, b : Nat) -> List Nat -> Type where
  MkHasPair : (front, between, back : List Nat) -> HasPair a b (front ++ a :: between ++ b :: back)

||| 列に b があれば、その列は、b より前の部分、b、b より後ろの部分に分けられる
splitAt : {b : Nat} -> {xs : List Nat} -> Elem b xs -> (between : List Nat ** back : List Nat ** xs = between ++ b :: back)
splitAt {xs = b :: back} Here = ([] ** back ** Refl)
splitAt {xs = x :: _} (There later) =
  let (between ** back ** same) = splitAt later in (x :: between ** back ** cong (x ::) same)

||| 異なる 2 つの番号 a と b がどちらも列にあれば、a が b より前にあるか、b が a より前にある
findPair : {a, b : Nat} -> {xs : List Nat} -> Not (a = b) -> Elem a xs -> Elem b xs -> Either (HasPair a b xs) (HasPair b a xs)
findPair different Here Here = absurd (different Refl)
findPair different Here (There inRest) =
  let (between ** back ** same) = splitAt inRest in rewrite same in Left (MkHasPair [] between back)
findPair different (There inRest) Here =
  let (between ** back ** same) = splitAt inRest in rewrite same in Right (MkHasPair [] between back)
findPair {xs = x :: _} different (There one) (There other) = case findPair different one other of
  Left  (MkHasPair front between back) => Left  (MkHasPair (x :: front) between back)
  Right (MkHasPair front between back) => Right (MkHasPair (x :: front) between back)

||| 列のどの番号も p を満たすなら、その列にある a も p を満たす
lookupAll : {0 p : Nat -> Type} -> (front : List Nat) -> All p (front ++ a :: back) -> p a
lookupAll []            (here :: _) = here
lookupAll (_ :: front)  (_ :: rest) = lookupAll front rest

||| 重複のない列では、a より前にある番号はどれも a と異なる
beforeDiffers : (front : List Nat) -> Distinct (front ++ a :: back) -> All (\x => Not (x = a)) front
beforeDiffers [] _ = []
beforeDiffers (x :: front) (new :: rest) = lookupAll front new :: beforeDiffers front rest

||| 重複のない列では、a より後ろにある番号はどれも a と異なる
afterDiffers : (front : List Nat) -> Distinct (front ++ a :: back) -> All (\y => Not (a = y)) back
afterDiffers [] (new :: _) = new
afterDiffers (_ :: front) (_ :: rest) = afterDiffers front rest

||| 重複のない列から前の部分を除いても、重複のないままである
dropFront : (front : List Nat) -> Distinct (front ++ back) -> Distinct back
dropFront [] distinct = distinct
dropFront (_ :: front) (_ :: rest) = dropFront front rest

||| 2 つの列をつないだ列のどの番号も p を満たすなら、前の列のどの番号も p を満たす
takeAll : {0 p : Nat -> Type} -> (front : List Nat) -> All p (front ++ back) -> All p front
takeAll [] _ = []
takeAll (_ :: front) (one :: rest) = one :: takeAll front rest

||| 2 つの列をつないだ列のどの番号も p を満たすなら、後ろの列のどの番号も p を満たす
dropAll : {0 p : Nat -> Type} -> (front : List Nat) -> All p (front ++ back) -> All p back
dropAll [] all = all
dropAll (_ :: front) (_ :: rest) = dropAll front rest

||| 列のどの番号も p を満たすなら、先頭を除いた列のどの番号も p を満たす
dropFirst : {0 p : Nat -> Type} -> All p (x :: xs) -> All p xs
dropFirst (_ :: rest) = rest

||| a も b も含まない列は、どの番号に a と b の付け替えを行っても変わらない
keepUnaffected : (a, b : Nat) -> (xs : List Nat) -> All (\x => Not (x = a)) xs -> All (\x => Not (x = b)) xs ->
                 map (swapNumber a b) xs = xs
keepUnaffected a b [] _ _ = Refl
keepUnaffected a b (x :: xs) (notA :: notAs) (notB :: notBs) =
  rewrite swapOther a b x notA notB in cong (x ::) (keepUnaffected a b xs notAs notBs)

||| 列のどの番号 y も a と異なるという事実を、Not (a = y) の形から Not (y = a) の形に直す
flipAll : {xs : List Nat} -> All (\y => Not (a = y)) xs -> All (\y => Not (y = a)) xs
flipAll [] = []
flipAll (no :: nos) = (\same => no (sym same)) :: flipAll nos

||| 重複のない列のどの番号にも a と b の付け替えを行うと、列の中の a と b の位置を交換した列になる
swapPair : (a, b : Nat) -> (front, between, back : List Nat) -> Distinct (front ++ a :: between ++ b :: back) ->
           map (swapNumber a b) (front ++ a :: between ++ b :: back) = front ++ b :: between ++ a :: back
swapPair a b front between back distinct =
  let afterA    = afterDiffers front distinct
      tail      = dropFront front distinct
      notAfront = beforeDiffers front distinct
      distinct' : Distinct ((front ++ a :: between) ++ b :: back)
                = rewrite sym (appendAssociative front (a :: between) (b :: back)) in distinct
      notB      = beforeDiffers (front ++ a :: between) distinct'
      notBfront = takeAll front notB
      notBetween = dropFirst (dropAll front notB)
      afterB    = afterDiffers (front ++ a :: between) distinct'
      notAbetween = flipAll (takeAll between afterA)
      notAback  = flipAll (dropFirst (dropAll between afterA))
  in rewrite Data.List.mapAppend (swapNumber a b) front (a :: between ++ b :: back) in
     rewrite Data.List.mapAppend (swapNumber a b) between (b :: back) in
     rewrite swapFirst a b in rewrite swapSecond a b in
     rewrite keepUnaffected a b front notAfront notBfront in
     rewrite keepUnaffected a b between notAbetween notBetween in
     rewrite keepUnaffected a b back notAback (flipAll afterB) in Refl

||| u と w の付け替えと、w と u の付け替えは同じである
swapSymmetric : (u, w, v : Nat) -> swapNumber u w v = swapNumber w u v
swapSymmetric u w v with (decEq v u) proof isU
  _ | Yes one with (decEq v w) proof isW
    _ | Yes other = trans (sym other) one
    _ | No _ = rewrite isU in Refl
  _ | No _ with (decEq v w)
    _ | Yes _ = Refl
    _ | No _  = rewrite isU in Refl

||| どの番号でも f と g の値が等しいなら、列のどの番号に f を使っても g を使っても、結果の列は同じである
mapSame : (f, g : Nat -> Nat) -> ((v : Nat) -> f v = g v) -> (xs : List Nat) -> map f xs = map g xs
mapSame f g same [] = Refl
mapSame f g same (x :: xs) = rewrite same x in cong (g x ::) (mapSame f g same xs)

||| 重複のない列で a が b より前にあるなら、列のどの番号にも a と b の付け替えを行うことは、位置の交換 1 回である
swapFound : {a, b : Nat} -> {xs : List Nat} -> Not (a = b) -> Distinct xs -> HasPair a b xs -> Swap xs (map (swapNumber a b) xs)
swapFound different distinct (MkHasPair front between back) =
  let distinct' : Distinct ((front ++ a :: between) ++ b :: back)
                = rewrite sym (appendAssociative front (a :: between) (b :: back)) in distinct
  in rewrite swapPair a b front between back distinct in
     MkSwap front a between b back different
       (takeAll between (afterDiffers front distinct))
       (dropFirst (dropAll front (beforeDiffers (front ++ a :: between) distinct')))

||| 重複のない列に異なる番号 u と w があるなら、列のどの番号にも u と w の付け替えを行うことは、位置の交換 1 回である
swapByNumbers : (u, w : Nat) -> {xs : List Nat} -> Not (u = w) -> Distinct xs -> Elem u xs -> Elem w xs -> Swap xs (map (swapNumber u w) xs)
swapByNumbers u w different distinct hasU hasW = case findPair different hasU hasW of
  Left pair  => swapFound different distinct pair
  Right pair => rewrite mapSame (swapNumber u w) (swapNumber w u) (swapSymmetric u w) xs in
                swapFound (\same => different (sym same)) distinct pair

------------------------------------------------------------
-- 鳩の巣原理
------------------------------------------------------------

||| 列から v を 1 つ除いても、v と異なる x は列に残る
keepElem : {x, v : Nat} -> {xs : List Nat} -> Not (x = v) -> (at : Elem v xs) -> Elem x xs -> Elem x (dropElem xs at)
keepElem different Here Here = absurd (different Refl)
keepElem different Here (There later) = later
keepElem different (There at) Here = Here
keepElem different (There at) (There later) = There (keepElem different at later)

||| 列から 1 つ除くと、長さが 1 減る
dropLength : {xs : List Nat} -> (at : Elem v xs) -> length xs = S (length (dropElem xs at))
dropLength Here = Refl
dropLength {xs = _ :: _ :: _} (There at) = cong S (dropLength at)

||| 重複のない列 xs のどの番号も universe にあり、xs と universe の長さが同じなら、universe のどの番号も xs にある
coverAll : (xs, universe : List Nat) -> Distinct xs -> All (\x => Elem x universe) xs ->
           length xs = length universe -> {u : Nat} -> Elem u universe -> Elem u xs
coverAll [] [] _ _ _ found = absurd found
coverAll [] (_ :: _) _ _ Refl _ impossible
coverAll (x :: xs) universe (new :: distinct) (at :: inside) same {u} found with (decEq u x)
  _ | Yes equal = rewrite equal in Here
  _ | No differs =
    There (coverAll xs (dropElem universe at) distinct (go new inside)
             (injective (trans same (dropLength at))) (keepElem differs at found))
  where
    ||| x と異なり universe にある番号は、universe から x を 1 つ除いた列にもある
    go : {ys : List Nat} -> All (\y => Not (x = y)) ys -> All (\y => Elem y universe) ys -> All (\y => Elem y (dropElem universe at)) ys
    go [] [] = []
    go (no :: nos) (e :: es) = keepElem (\equal => no (sym equal)) at e :: go nos es

||| m == n が False なら、m と n は異なる
useDifferent : (m, n : Nat) -> (m == n) = False -> Not (m = n)
useDifferent m m no Refl = absurd (trans (sym (same m)) no)
  where
    ||| どの自然数 k でも、k == k は True である
    same : (k : Nat) -> (k == k) = True
    same Z     = Refl
    same (S k) = same k

------------------------------------------------------------
-- 番号の入れ替えを続けて行う
------------------------------------------------------------

||| 4 つの番号 p、q、r、s について、p を q に、q を r に、r を s に、s を p に付け替えることを、
||| 2 つの番号の付け替えの列で表したもの
splitRing : List Nat -> List (Nat, Nat)
splitRing [p, q, r, s] = [(r, s), (q, r), (p, q)]
splitRing _            = []

||| 値を変えない関数を列のどの要素に使っても、列は変わらない
mapId : (xs : List a) -> map (\x => x) xs = xs
mapId []        = Refl
mapId (x :: xs) = cong (x ::) (mapId xs)

||| 番号 v に、付け替えの列を先頭から順に行った結果
swapNumbers : List (Nat, Nat) -> Nat -> Nat
swapNumbers []             v = v
swapNumbers ((u, w) :: ss) v = swapNumbers ss (swapNumber u w v)

||| universe のどの番号も列 xs にある
Full : (universe, xs : List Nat) -> Type
Full universe xs = {u : Nat} -> Elem u universe -> Elem u xs

||| u、w、v がどれも列にあるなら、v に u と w の付け替えを行った結果も列にある
swapStays : (u, w, v : Nat) -> {numbers : List Nat} -> Elem u numbers -> Elem w numbers -> Elem v numbers -> Elem (swapNumber u w v) numbers
swapStays u w v hasU hasW hasV with (decEq v u)
  _ | Yes _ = hasW
  _ | No _ with (decEq v w)
    _ | Yes _ = hasU
    _ | No _  = hasV

||| u と w が universe にあるなら、列のどの番号に u と w の付け替えを行っても、universe のどの番号も列にあるままである
mapKeepsFull : (u, w : Nat) -> {universe : List Nat} -> Elem u universe -> Elem w universe -> {xs : List Nat} -> Full universe xs -> Full universe (map (swapNumber u w) xs)
mapKeepsFull u w hasU hasW full {u = v} hasV =
  replace {p = \n => Elem n (map (swapNumber u w) xs)} (swapTwice u w v)
    (elemMap (swapNumber u w) (full (swapStays u w v hasU hasW hasV)))

||| 付け替え (u, w) の u と w が異なり、どちらも universe にある
data Usable : (universe : List Nat) -> (Nat, Nat) -> Type where
  MkUsable : Not (u = w) -> Elem u universe -> Elem w universe -> Usable universe (u, w)

||| 重複がなく universe のどの番号も含む列について、列のどの番号にも Usable な付け替えの列 ss を行うことは、
||| ss の長さと同じ回数の位置の交換である
doSwaps : {universe : List Nat} -> (ss : List (Nat, Nat)) -> All (Usable universe) ss -> {xs : List Nat} -> Distinct xs -> Full universe xs ->
          Swaps (length ss) xs (map (swapNumbers ss) xs)
doSwaps [] _ _ _ = rewrite mapId xs in Done
doSwaps ((u, w) :: ss) (MkUsable different hasU hasW :: usable) distinct full =
  rewrite sym (mapFusion (swapNumbers ss) (swapNumber u w) xs) in
  Next (swapByNumbers u w different distinct (full hasU) (full hasW))
       (doSwaps ss usable (mapKeepsDistinct u w distinct) (mapKeepsFull u w hasU hasW full))

||| 重複のない列のどの番号に付け替えの列を行っても、重複のないままである
listKeepsDistinct : (ss : List (Nat, Nat)) -> {xs : List Nat} -> Distinct xs -> Distinct (map (swapNumbers ss) xs)
listKeepsDistinct [] distinct = rewrite mapId xs in distinct
listKeepsDistinct ((u, w) :: ss) distinct =
  rewrite sym (mapFusion (swapNumbers ss) (swapNumber u w) xs) in listKeepsDistinct ss (mapKeepsDistinct u w distinct)

||| universe のどの番号も含む列のどの番号に Usable な付け替えの列を行っても、universe のどの番号も含むままである
listKeepsFull : {universe : List Nat} -> (ss : List (Nat, Nat)) -> All (Usable universe) ss -> {xs : List Nat} -> Full universe xs -> Full universe (map (swapNumbers ss) xs)
listKeepsFull [] _ full = rewrite mapId xs in full
listKeepsFull ((u, w) :: ss) (MkUsable _ hasU hasW :: usable) full =
  rewrite sym (mapFusion (swapNumbers ss) (swapNumber u w) xs) in listKeepsFull ss usable (mapKeepsFull u w hasU hasW full)

||| elem の計算を途中の値 acc から続けた結果が True なら、acc が True か、n が xs にある
useElemFrom : (n : Nat) -> (acc : Lazy Bool) -> (xs : List Nat) ->
              force (foldl (\found, x => force found || (n == x)) acc xs) = True -> Either (force acc = True) (Elem n xs)
useElemFrom n acc [] yes = Left yes
useElemFrom n acc (x :: xs) yes = case useElemFrom n (force acc || (n == x)) xs yes of
  Right later => Right (There later)
  Left found  => case useOr {p = force acc} found of
    Left before => Left before
    Right same  => Right (rewrite useSame n x same in Here)

||| elem n xs が True なら、n は xs にある
useHas : (n : Nat) -> (xs : List Nat) -> elem n xs = True -> Elem n xs
useHas n xs yes = case useElemFrom n False xs yes of
  Left no     => absurd no
  Right found => found

||| 付け替え (u, w) の u と w が異なり、どちらも universe にあるかどうか
isUsable : (universe : List Nat) -> (Nat, Nat) -> Bool
isUsable universe (u, w) = not ((u == w)) && (elem u universe && elem w universe)

||| 付け替えの列のどれもが isUsable を満たすかどうか
areUsable : (universe : List Nat) -> List (Nat, Nat) -> Bool
areUsable universe []        = True
areUsable universe (s :: ss) = isUsable universe s && areUsable universe ss

||| not p が True なら、p は False である
useNot : {p : Bool} -> not p = True -> p = False
useNot {p = False} _ = Refl
useNot {p = True} no = absurd no

||| areUsable universe ss が True なら、ss のどの付け替えも Usable である
useUsable : (universe : List Nat) -> (ss : List (Nat, Nat)) -> areUsable universe ss = True -> All (Usable universe) ss
useUsable universe [] _ = []
useUsable universe ((u, w) :: ss) yes =
  let this = andLeft yes
      both = andRight {p = not ((u == w))} this
  in MkUsable (useDifferent u w (useNot (andLeft this))) (useHas u universe (andLeft both)) (useHas w universe (andRight {p = elem u universe} both))
     :: useUsable universe ss (andRight {p = isUsable universe (u, w)} yes)

------------------------------------------------------------
-- 標準ライブラリの all と any を、列の要素ごとの事実に直す
------------------------------------------------------------

||| all p xs が True なら、xs のどの要素でも p が True である
export
useAll : (p : a -> Bool) -> (xs : List a) -> all p xs = True -> All (\x => p x = True) xs
useAll p xs yes = snd (go True xs yes)
  where
    ||| all の計算を途中の値 acc から続けた結果が True なら、acc は True で、ys のどの要素でも p が True である
    go : (acc : Lazy Bool) -> (ys : List a) -> force (foldl (\done, y => force done && p y) acc ys) = True ->
         (force acc = True, All (\y => p y = True) ys)
    go acc []        yes = (yes, [])
    go acc (y :: ys) yes =
      let (both, rest) = go (force acc && p y) ys yes
      in (andLeft both, andRight {p = force acc} both :: rest)

||| xs のどの要素でも p が True なら、all p xs は True である
export
allBack : (p : a -> Bool) -> (xs : List a) -> All (\x => p x = True) xs -> all p xs = True
allBack p xs each = go True xs Refl each
  where
    ||| 途中の値 acc が True で、ys のどの要素でも p が True なら、all の計算を続けた結果も True である
    go : (acc : Lazy Bool) -> (ys : List a) -> force acc = True -> All (\y => p y = True) ys ->
         force (foldl (\done, y => force done && p y) acc ys) = True
    go acc []        yes []              = yes
    go acc (y :: ys) yes (this :: later) = go (force acc && p y) ys (rewrite yes in this) later

||| any p xs が False なら、xs のどの要素でも p が False である
useNone : (p : a -> Bool) -> (xs : List a) -> any p xs = False -> All (\x => p x = False) xs
useNone p xs no = snd (go False xs no)
  where
    ||| p || q が False なら、p も q も False である
    neither : {p, q : Bool} -> (p || q) = False -> (p = False, q = False)
    neither {p = False} no = (Refl, no)
    neither {p = True}  no = absurd no
    ||| any の計算を途中の値 acc から続けた結果が False なら、acc は False で、ys のどの要素でも p が False である
    go : (acc : Lazy Bool) -> (ys : List a) -> force (foldl (\found, y => force found || p y) acc ys) = False ->
         (force acc = False, All (\y => p y = False) ys)
    go acc []        no = (no, [])
    go acc (y :: ys) no =
      let (both, rest) = go (force acc || p y) ys no
          (left, right) = neither {p = force acc} both
      in (left, right :: rest)

||| xs のどの要素でも p が False なら、any p xs は False である
noneBack : (p : a -> Bool) -> (xs : List a) -> All (\x => p x = False) xs -> any p xs = False
noneBack p xs = go False xs Refl
  where
    ||| 途中の値 acc が False で、ys のどの要素でも p が False なら、any の計算を続けた結果も False である
    go : (acc : Lazy Bool) -> (ys : List a) -> force acc = False -> All (\y => p y = False) ys ->
         force (foldl (\found, y => force found || p y) acc ys) = False
    go acc []        no []              = no
    go acc (y :: ys) no (this :: later) = go (force acc || p y) ys (rewrite no in this) later

||| xs のどの要素を f で移した値も p を満たすなら、xs にある x を f で移した値も p を満たす
lookupMapped : {0 p : b -> Type} -> (f : a -> b) -> {xs : List a} -> All p (map f xs) -> Elem x xs -> p (f x)
lookupMapped {xs = []}     f _           at            = absurd at
lookupMapped {xs = _ :: _} f (here :: _) Here          = here
lookupMapped {xs = _ :: _} f (_ :: rest) (There later) = lookupMapped f rest later

||| 同じ真偽値が、True と False の両方になることはない
export
falseNotTrue : {p : Bool} -> p = True -> p = False -> Void
falseNotTrue yes no = absurd (trans (sym yes) no)

||| p が True のとき q も True で、q が True のとき p も True なら、p と q は等しい
sameBool : {p, q : Bool} -> (p = True -> q = True) -> (q = True -> p = True) -> p = q
sameBool {p = True}              there _    = sym (there Refl)
sameBool {p = False} {q = True}  _     back = back Refl
sameBool {p = False} {q = False} _     _    = Refl

||| リストの n 番目の要素。0 から数え、リストが短ければ Nothing を返す
findAt : Nat -> List a -> Maybe a
findAt _     []        = Nothing
findAt Z     (x :: _)  = Just x
findAt (S n) (_ :: xs) = findAt n xs

||| 同じ値が 2 つの条件にどちらも合うなら、両方の条件に合う要素がある
findBoth : {0 p, q : a -> Bool} -> (found : Maybe a) -> maybe False p found = True -> maybe False q found = True ->
           (x : a ** (p x = True, q x = True))
findBoth (Just x) yes other = (x ** (yes, other))
findBoth Nothing  yes _     = absurd yes

------------------------------------------------------------
-- ピースの位置についての性質
------------------------------------------------------------

||| ピースの各シールがその面を向いたまま、ピースがルービックキューブにはまる
Placeable : Piece piece => Facing {piece} -> Type
Placeable facing = isPlaceable {piece} facing = True

||| はまるピースのどの Facing も条件に合うか
holdsOnPlaceable : Piece piece => (Facing {piece} -> Bool) -> Bool
holdsOnPlaceable p = holdsOnAllFacings {piece} (\facing => not (isPlaceable {piece} facing) || p facing)

||| はまるピースのすべての Facing で成り立つと確かめた条件は、はまるピースのどの Facing でも成り立つ
usePlaceable : Piece piece => (p : Facing {piece} -> Bool) -> holdsOnPlaceable {piece} p = True ->
               (facing : Facing {piece}) -> Placeable {piece} facing -> p facing = True
usePlaceable p yes facing valid =
  useImplied valid (useAllFacings {piece} (\other => not (isPlaceable {piece} other) || p other) yes facing)

||| d と e が同じ位置にあれば、e と d も同じ位置にある
export
swapPositions : Piece piece => (d, e : Facing {piece}) -> isSamePosition {piece} d e = True -> isSamePosition {piece} e d = True
swapPositions d e same = joinPositions {piece} d e d same (samePositionSelf {piece} d)

||| すべてのピースの Facing を並べたリストの長さは、どの Configuration でも同じである
sameLength : (0 piece : Type) -> Piece piece => (c, d : Configuration) -> length (facings {piece} c) = length (facings {piece} d)
sameLength piece c d = trans (lengthMap {f = \one => facingOf {piece} one c} (allPieces {piece}))
                             (sym (lengthMap {f = \one => facingOf {piece} one d} (allPieces {piece})))

||| 面を回したあとのピースの Facing のリストは、回す前のリストのどの Facing も quarterTurn で移したものである
facingsAfterTurn : (0 piece : Type) -> Piece piece => (face : Face) -> (config : Configuration) ->
                   facings {piece} (turnFace face config) = map (quarterTurn {piece} face) (facings {piece} config)
facingsAfterTurn piece face config = go allPieces
  where
    ||| ones のどのピースの Facing も、面を回すと quarterTurn で移る
    go : (ones : List piece) -> map (\one => facingOf {piece} one (turnFace face config)) ones
           = map (quarterTurn {piece} face) (map (\one => facingOf {piece} one config) ones)
    go []            = Refl
    go (one :: ones) = cong2 (::) (facingAfterTurn face one config) (go ones)

||| 面を反時計回りに 90 度回したとき、ピースが順に移っていく 4 か所の位置。最後の位置のピースは先頭の位置へ移る
ring : (0 piece : Type) -> Piece piece => Face -> List (Facing {piece})
ring piece face = go (facings {piece} Configuration.solved)
  where
    ||| 面を回すと位置が変わる最初のピースを探し、それが移っていく 4 か所を並べる
    go : List (Facing {piece}) -> List (Facing {piece})
    go []              = []
    go (first :: rest) = if isSamePosition {piece} first (quarterTurn {piece} face first) then go rest else
      map (\n => repeatTurn n (quarterTurn {piece} face) first) [0, 1, 2, 3]

------------------------------------------------------------
-- エッジピースのシールの番号
------------------------------------------------------------

||| face を反時計回りに 90 度回したときの、シールの位置の番号の変わり方を、2 つの番号の付け替えの列で表したもの
stickerSwaps : Face -> List (Nat, Nat)
stickerSwaps face = splitRing (map numberSticker (ring EdgePiece face)) ++ splitRing (map (numberSticker . swap) (ring EdgePiece face))

||| 面を回すと、シールの番号が stickerSwaps のとおりに入れ替わるか
isStickerTurnSwap : Face -> EdgeFacing -> Bool
isStickerTurnSwap face e = numberSticker (rotateEdge face e) == swapNumbers (stickerSwaps face) (numberSticker e)

||| シールの位置 e の番号に stickerSwaps の付け替えを行うと、面を反時計回りに 90 度回したあとの位置の番号になる
stickerTurned : (face : Face) -> (e : EdgeFacing) -> numberSticker (rotateEdge face e) = swapNumbers (stickerSwaps face) (numberSticker e)
stickerTurned face e = useSame _ _ (useAllFacings {piece = EdgePiece} (isStickerTurnSwap face)
  (useAllFaces (\f => holdsOnAllFacings {piece = EdgePiece} (isStickerTurnSwap f)) Refl face) e)

||| 面を反時計回りに 90 度回す前と後のどちらでシールを書く順を入れ替えても、エッジピースの Facing は同じになる
turnFlipped : (face : Face) -> (e : EdgeFacing) -> swap (rotateEdge face e) = rotateEdge face (swap e)
turnFlipped face (a, b) with (face == a) | (face == b)
  _ | True  | True  = Refl
  _ | True  | False = Refl
  _ | False | True  = Refl
  _ | False | False = Refl

||| 面を反時計回りに 90 度回したあとのシールの番号の列は、回す前の列のどの番号にも stickerSwaps の付け替えを行った列と等しい
stickersTurned : (face : Face) -> (es : List EdgeFacing) ->
                 numberStickers (map (rotateEdge face) es) = map (swapNumbers (stickerSwaps face)) (numberStickers es)
stickersTurned face [] = Refl
stickersTurned face (e :: es) =
  rewrite stickerTurned face e in
  rewrite turnFlipped face e in
  rewrite stickerTurned face (swap e) in
  rewrite stickersTurned face es in Refl

||| stickerSwaps のどの付け替えも、solved でのシールの番号の中で Usable である
stickerSwapsUsable : (face : Face) -> All (Usable WellFormed.allStickers) (stickerSwaps face)
stickerSwapsUsable face = useUsable allStickers (stickerSwaps face) (useAllFaces (\f => areUsable allStickers (stickerSwaps f)) Refl face)

||| stickerSwaps の付け替えは、どの面でも 6 個である
sixSwaps : (face : Face) -> length (stickerSwaps face) = 6
sixSwaps face = useSame _ _ (useAllFaces (\f => length (stickerSwaps f) == 6) Refl face)

||| はまるエッジピースを裏返しても、はまるか
isPlaceableWhenFlipped : EdgeFacing -> Bool
isPlaceableWhenFlipped e = isPlaceable {piece = EdgePiece} (swap e)

||| はまるエッジピースを裏返しても、はまる
flippedPlaceable : (e : EdgeFacing) -> Placeable {piece = EdgePiece} e -> Placeable {piece = EdgePiece} (swap e)
flippedPlaceable = usePlaceable {piece = EdgePiece} isPlaceableWhenFlipped Refl

||| エッジピースを裏返しても、位置は変わらない
flippedPosition : (e : EdgeFacing) -> isSamePosition {piece = EdgePiece} e (swap e) = True
flippedPosition = useAllFacings {piece = EdgePiece} (\e => isSamePosition {piece = EdgePiece} e (swap e)) Refl

||| シールの番号から位置を求めると、もとの位置に戻るか
isFoundByStickerNumber : EdgeFacing -> Bool
isFoundByStickerNumber e = maybe False (== e) (findAt (numberSticker e) (listStickerPositions (facings {piece = EdgePiece} Configuration.solved)))

||| はまる 2 個のエッジピースで、先に書いたシールの番号が等しいなら、Facing も等しい
sameSticker : (d, e : EdgeFacing) -> Placeable {piece = EdgePiece} d -> Placeable {piece = EdgePiece} e -> numberSticker d = numberSticker e -> d = e
sameSticker d e validD validE same =
  let (x ** (one, other)) = findBoth {p = (== d), q = (== e)} _
        (usePlaceable {piece = EdgePiece} isFoundByStickerNumber Refl d validD)
        (replace {p = \n => maybe False (== e) (findAt n (listStickerPositions (facings {piece = EdgePiece} Configuration.solved))) = True} (sym same)
          (usePlaceable {piece = EdgePiece} isFoundByStickerNumber Refl e validE))
  in trans (sym (useSameFacing {piece = EdgePiece} x d one)) (useSameFacing {piece = EdgePiece} x e other)

||| 別の位置にあるエッジピース d と e について、d と同じ位置のシール x と、e と同じ位置のシール y は、番号が異なる
stickersApart : (d, e, x, y : EdgeFacing) -> isSamePosition {piece = EdgePiece} d e = False ->
                Placeable {piece = EdgePiece} x -> Placeable {piece = EdgePiece} y ->
                isSamePosition {piece = EdgePiece} d x = True -> isSamePosition {piece = EdgePiece} e y = True ->
                Not (numberSticker x = numberSticker y)
stickersApart d e x y different validX validY atD atE same =
  let equal = sameSticker x y validX validY same
      atE'  = replace {p = \z => isSamePosition {piece = EdgePiece} e z = True} (sym equal) atE
  in falseNotTrue (joinPositions {piece = EdgePiece} x d e (swapPositions {piece = EdgePiece} d x atD) (swapPositions {piece = EdgePiece} e x atE')) different

||| エッジピースの 2 枚のシールの番号が違うか
hasDistinctNumbers : EdgeFacing -> Bool
hasDistinctNumbers e = not (numberSticker e == numberSticker (swap e))

||| はまるエッジピースでは、2 枚のシールの番号が異なる
ownApart : (e : EdgeFacing) -> Placeable {piece = EdgePiece} e -> Not (numberSticker e = numberSticker (swap e))
ownApart e valid = useDifferent _ _ (useNot (usePlaceable {piece = EdgePiece} hasDistinctNumbers Refl e valid))

||| エッジピース d が es のどのピースとも別の位置にあれば、d と同じ位置のシール x の番号は、es のどのシールの番号とも異なる
stickerNew : (d, x : EdgeFacing) -> Placeable {piece = EdgePiece} x -> isSamePosition {piece = EdgePiece} d x = True ->
             (es : List EdgeFacing) -> All (Placeable {piece = EdgePiece}) es -> All (\e => isSamePosition {piece = EdgePiece} d e = False) es ->
             All (\n => Not (numberSticker x = n)) (numberStickers es)
stickerNew d x validX atD [] _ _ = []
stickerNew d x validX atD (e :: es) (valid :: valids) (no :: nos) =
  stickersApart d e x e no validX valid atD (samePositionSelf {piece = EdgePiece} e)
    :: stickersApart d e x (swap e) no validX (flippedPlaceable e valid) atD (flippedPosition e)
    :: stickerNew d x validX atD es valids nos

||| どのエッジピースもはまり、位置に重複がなければ、シールの番号にも重複がない
stickersDistinct : (es : List EdgeFacing) -> All (Placeable {piece = EdgePiece}) es -> hasNoDuplicates {piece = EdgePiece} es = True ->
                   Distinct (numberStickers es)
stickersDistinct [] _ _ = []
stickersDistinct (e :: es) (valid :: valids) yes =
  let new = useNone (isSamePosition {piece = EdgePiece} e) es (useNot (andLeft yes))
  in (ownApart e valid :: stickerNew e e valid (samePositionSelf {piece = EdgePiece} e) es valids new)
       :: stickerNew e (swap e) (flippedPlaceable e valid) (flippedPosition e) es valids new
       :: stickersDistinct es valids (andRight {p = not (any (isSamePosition {piece = EdgePiece} e) es)} yes)

||| シールの番号が、solved で使う番号のどれかであるか
hasStickerNumber : EdgeFacing -> Bool
hasStickerNumber e = elem (numberSticker e) allStickers

||| はまるエッジピースでは、先に書いたシールの番号が、solved で使う番号のどれかである
stickerKnown : (e : EdgeFacing) -> Placeable {piece = EdgePiece} e -> Elem (numberSticker e) WellFormed.allStickers
stickerKnown e valid = useHas _ _ (usePlaceable {piece = EdgePiece} hasStickerNumber Refl e valid)

||| どのエッジピースもはまるなら、どのシールの番号も、solved で使う番号のどれかである
stickersKnown : (es : List EdgeFacing) -> All (Placeable {piece = EdgePiece}) es -> All (\n => Elem n WellFormed.allStickers) (numberStickers es)
stickersKnown [] _ = []
stickersKnown (e :: es) (valid :: valids) =
  stickerKnown e valid :: stickerKnown (swap e) (flippedPlaceable e valid) :: stickersKnown es valids

||| 自然数を 2 倍した数
double : Nat -> Nat
double Z = Z
double (S n) = S (S (double n))

||| シールの番号の列の長さは、エッジピースの個数の 2 倍である
stickersLength : (es : List EdgeFacing) -> length (numberStickers es) = double (length es)
stickersLength [] = Refl
stickersLength (e :: es) = cong (S . S) (stickersLength es)

------------------------------------------------------------
-- ピースの番号
------------------------------------------------------------

||| solved で使うピースの番号の列
allNumbers : (0 piece : Type) -> Piece piece => List Nat
allNumbers piece = numberPieces {piece} (facings {piece} Configuration.solved)

||| 面を反時計回りに 90 度回したときの、ピースの番号の変わり方を、2 つの番号の付け替えの列で表したもの
pieceSwaps : (0 piece : Type) -> Piece piece => Face -> List (Nat, Nat)
pieceSwaps piece face = splitRing (map (numberPiece {piece}) (ring piece face))

||| 面を回すと、ピースの番号が pieceSwaps のとおりに入れ替わるか
isPieceTurnSwap : Piece piece => Face -> Facing {piece} -> Bool
isPieceTurnSwap face facing =
  numberPiece {piece} (quarterTurn {piece} face facing) == swapNumbers (pieceSwaps piece face) (numberPiece {piece} facing)

||| ピースの番号から位置を求めると、もとの位置に戻るか
isFoundByPieceNumber : Piece piece => Facing {piece} -> Bool
isFoundByPieceNumber facing =
  maybe False (\there => isSamePosition {piece} there facing) (findAt (numberPiece {piece} facing) (facings {piece} Configuration.solved))

||| ピースの番号が、solved で使う番号のどれかであるか
hasPieceNumber : Piece piece => Facing {piece} -> Bool
hasPieceNumber facing = elem (numberPiece {piece} facing) (allNumbers piece)

||| ピースの番号について、型検査のときにすべての場合を計算して確かめる事実
interface Piece piece => Numbered piece where
  ||| どの面を回しても、はまるピースの番号は pieceSwaps のとおりに入れ替わる
  turnsAreSwaps : holdsOnAllFaces (\face => holdsOnPlaceable {piece} (isPieceTurnSwap {piece} face)) = True
  ||| はまるピースの番号から位置を求めると、もとの位置に戻る
  numbersFound : holdsOnPlaceable {piece} (isFoundByPieceNumber {piece}) = True
  ||| はまるピースの番号は、solved で使う番号のどれかである
  numbersKnown : holdsOnPlaceable {piece} (hasPieceNumber {piece}) = True
  ||| どの面でも、pieceSwaps の付け替えは、solved で使う番号の中で行う
  swapsUsable : holdsOnAllFaces (\face => areUsable (allNumbers piece) (pieceSwaps piece face)) = True
  ||| どの面でも、pieceSwaps の付け替えは 3 個である
  threeSwaps : holdsOnAllFaces (\face => length (pieceSwaps piece face) == 3) = True

||| エッジピースの番号についての事実
Numbered EdgePiece where
  turnsAreSwaps = Refl
  numbersFound  = Refl
  numbersKnown  = Refl
  swapsUsable   = Refl
  threeSwaps    = Refl

||| コーナーピースの番号についての事実
Numbered CornerPiece where
  turnsAreSwaps = Refl
  numbersFound  = Refl
  numbersKnown  = Refl
  swapsUsable   = Refl
  threeSwaps    = Refl

||| 面を反時計回りに 90 度回したあとのピースの番号の列は、回す前の列のどの番号にも pieceSwaps の付け替えを行った列と等しい
numbersTurned : Numbered piece => (face : Face) -> (xs : List (Facing {piece})) -> All (Placeable {piece}) xs ->
                numberPieces {piece} (map (quarterTurn {piece} face) xs) = map (swapNumbers (pieceSwaps piece face)) (numberPieces {piece} xs)
numbersTurned face [] _ = Refl
numbersTurned face (x :: xs) (valid :: valids) = cong2 (::)
  (useSame _ _ (usePlaceable {piece} (isPieceTurnSwap {piece} face)
    (useAllFaces (\f => holdsOnPlaceable {piece} (isPieceTurnSwap {piece} f)) (turnsAreSwaps {piece}) face) x valid))
  (numbersTurned {piece} face xs valids)

||| pieceSwaps のどの付け替えも、solved で使う番号の中で Usable である
pieceSwapsUsable : (0 piece : Type) -> Numbered piece => (face : Face) -> All (Usable (allNumbers piece)) (pieceSwaps piece face)
pieceSwapsUsable piece face = useUsable (allNumbers piece) (pieceSwaps piece face)
  (useAllFaces (\f => areUsable (allNumbers piece) (pieceSwaps piece f)) (swapsUsable {piece}) face)

||| はまる 2 個のピースが別の位置にあれば、番号も異なる
piecesApart : Numbered piece => (d, e : Facing {piece}) -> Placeable {piece} d -> Placeable {piece} e ->
              isSamePosition {piece} d e = False -> Not (numberPiece {piece} d = numberPiece {piece} e)
piecesApart d e validD validE different same =
  let (x ** (one, other)) = findBoth {p = \x => isSamePosition {piece} x d, q = \x => isSamePosition {piece} x e} _
        (usePlaceable {piece} (isFoundByPieceNumber {piece}) (numbersFound {piece}) d validD)
        (replace {p = \n => maybe False (\there => isSamePosition {piece} there e) (findAt n (facings {piece} Configuration.solved)) = True} (sym same)
          (usePlaceable {piece} (isFoundByPieceNumber {piece}) (numbersFound {piece}) e validE))
  in falseNotTrue (joinPositions {piece} x d e one other) different

||| 同じ位置にある 2 個のピースは、番号も同じである
export
sameNumber : Piece piece => (d, e : Facing {piece}) -> isSamePosition {piece} d e = True -> numberPiece {piece} d = numberPiece {piece} e
sameNumber d e same = go (facings {piece} Configuration.solved)
  where
    ||| d と同じ位置にあるかどうかと、e と同じ位置にあるかどうかは、どのピースでも一致する
    agree : (x : Facing {piece}) -> isSamePosition {piece} d x = isSamePosition {piece} e x
    agree x = sameBool (joinPositions {piece} d e x same) (joinPositions {piece} e d x (swapPositions {piece} d e same))
    ||| d と同じ位置にあるピースが最初に現れる番号と、e と同じ位置にあるピースが最初に現れる番号は等しい
    go : (xs : List (Facing {piece})) -> findNumber (isSamePosition {piece} d) xs = findNumber (isSamePosition {piece} e) xs
    go []        = Refl
    go (x :: xs) with (isSamePosition {piece} d x) proof here
      _ | True  = rewrite trans (sym (agree x)) here in Refl
      _ | False = rewrite trans (sym (agree x)) here in cong S (go xs)

||| どのピースもはまり、位置に重複がなければ、番号にも重複がない
numbersDistinct : Numbered piece => (xs : List (Facing {piece})) -> All (Placeable {piece}) xs -> hasNoDuplicates {piece} xs = True ->
                  Distinct (numberPieces {piece} xs)
numbersDistinct [] _ _ = []
numbersDistinct (x :: xs) (valid :: valids) yes =
  go xs valids (useNone (isSamePosition {piece} x) xs (useNot (andLeft yes)))
    :: numbersDistinct {piece} xs valids (andRight {p = not (any (isSamePosition {piece} x) xs)} yes)
  where
    ||| ys のどのピースも x と別の位置にあるなら、どれも x と番号が異なる
    go : (ys : List (Facing {piece})) -> All (Placeable {piece}) ys -> All (\y => isSamePosition {piece} x y = False) ys ->
         All (\n => Not (numberPiece {piece} x = n)) (numberPieces {piece} ys)
    go [] _ _ = []
    go (y :: ys) (validY :: valids) (no :: nos) = piecesApart {piece} x y valid validY no :: go ys valids nos

||| ピースの番号に重複がなければ、位置にも重複がない
numbersToPositions : Piece piece => (xs : List (Facing {piece})) -> Distinct (numberPieces {piece} xs) -> hasNoDuplicates {piece} xs = True
numbersToPositions [] _ = Refl
numbersToPositions (x :: xs) (new :: distinct) =
  rewrite noneBack (isSamePosition {piece} x) xs (go xs new) in numbersToPositions {piece} xs distinct
  where
    ||| ys のどのピースも x と番号が異なるなら、どれも x と別の位置にある
    go : (ys : List (Facing {piece})) -> All (\n => Not (numberPiece {piece} x = n)) (numberPieces {piece} ys) ->
         All (\y => isSamePosition {piece} x y = False) ys
    go [] _ = []
    go (y :: ys) (differs :: later) with (isSamePosition {piece} x y) proof same
      _ | True  = absurd (differs (sameNumber {piece} x y same))
      _ | False = same :: go ys later

||| どのピースもはまるなら、どのピースの番号も、solved で使う番号のどれかである
allKnown : Numbered piece => (xs : List (Facing {piece})) -> All (Placeable {piece}) xs -> All (\n => Elem n (allNumbers piece)) (numberPieces {piece} xs)
allKnown [] _ = []
allKnown (x :: xs) (valid :: valids) =
  useHas _ _ (usePlaceable {piece} (hasPieceNumber {piece}) (numbersKnown {piece}) x valid) :: allKnown {piece} xs valids

------------------------------------------------------------
-- 面を反時計回りに 90 度回しても、どのピースもはまり、位置に重複がないこと
------------------------------------------------------------

||| どのピースもはまり、位置に重複がない
Filled : (0 piece : Type) -> Piece piece => Configuration -> Type
Filled piece config = (all (isPlaceable {piece}) (facings {piece} config) = True, hasNoDuplicates {piece} (facings {piece} config) = True)

||| すべてのピースが、solved で使う位置のそれぞれに 1 個ずつある。
||| ピースの番号の列に重複がなく、solved で使うどの番号も含むことで表す
record Arranged (piece : Type) {auto p : Piece piece} (xs : List (Facing {piece})) where
  constructor MkArranged
  placeable : All (Placeable {piece}) xs
  distinct  : Distinct (numberPieces {piece} xs)
  full      : Full (allNumbers piece) (numberPieces {piece} xs)

||| Filled を満たす Configuration は、Arranged を満たす
arrange : (0 piece : Type) -> Numbered piece => (config : Configuration) -> Filled piece config -> Arranged piece (facings {piece} config)
arrange piece config (fit, once) =
  let valids = useAll (isPlaceable {piece}) (facings {piece} config) fit
      distinct = numbersDistinct {piece} (facings {piece} config) valids once
  in MkArranged valids distinct (coverAll _ (allNumbers piece) distinct (allKnown {piece} (facings {piece} config) valids)
       (trans (lengthMap {f = numberPiece {piece}} (facings {piece} config))
         (trans (sameLength piece config Configuration.solved) (sym (lengthMap {f = numberPiece {piece}} (facings {piece} Configuration.solved))))))

||| 面を反時計回りに 90 度回しても、Filled のままである
quarterKeepsFilled : (0 piece : Type) -> Numbered piece => (face : Face) -> (config : Configuration) -> Filled piece config -> Filled piece (turnFace face config)
quarterKeepsFilled piece face config filled =
  let arranged = arrange piece config filled
  in rewrite facingsAfterTurn piece face config in
     (allBack _ _ (go _ arranged.placeable),
      numbersToPositions {piece} (map (quarterTurn {piece} face) (facings {piece} config))
        (rewrite numbersTurned {piece} face (facings {piece} config) arranged.placeable in listKeepsDistinct (pieceSwaps piece face) arranged.distinct))
  where
    ||| どのピースもはまるなら、面を回したあともどのピースもはまる
    go : (xs : List (Facing {piece})) -> All (Placeable {piece}) xs -> All (Placeable {piece}) (map (quarterTurn {piece} face) xs)
    go []        _                 = []
    go (x :: xs) (valid :: valids) = staysPlaceable {piece} face x valid :: go xs valids

||| 面を反時計回りに 90 度回す前と後のピースの番号の列は、位置の交換 3 回で移る
quarterIsThreeSwaps : (0 piece : Type) -> Numbered piece => (face : Face) -> (config : Configuration) -> Filled piece config ->
                      Swaps 3 (numberPieces {piece} (facings {piece} config)) (numberPieces {piece} (facings {piece} (turnFace face config)))
quarterIsThreeSwaps piece face config filled =
  let arranged = arrange piece config filled
      three = useSame _ _ (useAllFaces (\f => length (pieceSwaps piece f) == 3) (threeSwaps {piece}) face)
  in rewrite facingsAfterTurn piece face config in
     rewrite numbersTurned {piece} face (facings {piece} config) arranged.placeable in
     replace {p = \n => Swaps n (numberPieces {piece} (facings {piece} config))
                          (map (swapNumbers (pieceSwaps piece face)) (numberPieces {piece} (facings {piece} config)))} three
       (doSwaps (pieceSwaps piece face) (pieceSwapsUsable piece face) arranged.distinct (arranged.full))

||| 面を反時計回りに 90 度回す前と後のシールの番号の列は、位置の交換 6 回で移る
quarterIsSixSwaps : (face : Face) -> (config : Configuration) -> Filled EdgePiece config ->
                    Swaps 6 (numberStickers (facings {piece = EdgePiece} config)) (numberStickers (facings {piece = EdgePiece} (turnFace face config)))
quarterIsSixSwaps face config (fit, once) =
  let edges    = facings {piece = EdgePiece} config
      valids   = useAll (isPlaceable {piece = EdgePiece}) (facings {piece = EdgePiece} config) fit
      distinct = stickersDistinct (facings {piece = EdgePiece} config) valids once
      full : Full WellFormed.allStickers (numberStickers (facings {piece = EdgePiece} config))
           = coverAll _ allStickers distinct (stickersKnown (facings {piece = EdgePiece} config) valids) (stickersLength (facings {piece = EdgePiece} config))
  in replace {p = \es => Swaps 6 (numberStickers (facings {piece = EdgePiece} config)) (numberStickers es)} (sym (facingsAfterTurn EdgePiece face config)) $
     rewrite stickersTurned face (facings {piece = EdgePiece} config) in
     replace {p = \n => Swaps n (numberStickers (facings {piece = EdgePiece} config))
                          (map (swapNumbers (stickerSwaps face)) (numberStickers (facings {piece = EdgePiece} config)))} (sixSwaps face)
       (doSwaps (stickerSwaps face) (stickerSwapsUsable face) distinct (full))

------------------------------------------------------------
-- 面を反時計回りに 90 度回しても、ひねりの数の合計を 3 で割った余りが変わらないこと
------------------------------------------------------------

||| 3 で割った余りどうしの足し算は、2 つを入れ替えても結果が同じである
addSwap : (a, b : Fin 3) -> addTwist a b = addTwist b a
addSwap FZ           FZ           = Refl
addSwap FZ           (FS FZ)      = Refl
addSwap FZ           (FS (FS FZ)) = Refl
addSwap (FS FZ)      FZ           = Refl
addSwap (FS FZ)      (FS FZ)      = Refl
addSwap (FS FZ)      (FS (FS FZ)) = Refl
addSwap (FS (FS FZ)) FZ           = Refl
addSwap (FS (FS FZ)) (FS FZ)      = Refl
addSwap (FS (FS FZ)) (FS (FS FZ)) = Refl

||| 3 で割った余りを 3 つ足すとき、前の 2 つから足しても後ろの 2 つから足しても、結果は同じである
addGroup : (a, b, c : Fin 3) -> addTwist a (addTwist b c) = addTwist (addTwist a b) c
addGroup FZ b c = Refl
addGroup (FS FZ)      FZ           FZ           = Refl
addGroup (FS FZ)      FZ           (FS FZ)      = Refl
addGroup (FS FZ)      FZ           (FS (FS FZ)) = Refl
addGroup (FS FZ)      (FS FZ)      FZ           = Refl
addGroup (FS FZ)      (FS FZ)      (FS FZ)      = Refl
addGroup (FS FZ)      (FS FZ)      (FS (FS FZ)) = Refl
addGroup (FS FZ)      (FS (FS FZ)) FZ           = Refl
addGroup (FS FZ)      (FS (FS FZ)) (FS FZ)      = Refl
addGroup (FS FZ)      (FS (FS FZ)) (FS (FS FZ)) = Refl
addGroup (FS (FS FZ)) FZ           FZ           = Refl
addGroup (FS (FS FZ)) FZ           (FS FZ)      = Refl
addGroup (FS (FS FZ)) FZ           (FS (FS FZ)) = Refl
addGroup (FS (FS FZ)) (FS FZ)      FZ           = Refl
addGroup (FS (FS FZ)) (FS FZ)      (FS FZ)      = Refl
addGroup (FS (FS FZ)) (FS FZ)      (FS (FS FZ)) = Refl
addGroup (FS (FS FZ)) (FS (FS FZ)) FZ           = Refl
addGroup (FS (FS FZ)) (FS (FS FZ)) (FS FZ)      = Refl
addGroup (FS (FS FZ)) (FS (FS FZ)) (FS (FS FZ)) = Refl

||| 3 で割った余りを並べた列の合計
addUp : List (Fin 3) -> Fin 3
addUp = foldr addTwist 0

||| 4 つの余りを 2 つずつ組にして足すとき、2 番目と 3 番目を入れ替えても、結果は同じである
addPairs : (a, b, c, d : Fin 3) -> addTwist (addTwist a b) (addTwist c d) = addTwist (addTwist a c) (addTwist b d)
addPairs a b c d =
  rewrite sym (addGroup a b (addTwist c d)) in
  rewrite addGroup b c d in
  rewrite addSwap b c in
  rewrite sym (addGroup c b d) in
  addGroup a c (addTwist b d)

||| 3 つの余りを足すとき、1 番目と 2 番目を入れ替えても、結果は同じである
moveToFront : (a, b, c : Fin 3) -> addTwist a (addTwist b c) = addTwist b (addTwist a c)
moveToFront a b c = rewrite addGroup a b c in rewrite addSwap a b in sym (addGroup b a c)

||| 番号の列の各番号に g を使った値の合計は、列にある x の値と、x を 1 つ除いた列での合計との和である
takeOut : (g : Nat -> Fin 3) -> {x : Nat} -> {xs : List Nat} -> (at : Elem x xs) ->
          addUp (map g xs) = addTwist (g x) (addUp (map g (dropElem xs at)))
takeOut g Here = Refl
takeOut g {xs = y :: _ :: _} (There at) = rewrite takeOut g at in moveToFront (g y) (g x) _

||| 重複のない列 xs のどの番号も universe にあり、長さが同じなら、各番号に g を使った値の合計は xs と universe で等しい
sameTotal : (g : Nat -> Fin 3) -> (xs, universe : List Nat) -> Distinct xs -> All (\x => Elem x universe) xs ->
            length xs = length universe -> addUp (map g xs) = addUp (map g universe)
sameTotal g [] [] _ _ _ = Refl
sameTotal g [] (_ :: _) _ _ Refl impossible
sameTotal g (x :: xs) universe (new :: distinct) (at :: inside) same =
  rewrite takeOut g at in
  cong (addTwist (g x)) (sameTotal g xs (dropElem universe at) distinct (go new inside) (injective (trans same (dropLength at))))
  where
    ||| x と異なり universe にある番号は、universe から x を 1 つ除いた列にもある
    go : {ys : List Nat} -> All (\y => Not (x = y)) ys -> All (\y => Elem y universe) ys -> All (\y => Elem y (dropElem universe at)) ys
    go [] [] = []
    go (no :: nos) (e :: es) = keepElem (\equal => no (sym equal)) at e :: go nos es

||| universe のどの番号も xs にあるという事実を、All の形に直す
allFull : (universe : List Nat) -> {xs : List Nat} -> ((u : Nat) -> Elem u universe -> Elem u xs) -> All (\u => Elem u xs) universe
allFull [] _ = []
allFull (u :: us) found = found u Here :: allFull us (\v, later => found v (There later))

||| 面を反時計回りに 90 度回したとき、番号 n の位置にあるコーナーピースのひねりの数が増える量
shiftTwist : (face : Face) -> (n : Nat) -> Fin 3
shiftTwist face n = maybe 0 (measureTwist . rotateCorner face) (findAt n (facings {piece = CornerPiece} Configuration.solved))

||| 面を回したときのひねりの数の増え方が、ピースの位置だけで決まるか
isTwistSetByPosition : Face -> CornerFacing -> Bool
isTwistSetByPosition face c =
  finToNat (measureTwist (rotateCorner face c)) == finToNat (addTwist (shiftTwist face (numberPiece {piece = CornerPiece} c)) (measureTwist c))

||| 自然数に直して等しい、3 で割った余りどうしは、等しい
sameTwist : (a, b : Fin 3) -> (finToNat a == finToNat b) = True -> a = b
sameTwist a b yes = trans (sym (back a)) (trans (cong fromNumber (useSame _ _ yes)) (back b))
  where
    ||| 自然数を 3 で割った余りの型に直す。0 と 1 はそのまま、2 以上の数は 2 にする
    fromNumber : Nat -> Fin 3
    fromNumber 0 = 0
    fromNumber 1 = 1
    fromNumber _ = 2
    ||| 3 で割った余りを自然数に直してから fromNumber で戻すと、もとの余りになる
    back : (x : Fin 3) -> fromNumber (finToNat x) = x
    back FZ           = Refl
    back (FS FZ)      = Refl
    back (FS (FS FZ)) = Refl

||| はまるコーナーピースを、面を反時計回りに 90 度回して動かすと、ひねりの数は、ピースの位置だけで決まる量だけ増える
twistTurned : (face : Face) -> (c : CornerFacing) -> Placeable {piece = CornerPiece} c ->
              measureTwist (rotateCorner face c) = addTwist (shiftTwist face (numberPiece {piece = CornerPiece} c)) (measureTwist c)
twistTurned face c valid = sameTwist _ _ (usePlaceable {piece = CornerPiece} (isTwistSetByPosition face)
  (useAllFaces (\f => holdsOnPlaceable {piece = CornerPiece} (isTwistSetByPosition f)) Refl face) c valid)

||| 面を反時計回りに 90 度回したとき、8 か所での shiftTwist の量の合計を 3 で割った余りは 0 である
shiftsCancel : (face : Face) -> addUp (map (shiftTwist face) (allNumbers CornerPiece)) = 0
shiftsCancel U = Refl
shiftsCancel D = Refl
shiftsCancel R = Refl
shiftsCancel L = Refl
shiftsCancel F = Refl
shiftsCancel B = Refl

||| 面を反時計回りに 90 度回したあとのひねりの数の合計は、回す前の合計に、各ピースの位置での shiftTwist の量の合計を足したものである
splitShifts : (face : Face) -> (cs : List CornerFacing) -> All (Placeable {piece = CornerPiece}) cs ->
              addUp (map WellFormed.measureTwist (map (rotateCorner face) cs)) =
              addTwist (addUp (map (shiftTwist face) (numberPieces {piece = CornerPiece} cs))) (addUp (map WellFormed.measureTwist cs))
splitShifts face [] _ = Refl
splitShifts face (c :: cs) (valid :: valids) =
  rewrite twistTurned face c valid in rewrite splitShifts face cs valids in
  addPairs (shiftTwist face (numberPiece {piece = CornerPiece} c)) (measureTwist c)
           (addUp (map (shiftTwist face) (numberPieces {piece = CornerPiece} cs))) (addUp (map measureTwist cs))

||| 面を反時計回りに 90 度回しても、sumTwists は変わらない
quarterKeepsTwists : (face : Face) -> (config : Configuration) -> Filled CornerPiece config -> sumTwists (turnFace face config) = sumTwists config
quarterKeepsTwists face config filled =
  let arranged = arrange CornerPiece config filled
      solvedOnce = arrange CornerPiece Configuration.solved (Refl, Refl)
      covered = sameTotal (shiftTwist face) (allNumbers CornerPiece) (numberPieces {piece = CornerPiece} (facings {piece = CornerPiece} config)) solvedOnce.distinct
                  (allFull (allNumbers CornerPiece) (\u, known => arranged.full known)) Refl
  in trans (cong (addUp . map WellFormed.measureTwist) (facingsAfterTurn CornerPiece face config)) $
     trans (splitShifts face (facings {piece = CornerPiece} config) arranged.placeable)
           (cong (\amount => addTwist amount (addUp (map WellFormed.measureTwist (facings {piece = CornerPiece} config))))
                 (trans (sym covered) (shiftsCancel face)))

------------------------------------------------------------
-- 回転を行っても保たれる性質
------------------------------------------------------------

||| どの面を反時計回りに 90 度回しても保たれる性質は、回転の列を先頭から順に行っても保たれる
keepUnderTurns : {0 p : Configuration -> Type} -> ((face : Face) -> (config : Configuration) -> p config -> p (turnFace face config)) ->
                 (moves : List Move) -> (config : Configuration) -> p config -> p (turnAll moves config)
keepUnderTurns keep []              config holds = holds
keepUnderTurns keep (move :: moves) config holds = keepUnderTurns keep moves (turn move config) (go _ _ config holds)
  where
    ||| 面を反時計回りに 90 度回すことを n 回繰り返しても、性質は保たれる
    go : (n : Nat) -> (face : Face) -> (config : Configuration) -> p config -> p (repeatTurn n (turnFace face) config)
    go Z     face config holds = holds
    go (S n) face config holds = go n face (turnFace face config) (keep face config holds)

||| 位置の交換を偶数回続けて、列 start を列 goal にできる
EvenSwaps : (start, goal : List Nat) -> Type
EvenSwaps start goal = (times : Nat ** (isOdd times = False, Swaps times start goal))

||| 偶数どうしの和は偶数である
addEven : (m, n : Nat) -> isOdd m = False -> isOdd n = False -> isOdd (m + n) = False
addEven Z n _ even = even
addEven (S Z) n odd _ = absurd odd
addEven (S (S m)) n evenM evenN = rewrite addEven m n (trans (sym (notInvolutive (isOdd m))) evenM) evenN in Refl

||| 回転の列を行う前と後のシールの番号の列は、偶数回の位置の交換で移る
turnsAreEvenSwaps : (moves : List Move) -> (config : Configuration) -> Filled EdgePiece config ->
                    EvenSwaps (numberStickers (facings {piece = EdgePiece} config)) (numberStickers (facings {piece = EdgePiece} (turnAll moves config)))
turnsAreEvenSwaps moves config filled = snd (keepUnderTurns
  {p = \now => (Filled EdgePiece now, EvenSwaps (numberStickers (facings {piece = EdgePiece} config)) (numberStickers (facings {piece = EdgePiece} now)))}
  (\face, now, (filled, (times ** (even, swaps))) =>
    (quarterKeepsFilled EdgePiece face now filled,
     (times + 6 ** (addEven times 6 even Refl, joinSwaps swaps (quarterIsSixSwaps face now filled)))))
  moves config (filled, (0 ** (Refl, Done))))

||| 1 つの Configuration から別の Configuration へ、エッジピースの番号の列もコーナーピースの番号の列も、同じ回数の位置の交換で移る
EqualSwaps : (start, goal : Configuration) -> Type
EqualSwaps start goal = (times : Nat **
  (Swaps times (numberPieces {piece = EdgePiece} (facings {piece = EdgePiece} start)) (numberPieces {piece = EdgePiece} (facings {piece = EdgePiece} goal)),
   Swaps times (numberPieces {piece = CornerPiece} (facings {piece = CornerPiece} start)) (numberPieces {piece = CornerPiece} (facings {piece = CornerPiece} goal))))

||| 回転の列を行う前と後の Configuration は、EqualSwaps の関係にある
turnsAreEqualSwaps : (moves : List Move) -> (config : Configuration) -> Filled EdgePiece config -> Filled CornerPiece config ->
                     EqualSwaps config (turnAll moves config)
turnsAreEqualSwaps moves config edgesFilled cornersFilled = snd (snd (keepUnderTurns
  {p = \now => (Filled EdgePiece now, Filled CornerPiece now, EqualSwaps config now)}
  (\face, now, (es, cs, (times ** (edges, corners))) =>
    (quarterKeepsFilled EdgePiece face now es, quarterKeepsFilled CornerPiece face now cs,
     (times + 3 ** (joinSwaps edges (quarterIsThreeSwaps EdgePiece face now es), joinSwaps corners (quarterIsThreeSwaps CornerPiece face now cs)))))
  moves config (edgesFilled, cornersFilled, (0 ** (Done, Done)))))

||| 回転の列を行っても、sumTwists は変わらない
turnsKeepTwists : (moves : List Move) -> (config : Configuration) -> Filled CornerPiece config -> sumTwists (turnAll moves config) = sumTwists config
turnsKeepTwists moves config filled = snd (keepUnderTurns
  {p = \now => (Filled CornerPiece now, sumTwists now = sumTwists config)}
  (\face, now, (filled, same) => (quarterKeepsFilled CornerPiece face now filled, trans (quarterKeepsTwists face now filled) same))
  moves config (filled, Refl))

||| 面を反時計回りに 90 度回しても、WellFormed のままである
quarterKeepsWellFormed : (face : Face) -> (config : Configuration) -> WellFormed config -> WellFormed (turnFace face config)
quarterKeepsWellFormed face config wellFormed =
  let edgesFilled   : Filled EdgePiece config   = (wellFormed.edgesFit, wellFormed.noDuplicateEdges)
      cornersFilled : Filled CornerPiece config = (wellFormed.cornersFit, wellFormed.noDuplicateCorners)
      (edgesFit, noDuplicateEdges)     = quarterKeepsFilled EdgePiece face config edgesFilled
      (cornersFit, noDuplicateCorners) = quarterKeepsFilled CornerPiece face config cornersFilled
  in MkWellFormed edgesFit cornersFit noDuplicateEdges noDuplicateCorners
       (trans (sym (trans (flipBySwaps (quarterIsSixSwaps face config edgesFilled)) (xorFalseNeutral _))) wellFormed.evenEdgeSwaps)
       (trans (quarterKeepsTwists face config cornersFilled) wellFormed.twistsDivisible)
       (trans (sym (trans (cong2 xor (flipBySwaps (quarterIsThreeSwaps EdgePiece face config edgesFilled))
                                     (flipBySwaps (quarterIsThreeSwaps CornerPiece face config cornersFilled)))
                          (bothFlip _ _)))
              wellFormed.evenPieceSwaps)
  where
    ||| 両方の真偽値を逆にしても、xor は変わらない
    bothFlip : (p, q : Bool) -> xor (xor True p) (xor True q) = xor p q
    bothFlip True  True  = Refl
    bothFlip True  False = Refl
    bothFlip False True  = Refl
    bothFlip False False = Refl

||| WellFormed の Configuration に回転の列を先頭から順に行っても、WellFormed のままである
export
turnAllKeepsWellFormed : {config : Configuration} -> (moves : List Move) -> WellFormed config -> WellFormed (turnAll moves config)
turnAllKeepsWellFormed moves = keepUnderTurns quarterKeepsWellFormed moves config

------------------------------------------------------------
-- 偶奇とひねりの条件は、solved に戻すために必要である
------------------------------------------------------------

||| 先頭から順に行うと config が solved になる、回転の列がある
Solvable : Configuration -> Type
Solvable config = (moves : List Move ** turnAll moves config = Configuration.solved)

||| エッジピースのシールの番号の列を、位置の交換 times 回で、solved での番号の列にできる
SolvedBySwaps : (times : Nat) -> Configuration -> Type
SolvedBySwaps times config = Swaps times (numberStickers (facings {piece = EdgePiece} config)) WellFormed.allStickers

||| 奇数でない自然数は偶数である
evenIfNotOdd : (n : Nat) -> isOdd n = False -> isEven n = True
evenIfNotOdd n notOdd = trans (sameAnswer n) (cong not notOdd)
  where
    ||| isEven k は not (isOdd k) と等しい
    sameAnswer : (k : Nat) -> isEven k = not (isOdd k)
    sameAnswer Z     = Refl
    sameAnswer (S k) = cong not (sameAnswer k)

||| evenEdgeSwaps の条件は、config を solved にするために必要である。
||| どのエッジピースもはまり、位置に重複がなく、solved にできるなら、SolvedBySwaps の交換の回数は偶数である
requireEvenSwaps : {config : Configuration} -> {times : Nat} ->
                   Filled EdgePiece config -> Solvable config -> SolvedBySwaps times config -> isEven times = True
requireEvenSwaps filled (moves ** done) swaps =
  let (n ** (even, byTurns)) = turnsAreEvenSwaps moves config filled
      toSolved = replace {p = \c => Swaps n (numberStickers (facings {piece = EdgePiece} config)) (numberStickers (facings {piece = EdgePiece} c))} done byTurns
  in evenIfNotOdd times (trans (keepParity swaps toSolved) even)

||| needsOddEdgeSwaps config の値は、SolvedBySwaps の交換の回数が奇数かどうかと一致する
matchSwapCount : {config : Configuration} -> {times : Nat} -> SolvedBySwaps times config -> isOdd times = needsOddEdgeSwaps config
matchSwapCount swaps = trans (sym (dropFalse (isOdd times))) (sym (flipBySwaps swaps))

||| m + n が奇数かどうかは、m と n がそれぞれ奇数かどうかの xor で決まる
oddOfSum : (m, n : Nat) -> isOdd (m + n) = xor (isOdd m) (isOdd n)
oddOfSum Z n = sym (xorFalseNeutral (isOdd n))
oddOfSum (S m) n = trans (cong not (oddOfSum m n)) (notXor (isOdd m) (isOdd n))

||| ピースの番号の列を、エッジピースとコーナーピースを合わせて times 回の位置の交換で、solved での番号の列にできる
record SolvedByPieceSwaps (times : Nat) (config : Configuration) where
  constructor MkSolvedByPieceSwaps
  edgeTimes, cornerTimes : Nat
  addsUp      : times = edgeTimes + cornerTimes
  edgeSwaps   : Swaps edgeTimes (numberPieces {piece = EdgePiece} (facings {piece = EdgePiece} config)) (allNumbers EdgePiece)
  cornerSwaps : Swaps cornerTimes (numberPieces {piece = CornerPiece} (facings {piece = CornerPiece} config)) (allNumbers CornerPiece)

||| evenPieceSwaps の条件は、config を solved にするために必要である。
||| どのピースもはまり、位置に重複がなく、solved にできるなら、SolvedByPieceSwaps の交換の回数は偶数である
requireEvenPieceSwaps : {config : Configuration} -> {times : Nat} ->
                        Filled EdgePiece config -> Filled CornerPiece config -> Solvable config -> SolvedByPieceSwaps times config -> isEven times = True
requireEvenPieceSwaps edgesFilled cornersFilled (moves ** done) (MkSolvedByPieceSwaps e c addsUp edgeSwaps cornerSwaps) =
  let (n ** (byEdges, byCorners)) = replace {p = EqualSwaps config} done (turnsAreEqualSwaps moves config edgesFilled cornersFilled)
  in evenIfNotOdd times (trans (cong isOdd addsUp) (trans (oddOfSum e c)
       (trans (cong2 xor (keepParity edgeSwaps byEdges) (keepParity cornerSwaps byCorners)) (xorSameFalse (isOdd n)))))

||| needsOddPieceSwaps config の値は、SolvedByPieceSwaps の交換の回数が奇数かどうかと一致する
matchPieceSwapCount : {config : Configuration} -> {times : Nat} -> SolvedByPieceSwaps times config -> isOdd times = needsOddPieceSwaps config
matchPieceSwapCount (MkSolvedByPieceSwaps e c addsUp edgeSwaps cornerSwaps) =
  trans (cong isOdd addsUp) (trans (oddOfSum e c) (sym (cong2 xor (count edgeSwaps Refl) (count cornerSwaps Refl))))
  where
    ||| needsOddSwaps goal が False の列 goal に位置の交換 k 回で移せるなら、needsOddSwaps start は k が奇数かどうかと等しい
    count : {k : Nat} -> {goal : List Nat} -> Swaps k start goal -> needsOddSwaps goal = False -> needsOddSwaps start = isOdd k
    count swaps sorted = trans (flipBySwaps swaps) (trans (cong (xor (isOdd k)) sorted) (dropFalse (isOdd k)))

||| twistsDivisible の条件は、config を solved にするために必要である。
||| どのコーナーピースもはまり、位置に重複がなく、solved にできるなら、sumTwists は 0 である
requireTwists : {config : Configuration} -> Filled CornerPiece config -> Solvable config -> sumTwists config = 0
requireTwists filled (moves ** done) = trans (sym (turnsKeepTwists moves config filled)) (cong sumTwists done)

------------------------------------------------------------
-- リスト全体についての条件を、1 個のピースについての事実に直す
------------------------------------------------------------

||| どのピースもはまるなら、指定したピースもはまる
export
lookupPlaceable : Piece piece => {config : Configuration} -> all (isPlaceable {piece}) (facings {piece} config) = True ->
                  (one : piece) -> isPlaceable {piece} (facingOf {piece} one config) = True
lookupPlaceable fit one = lookupMapped (\other => facingOf {piece} other config) (useAll _ _ fit) (hasPiece {piece} one)

||| allPieces で、1 つ目のピースが 2 つ目のピースより前にあるか
public export
isBefore : Piece piece => piece -> piece -> Bool
isBefore one other = elemToNat (hasPiece {piece} one) < elemToNat (hasPiece {piece} other)

||| 位置に重複がなければ、allPieces で前後に並ぶ 2 個のピースは別の位置にある
export
separatePieces : Piece piece => {config : Configuration} -> hasNoDuplicates {piece} (facings {piece} config) = True ->
                 (one, other : piece) -> isBefore {piece} one other = True ->
                 isSamePosition {piece} (facingOf {piece} one config) (facingOf {piece} other config) = False
separatePieces once one other less = go allPieces once (hasPiece one) (hasPiece other) less
  where
    ||| 位置に重複のないリストでは、前後に並ぶ 2 個のピースは別の位置にある
    go : {a, b : piece} -> (ones : List piece) -> hasNoDuplicates {piece} (map (\x => facingOf {piece} x config) ones) = True ->
         (first : Elem a ones) -> (second : Elem b ones) -> (elemToNat first < elemToNat second) = True ->
         isSamePosition {piece} (facingOf {piece} a config) (facingOf {piece} b config) = False
    go _           once Here          Here           less = absurd less
    go (_ :: rest) once Here          (There second) less = lookupMapped (\x => facingOf {piece} x config) (useNone _ _ (useNot (andLeft once))) second
    go _           once (There first) Here           less = absurd less
    go (x :: rest) once (There first) (There second) less =
      go rest (andRight {p = not (any (isSamePosition {piece} (facingOf {piece} x config)) (map (\y => facingOf {piece} y config) rest))} once) first second less
