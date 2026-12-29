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
-- 3 の条件についての証明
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

||| solved でのシールの場所の番号の列では、needsOddSwaps が False である
solvedIsEven : needsOddSwaps (numberStickers (toList Configuration.solved.edges)) = False
solvedIsEven = Refl

------------------------------------------------------------
-- 有限個の面についての総当たり
------------------------------------------------------------

||| 6 つの面のどれでも p が True かどうか
public export
checkFaces : (Face -> Bool) -> Bool
checkFaces p = p U && (p D && (p R && (p L && (p F && p B))))

||| p && q が True なら、p は True である
export
andLeft : {p, q : Bool} -> (p && q) = True -> p = True
andLeft {p = True} _ = Refl
andLeft {p = False} no = absurd no

||| p && q が True なら、q は True である
export
andRight : {p, q : Bool} -> (p && q) = True -> q = True
andRight {p = True} yes = yes
andRight {p = False} no = absurd no

||| checkFaces p が True なら、どの面でも p は True である
export
useFaces : (p : Face -> Bool) -> checkFaces p = True -> (face : Face) -> p face = True
useFaces p all U = andLeft all
useFaces p all D = andLeft (andRight {p = p U} all)
useFaces p all R = andLeft (andRight {p = p D} (andRight {p = p U} all))
useFaces p all L = andLeft (andRight {p = p R} (andRight {p = p D} (andRight {p = p U} all)))
useFaces p all F = andLeft (andRight {p = p L} (andRight {p = p R} (andRight {p = p D} (andRight {p = p U} all))))
useFaces p all B = andRight {p = p F} (andRight {p = p L} (andRight {p = p R} (andRight {p = p D} (andRight {p = p U} all))))

||| p が True で、not p || q も True なら、q は True である
export
useImplied : {p, q : Bool} -> p = True -> (not p || q) = True -> q = True
useImplied {p = True}  _  yes = yes
useImplied {p = False} no _   = absurd no

||| p || q が True なら、p と q の少なくとも一方は True である
useOr : {p, q : Bool} -> (p || q) = True -> Either (p = True) (q = True)
useOr {p = True}  _   = Left Refl
useOr {p = False} yes = Right yes

||| m == n が True なら、m と n は等しい
useSame : (m, n : Nat) -> (m == n) = True -> m = n
useSame Z     Z     _   = Refl
useSame (S m) (S n) yes = cong S (useSame m n yes)
useSame Z     (S _) no  = absurd no
useSame (S _) Z     no  = absurd no

||| m == n が False なら、m と n は異なる
useDifferent : (m, n : Nat) -> (m == n) = False -> Not (m = n)
useDifferent m m no Refl = absurd (trans (sym (same m)) no)
  where
    ||| どの自然数 k でも、k == k は True である
    same : (k : Nat) -> (k == k) = True
    same Z     = Refl
    same (S k) = same k

------------------------------------------------------------
-- 面を 90 度回すことは、番号の入れ替え 6 回と同じ
------------------------------------------------------------

||| face を反時計回りに 90 度回したとき、face を向くシールが順に移っていく 4 か所のシールの場所。
||| 最後の場所のシールは先頭の場所へ移る
listRing : Face -> List EdgeState
listRing U = [(U, F), (U, R), (U, B), (U, L)]
listRing D = [(D, F), (D, L), (D, B), (D, R)]
listRing R = [(R, U), (R, F), (R, D), (R, B)]
listRing L = [(L, U), (L, B), (L, D), (L, F)]
listRing F = [(F, U), (F, L), (F, D), (F, R)]
listRing B = [(B, U), (B, R), (B, D), (B, L)]

||| 4 つの番号 p、q、r、s について、p を q に、q を r に、r を s に、s を p に付け替えることを、
||| 2 つの番号の付け替えの列で表したもの
splitRing : List Nat -> List (Nat, Nat)
splitRing [p, q, r, s] = [(r, s), (q, r), (p, q)]
splitRing _            = []

||| face を反時計回りに 90 度回したときの、シールの場所の番号の変わり方を、2 つの番号の付け替えの列で表したもの
ringSwaps : Face -> List (Nat, Nat)
ringSwaps face = splitRing (map numberPlace (listRing face)) ++ splitRing (map (numberPlace . swap) (listRing face))

||| 番号 v に、付け替えの列を先頭から順に行った結果
swapNumbers : List (Nat, Nat) -> Nat -> Nat
swapNumbers []              v = v
swapNumbers ((u, w) :: ss) v = swapNumbers ss (swapNumber u w v)

||| シールの場所 (a, b) の番号に ringSwaps f の付け替えを行った結果が、
||| f を反時計回りに 90 度回したあとの場所の番号と等しいとき True
checkTurn : Face -> Face -> Face -> Bool
checkTurn f a b = ((numberPlace (rotateEdge f (a, b))) == (swapNumbers (ringSwaps f) (numberPlace (a, b))))

||| どの面 f と、どの面の組 (a, b) についても、checkTurn f a b が True である
turnIsSwaps : checkFaces (\f => checkFaces (\a => checkFaces (\b => Preservation.checkTurn f a b))) = True
turnIsSwaps = Refl

------------------------------------------------------------
-- 番号の入れ替えを続けて行う
------------------------------------------------------------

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
  where
    ||| 空の付け替えの列を行っても、番号の列は変わらない
    mapId : (ys : List Nat) -> map (swapNumbers []) ys = ys
    mapId [] = Refl
    mapId (y :: ys) = cong (y ::) (mapId ys)
doSwaps ((u, w) :: ss) (MkUsable different hasU hasW :: usable) distinct full =
  rewrite sym (mapFusion (swapNumbers ss) (swapNumber u w) xs) in
  Next (swapByNumbers u w different distinct (full hasU) (full hasW))
       (doSwaps ss usable (mapKeepsDistinct u w distinct) (mapKeepsFull u w hasU hasW full))

||| 重複のない列のどの番号に付け替えの列を行っても、重複のないままである
listKeepsDistinct : (ss : List (Nat, Nat)) -> {xs : List Nat} -> Distinct xs -> Distinct (map (swapNumbers ss) xs)
listKeepsDistinct [] distinct = rewrite mapId xs in distinct
  where
    ||| 空の付け替えの列を行っても、番号の列は変わらない
    mapId : (ys : List Nat) -> map (swapNumbers []) ys = ys
    mapId [] = Refl
    mapId (y :: ys) = cong (y ::) (mapId ys)
listKeepsDistinct ((u, w) :: ss) distinct =
  rewrite sym (mapFusion (swapNumbers ss) (swapNumber u w) xs) in listKeepsDistinct ss (mapKeepsDistinct u w distinct)

||| universe のどの番号も含む列のどの番号に Usable な付け替えの列を行っても、universe のどの番号も含むままである
listKeepsFull : {universe : List Nat} -> (ss : List (Nat, Nat)) -> All (Usable universe) ss -> {xs : List Nat} -> Full universe xs -> Full universe (map (swapNumbers ss) xs)
listKeepsFull [] _ full = rewrite mapId xs in full
  where
    ||| 空の付け替えの列を行っても、番号の列は変わらない
    mapId : (ys : List Nat) -> map (swapNumbers []) ys = ys
    mapId [] = Refl
    mapId (y :: ys) = cong (y ::) (mapId ys)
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

||| どの面でも、ringSwaps の付け替えは、solved でのシールの場所の番号の中で areUsable を満たす
ringsAreUsable : checkFaces (\f => areUsable WellFormed.allNumbers (ringSwaps f)) = True
ringsAreUsable = Refl

||| ringSwaps f のどの付け替えも、solved でのシールの場所の番号の中で Usable である
usableRing : (f : Face) -> All (Usable WellFormed.allNumbers) (ringSwaps f)
usableRing f = useUsable allNumbers (ringSwaps f) (useFaces (\g => areUsable WellFormed.allNumbers (ringSwaps g)) ringsAreUsable f)

||| ringSwaps の付け替えは、どの面でも 6 個である
sixSwaps : (f : Face) -> length (ringSwaps f) = 6
sixSwaps U = Refl
sixSwaps D = Refl
sixSwaps R = Refl
sixSwaps L = Refl
sixSwaps F = Refl
sixSwaps B = Refl

------------------------------------------------------------
-- 面を 90 度回しても偶奇は変わらない
------------------------------------------------------------

||| シールの場所 e の番号に ringSwaps f の付け替えを行うと、f を反時計回りに 90 度回したあとの場所の番号になる
numberTurned : (f : Face) -> (e : EdgeState) -> numberPlace (rotateEdge f e) = swapNumbers (ringSwaps f) (numberPlace e)
numberTurned f (a, b) =
  useSame _ _ (useFaces (\y => checkTurn f a y)
              (useFaces (\x => checkFaces (\y => checkTurn f x y))
              (useFaces (\g => checkFaces (\x => checkFaces (\y => checkTurn g x y))) turnIsSwaps f) a) b)

||| f を反時計回りに 90 度回す前と後のどちらでシールを書く順を入れ替えても、エッジピースの状態は同じになる
turnSwapped : (f : Face) -> (e : EdgeState) -> swap (rotateEdge f e) = rotateEdge f (swap e)
turnSwapped f (a, b) with (f == a) | (f == b)
  _ | True  | True  = Refl
  _ | True  | False = Refl
  _ | False | True  = Refl
  _ | False | False = Refl

||| エッジピースの列 es を f で反時計回りに 90 度回したあとのシールの場所の番号の列は、
||| 回す前の番号の列のどの番号にも ringSwaps f の付け替えを行った列と等しい
numberAllTurned : (f : Face) -> (es : List EdgeState) -> numberStickers (map (rotateEdge f) es) = map (swapNumbers (ringSwaps f)) (numberStickers es)
numberAllTurned f [] = Refl
numberAllTurned f (e :: es) =
  rewrite numberTurned f e in
  rewrite turnSwapped f e in
  rewrite numberTurned f (swap e) in
  rewrite numberAllTurned f es in Refl

||| エッジピースの列 es で、24 か所のシールの場所にシールが 1 枚ずつある。
||| シールの場所の番号の列に重複がなく、solved でのどの番号も含むことで表す
record Arranged (es : List EdgeState) where
  constructor MkArranged
  distinct : Distinct (numberStickers es)
  full     : Full WellFormed.allNumbers (numberStickers es)

||| Arranged を満たすエッジピースの列では、f を反時計回りに 90 度回す前と後のシールの場所の番号の列が、
||| 位置の交換 6 回で移る
quarterIsSixSwaps : (f : Face) -> (es : List EdgeState) -> Arranged es ->
                    Swaps 6 (numberStickers es) (numberStickers (map (rotateEdge f) es))
quarterIsSixSwaps f es arranged =
  rewrite numberAllTurned f es in
  replace {p = \n => Swaps n (numberStickers es) (map (swapNumbers (ringSwaps f)) (numberStickers es))} (sixSwaps f)
    (doSwaps (ringSwaps f) (usableRing f) arranged.distinct (arranged.full))

||| Arranged を満たすエッジピースの列は、f を反時計回りに 90 度回したあとも Arranged を満たす
quarterKeepsArranged : (f : Face) -> (es : List EdgeState) -> Arranged es -> Arranged (map (rotateEdge f) es)
quarterKeepsArranged f es arranged = MkArranged
  (rewrite numberAllTurned f es in listKeepsDistinct (ringSwaps f) arranged.distinct)
  (rewrite numberAllTurned f es in listKeepsFull (ringSwaps f) (usableRing f) (arranged.full))

------------------------------------------------------------
-- 配置の条件から、24 か所にシールが 1 枚ずつあることを示す
------------------------------------------------------------

||| シールの場所の番号から、その場所を求める。numberPlace の逆である
getPlace : Nat -> EdgeState
getPlace n = go n (listStickerPlaces (toList Configuration.solved.edges))
  where
    ||| 場所の列の n 番目の場所。列が短すぎるときは (U, U) を返す
    go : Nat -> List EdgeState -> EdgeState
    go _     []        = (U, U)
    go Z     (p :: _)  = p
    go (S n) (_ :: ps) = go n ps

||| 面の番号。U、D、R、L、F、B の順に 0 から 5 である
numberFace : Face -> Nat
numberFace U = 0
numberFace D = 1
numberFace R = 2
numberFace L = 3
numberFace F = 4
numberFace B = 5

||| 番号から面を求める。numberFace の逆で、5 以上の番号は B にする
getFace : Nat -> Face
getFace 0 = U
getFace 1 = D
getFace 2 = R
getFace 3 = L
getFace 4 = F
getFace _ = B

||| 面を numberFace で番号にし、getFace で戻すと、もとの面になる
getBack : (face : Face) -> getFace (numberFace face) = face
getBack U = Refl
getBack D = Refl
getBack R = Refl
getBack L = Refl
getBack F = Refl
getBack B = Refl

||| 2 つの面が同じかどうかを、numberFace の番号で比べる
isSameFace : Face -> Face -> Bool
isSameFace a b = ((numberFace a) == (numberFace b))

||| isSameFace a b が True なら、a と b は同じ面である
useSameFace : (a, b : Face) -> isSameFace a b = True -> a = b
useSameFace a b yes = trans (sym (getBack a)) (trans (cong getFace (useSame _ _ yes)) (getBack b))

||| a と b が同じ辺を共有しないか、シールの場所 (a, b) の番号を getPlace で戻すと (a, b) になるとき True
checkBack : Face -> Face -> Bool
checkBack a b = not (shareEdge (a, b)) || (let p = getPlace (numberPlace (a, b)) in isSameFace (fst p) a && isSameFace (snd p) b)

||| どの面の組 (a, b) についても、checkBack a b が True である
backWorks : checkFaces (\a => checkFaces (\b => checkBack a b)) = True
backWorks = Refl

||| 組の 1 つ目が a で 2 つ目が b なら、組は (a, b) である
pairSame : (p : (Face, Face)) -> fst p = a -> snd p = b -> p = (a, b)
pairSame (_, _) Refl Refl = Refl

||| 同じ辺を共有する面の組 e では、シールの場所の番号を getPlace で戻すと e になる
useBack : (e : EdgeState) -> shareEdge e = True -> getPlace (numberPlace e) = e
useBack (a, b) valid =
  let this = useFaces (checkBack a) (useFaces (\x => checkFaces (\y => checkBack x y)) backWorks a) b
      both = useImplied valid this
  in pairSame (getPlace (numberPlace (a, b)))
       (useSameFace _ a (andLeft both))
       (useSameFace _ b (andRight {p = isSameFace (fst (getPlace (numberPlace (a, b)))) a} both))

||| 同じ辺を共有する面の組 d と e で、シールの場所の番号が等しいなら、d と e は等しい
sameNumberSamePlace : (d, e : EdgeState) -> shareEdge d = True -> shareEdge e = True -> numberPlace d = numberPlace e -> d = e
sameNumberSamePlace d e validD validE same = trans (sym (useBack d validD)) (trans (cong getPlace same) (useBack e validE))

||| どの面 a でも、a == a は True である
checkFaceSelf : (a : Face) -> (a == a) = True
checkFaceSelf U = Refl
checkFaceSelf D = Refl
checkFaceSelf R = Refl
checkFaceSelf L = Refl
checkFaceSelf F = Refl
checkFaceSelf B = Refl

||| エッジピースの状態 e は、== で比べて自分自身と同じ場所にある
samePlaceSelf : (e : EdgeState) -> (MkEdgePlace e == MkEdgePlace e) = True
samePlaceSelf (a, b) = rewrite checkFaceSelf a in rewrite checkFaceSelf b in Refl

||| エッジピースの状態でシールを書く順を入れ替えても、ピースの場所は変わらない
samePlaceSwapped : (e : EdgeState) -> (MkEdgePlace e == MkEdgePlace (swap e)) = True
samePlaceSwapped (a, b) = rewrite checkFaceSelf a in rewrite checkFaceSelf b in orTrue ((a == b) && Delay (b == a))
  where
    ||| p || True は、p によらず True である
    orTrue : (p : Bool) -> (p || Delay True) = True
    orTrue True = Refl
    orTrue False = Refl

||| (a, b) が同じ辺を共有しないか、(b, a) も同じ辺を共有するとき True
checkSwapped : Face -> Face -> Bool
checkSwapped a b = not (shareEdge (a, b)) || shareEdge (b, a)

||| 同じ辺を共有する面の組は、順を入れ替えても同じ辺を共有する
swappedShares : (e : EdgeState) -> shareEdge e = True -> shareEdge (swap e) = True
swappedShares (a, b) valid =
  useImplied valid (useFaces (checkSwapped a) (useFaces (\x => checkFaces (checkSwapped x)) Refl a) b)

------------------------------------------------------------
-- 標準ライブラリの all, elem, toList を、列の要素ごとの事実に直す
------------------------------------------------------------

||| Vect の toList を計算で扱うための補題。foldrImpl f e g xs は g (foldrImpl f e id xs) と等しい
moveOut : (f : a -> b -> b) -> (e : b) -> (g : b -> b) -> (xs : Vect n a) -> foldrImpl f e g xs = g (foldrImpl f e Prelude.id xs)
moveOut f e g [] = Refl
moveOut f e g (x :: xs) = trans (moveOut f e (g . f x) xs) (sym (cong g (moveOut f e (id . f x) xs)))

||| x :: xs をリストにすると、x のあとに、xs をリストにしたものが続く
toListCons : (x : a) -> (xs : Vect n a) -> toList (x :: xs) = x :: toList xs
toListCons x xs = moveOut (::) [] (Prelude.id . (x ::)) xs

||| Vect を map してからリストにしても、リストにしてから map しても、結果は同じである
toListMap : (f : a -> b) -> (xs : Vect n a) -> toList (map f xs) = map f (toList xs)
toListMap f [] = Refl
toListMap f (x :: xs) =
  rewrite toListCons (f x) (map f xs) in rewrite toListCons x xs in cong (f x ::) (toListMap f xs)

||| Vect をリストにしても、長さは変わらない
toListLength : (xs : Vect n a) -> length (toList xs) = n
toListLength [] = Refl
toListLength (x :: xs) = rewrite toListCons x xs in cong S (toListLength xs)

||| all の計算を途中の値 acc から続けた結果が True なら、acc は True で、xs のどの要素でも p が True である
useAllFrom : (p : a -> Bool) -> (acc : Lazy Bool) -> (xs : Vect n a) ->
             force (foldl (\done, x => force done && p x) acc xs) = True -> (force acc = True, All (\x => p x = True) (toList xs))
useAllFrom p acc [] yes = (yes, [])
useAllFrom p acc (x :: xs) yes =
  let (both, rest) = useAllFrom p (force acc && p x) xs yes
  in (andLeft both, rewrite toListCons x xs in andRight {p = force acc} both :: rest)

||| all p xs が True なら、xs のどの要素でも p が True である
useAll : (p : a -> Bool) -> (xs : Vect n a) -> all p xs = True -> All (\x => p x = True) (toList xs)
useAll p xs yes = snd (useAllFrom p True xs yes)

||| p || q が False なら、p は False である
orLeft : {p, q : Bool} -> (p || q) = False -> p = False
orLeft {p = False} _ = Refl
orLeft {p = True} no = absurd no

||| p || q が False なら、q は False である
orRight : {p, q : Bool} -> (p || q) = False -> q = False
orRight {p = False} no = no
orRight {p = True} no = absurd no

||| elem の計算を途中の値 acc から続けた結果が False なら、acc は False で、ys のどの要素も x と == で等しくない
useNoneFrom : Eq a => (x : a) -> (acc : Lazy Bool) -> (ys : List a) ->
              force (foldl (\found, y => force found || (x == y)) acc ys) = False -> (force acc = False, All (\y => (x == y) = False) ys)
useNoneFrom x acc [] no = (no, [])
useNoneFrom x acc (y :: ys) no =
  let (both, rest) = useNoneFrom x (force acc || (x == y)) ys no
  in (orLeft both, orRight {p = force acc} both :: rest)

||| elem x ys が False なら、ys のどの要素も x と == で等しくない
useNone : Eq a => (x : a) -> (ys : List a) -> elem x ys = False -> All (\y => (x == y) = False) ys
useNone x ys no = snd (useNoneFrom x False ys no)

------------------------------------------------------------
-- 配置の条件から、24 枚のシールの番号に重複がないことを示す
------------------------------------------------------------

||| エッジピースの状態 e の 2 枚のシールが、同じ辺を共有する 2 つの面を向いている
Shares : EdgeState -> Type
Shares e = shareEdge e = True

||| 同じ真偽値が、True と False の両方になることはない
falseNotTrue : {p : Bool} -> p = True -> p = False -> Void
falseNotTrue yes no = absurd (trans (sym yes) no)

||| 同じ辺を共有する面を向く 2 つのエッジピース d と e が別の場所にあれば、
||| d の先に書いたシールと e の先に書いたシールは、シールの場所の番号が異なる
apart : (d, e : EdgeState) -> Shares d -> Shares e -> (MkEdgePlace d == MkEdgePlace e) = False -> Not (numberPlace d = numberPlace e)
apart d e validD validE different same =
  falseNotTrue (samePlaceSelf d) (rewrite sameNumberSamePlace d e validD validE same in
    replace {p = \x => (MkEdgePlace x == MkEdgePlace e) = False} (sameNumberSamePlace d e validD validE same) different)

||| 組の順を 2 回入れ替えると、もとに戻る
swapBack : (e : EdgeState) -> swap (swap e) = e
swapBack (a, b) = Refl

||| 同じ辺を共有する面を向く 2 つのエッジピース d と e が別の場所にあれば、
||| d の先に書いたシールと e の後に書いたシールは、シールの場所の番号が異なる
apartSwapped : (d, e : EdgeState) -> Shares d -> Shares e -> (MkEdgePlace d == MkEdgePlace e) = False -> Not (numberPlace d = numberPlace (swap e))
apartSwapped d e validD validE different same =
  let equal = sameNumberSamePlace d (swap e) validD (swappedShares e validE) same
      e'    = trans (sym (swapBack e)) (cong swap (sym equal))
  in falseNotTrue (samePlaceSwapped d) (replace {p = \x => (MkEdgePlace d == MkEdgePlace x) = False} e' different)

||| 順を入れ替えた組どうしが等しければ、もとの組も等しい
swapInjects : (d, e : EdgeState) -> swap d = swap e -> d = e
swapInjects d e same = trans (sym (swapBack d)) (trans (cong swap same) (swapBack e))

||| 同じ辺を共有する面を向く 2 つのエッジピース d と e が別の場所にあれば、
||| d の後に書いたシールと e の後に書いたシールは、シールの場所の番号が異なる
apartBoth : (d, e : EdgeState) -> Shares d -> Shares e -> (MkEdgePlace d == MkEdgePlace e) = False -> Not (numberPlace (swap d) = numberPlace (swap e))
apartBoth d e validD validE different same =
  let equal = swapInjects d e (sameNumberSamePlace (swap d) (swap e) (swappedShares d validD) (swappedShares e validE) same)
  in apart d e validD validE different (cong numberPlace equal)

||| 同じ辺を共有する面を向く 2 つのエッジピース d と e が別の場所にあれば、
||| d の後に書いたシールと e の先に書いたシールは、シールの場所の番号が異なる
apartFirst : (d, e : EdgeState) -> Shares d -> Shares e -> (MkEdgePlace d == MkEdgePlace e) = False -> Not (numberPlace (swap d) = numberPlace e)
apartFirst d e validD validE different same =
  apartSwapped d e validD validE different
    (cong numberPlace (trans (sym (swapBack d)) (cong swap (sameNumberSamePlace (swap d) e (swappedShares d validD) validE same))))

||| (a, b) が同じ辺を共有しないか、シールの場所 (a, b) と (b, a) の番号が異なるとき True
checkOwn : Face -> Face -> Bool
checkOwn a b = not (shareEdge (a, b)) || not (((numberPlace (a, b)) == (numberPlace (b, a))))

||| 同じ辺を共有する面を向くエッジピースでは、2 枚のシールの場所の番号が異なる
ownApart : (e : EdgeState) -> Shares e -> Not (numberPlace e = numberPlace (swap e))
ownApart (a, b) valid =
  useDifferent _ _ (useNot (useImplied valid
    (useFaces (checkOwn a) (useFaces (\x => checkFaces (\y => checkOwn x y)) Refl a) b)))

||| d と es のピースがどれも同じ辺を共有する面を向き、d が es のどのピースとも別の場所にあれば、
||| d の先に書いたシールの場所の番号は、es のどのシールの場所の番号とも異なる
firstNew : (d : EdgeState) -> Shares d -> (es : List EdgeState) -> All Shares es ->
           All (\y => (MkEdgePlace d == y) = False) (map MkEdgePlace es) -> All (\n => Not (numberPlace d = n)) (numberStickers es)
firstNew d validD [] _ _ = []
firstNew d validD (e :: es) (valid :: valids) (no :: nos) =
  apart d e validD valid no :: apartSwapped d e validD valid no :: firstNew d validD es valids nos

||| d と es のピースがどれも同じ辺を共有する面を向き、d が es のどのピースとも別の場所にあれば、
||| d の後に書いたシールの場所の番号は、es のどのシールの場所の番号とも異なる
secondNew : (d : EdgeState) -> Shares d -> (es : List EdgeState) -> All Shares es ->
            All (\y => (MkEdgePlace d == y) = False) (map MkEdgePlace es) -> All (\n => Not (numberPlace (swap d) = n)) (numberStickers es)
secondNew d validD [] _ _ = []
secondNew d validD (e :: es) (valid :: valids) (no :: nos) =
  apartFirst d e validD valid no :: apartBoth d e validD valid no :: secondNew d validD es valids nos

||| どれも同じ辺を共有する面を向くエッジピースの列で、ピースの場所に重複がなければ、シールの場所の番号にも重複がない
numbersDistinct : (es : List EdgeState) -> All Shares es -> hasNoDuplicates (map MkEdgePlace es) = True -> Distinct (numberStickers es)
numbersDistinct [] _ _ = []
numbersDistinct (e :: es) (valid :: valids) yes =
  let new  = useNone (MkEdgePlace e) (map MkEdgePlace es) (useNot (andLeft yes))
      rest = andRight {p = not (elem (MkEdgePlace e) (map MkEdgePlace es))} yes
  in (ownApart e valid :: firstNew e valid es valids new) :: secondNew e valid es valids new :: numbersDistinct es valids rest

||| (a, b) が同じ辺を共有しないか、シールの場所 (a, b) の番号が solved でのシールの場所の番号のどれかであるとき True
checkKnown : Face -> Face -> Bool
checkKnown a b = not (shareEdge (a, b)) || elem (numberPlace (a, b)) allNumbers

||| 同じ辺を共有する面の組 e のシールの場所の番号は、solved でのシールの場所の番号のどれかである
numberKnown : (e : EdgeState) -> Shares e -> Elem (numberPlace e) WellFormed.allNumbers
numberKnown (a, b) valid = useHas _ _ (useImplied valid
    (useFaces (checkKnown a) (useFaces (\x => checkFaces (\y => checkKnown x y)) Refl a) b))

||| どれも同じ辺を共有する面を向くエッジピースの列では、どのシールの場所の番号も、solved での番号のどれかである
numbersKnown : (es : List EdgeState) -> All Shares es -> All (\n => Elem n WellFormed.allNumbers) (numberStickers es)
numbersKnown [] _ = []
numbersKnown (e :: es) (valid :: valids) =
  numberKnown e valid :: numberKnown (swap e) (swappedShares e valid) :: numbersKnown es valids

||| 自然数を 2 倍した数
double : Nat -> Nat
double Z = Z
double (S n) = S (S (double n))

||| シールの場所の番号の列の長さは、エッジピースの個数の 2 倍である
numbersLength : (es : List EdgeState) -> length (numberStickers es) = double (length es)
numbersLength [] = Refl
numbersLength (e :: es) = cong (S . S) (numbersLength es)

||| 12 個のエッジピースがどれも同じ辺を共有する面を向き、ピースの場所に重複がなければ、Arranged を満たす
arrange : (edges : Vect 12 EdgeState) -> all WellFormed.shareEdge edges = True ->
          hasNoDuplicates (map MkEdgePlace (toList edges)) = True -> Arranged (toList edges)
arrange edges fit noDuplicate =
  let valids   = useAll shareEdge edges fit
      distinct = numbersDistinct (toList edges) valids noDuplicate
      same     = trans (numbersLength (toList edges)) (cong double (toListLength edges))
  in MkArranged distinct (coverAll (numberStickers (toList edges)) allNumbers distinct (numbersKnown (toList edges) valids) same)

------------------------------------------------------------
-- 面を回しても、シールの交換の回数が偶数のままであること
------------------------------------------------------------

||| どの値でも f と g の値が等しいなら、列の各要素に f を使っても g を使っても、結果の列は同じである
mapPointwise : (f, g : a -> b) -> ((x : a) -> f x = g x) -> (xs : List a) -> map f xs = map g xs
mapPointwise f g same [] = Refl
mapPointwise f g same (x :: xs) = rewrite same x in cong (g x ::) (mapPointwise f g same xs)

||| 位置の交換を偶数回続けて、列 start を列 goal にできる
EvenSwaps : (start, goal : List Nat) -> Type
EvenSwaps start goal = (times : Nat ** (isOdd times = False, Swaps times start goal))

||| 偶数に 6 を足しても偶数である
addSix : (n : Nat) -> isOdd n = False -> isOdd (6 + n) = False
addSix n even = rewrite even in Refl

||| Arranged を満たすエッジピースの列は、1 手回したあとも Arranged を満たし、
||| 回す前と後のシールの場所の番号の列は、偶数回の位置の交換で移る
moveIsEvenSwaps : (move : Move) -> (es : List EdgeState) -> Arranged es ->
                  (Arranged (map (turnBy move) es),
                   EvenSwaps (numberStickers es) (numberStickers (map (turnBy move) es)))
moveIsEvenSwaps (f, Quarter) es arranged =
  rewrite mapPointwise (turnBy (f, Quarter)) (rotateEdge f) (\_ => Refl) es in
  (quarterKeepsArranged f es arranged, (6 ** (Refl, quarterIsSixSwaps f es arranged)))
moveIsEvenSwaps (f, Half) es arranged =
  let once = quarterKeepsArranged f es arranged
  in rewrite mapPointwise (turnBy (f, Half)) (\x => rotateEdge f (rotateEdge f x)) (\_ => Refl) es in
     rewrite sym (mapFusion (rotateEdge f) (rotateEdge f) es) in
     (quarterKeepsArranged f _ once, (12 ** (Refl, joinSwaps (quarterIsSixSwaps f es arranged) (quarterIsSixSwaps f _ once))))
moveIsEvenSwaps (f, ThreeQuarters) es arranged =
  let once  = quarterKeepsArranged f es arranged
      twice = quarterKeepsArranged f _ once
  in rewrite mapPointwise (turnBy (f, ThreeQuarters)) (\x => rotateEdge f (rotateEdge f (rotateEdge f x))) (\_ => Refl) es in
     rewrite sym (mapFusion (rotateEdge f) (\x => rotateEdge f (rotateEdge f x)) es) in
     rewrite sym (mapFusion (rotateEdge f) (rotateEdge f) es) in
     (quarterKeepsArranged f _ twice,
      (18 ** (Refl, joinSwaps (quarterIsSixSwaps f es arranged) (joinSwaps (quarterIsSixSwaps f _ once) (quarterIsSixSwaps f _ twice)))))

||| 偶数どうしの和は偶数である
addEven : (m, n : Nat) -> isOdd m = False -> isOdd n = False -> isOdd (m + n) = False
addEven Z n _ even = even
addEven (S Z) n odd _ = absurd odd
addEven (S (S m)) n evenM evenN = rewrite addEven m n (trans (sym (notInvolutive (isOdd m))) evenM) evenN in Refl

||| エッジピースが Arranged を満たす状態では、moves の手を先頭から順に回す前と後のシールの場所の番号の列が、
||| 偶数回の位置の交換で移る
turnsAreEvenSwaps : (moves : List Move) -> (config : Configuration) -> Arranged (toList config.edges) ->
                    EvenSwaps (numberStickers (toList config.edges)) (numberStickers (toList (turnAll moves config).edges))
turnsAreEvenSwaps [] config _ = (0 ** (Refl, Done))
turnsAreEvenSwaps (move :: moves) (MkConfiguration edges corners) arranged =
  let (next, (m ** (evenM, first))) = moveIsEvenSwaps move (toList edges) arranged
      listed = toListMap (turnBy move) edges
      first' : Swaps m (numberStickers (toList edges)) (numberStickers (toList (map (turnBy move) edges)))
             = rewrite listed in first
      (n ** (evenN, rest)) = turnsAreEvenSwaps moves (turn move (MkConfiguration edges corners)) (rewrite listed in next)
  in (m + n ** (addEven m n evenM evenN, joinSwaps first' rest))

||| 偶数回の位置の交換で移る 2 つの列は、needsOddSwaps の値が等しい
flipNever : {start, goal : List Nat} -> EvenSwaps start goal -> needsOddSwaps start = needsOddSwaps goal
flipNever (times ** (even, swaps)) = trans (flipBySwaps swaps)
  (trans (cong (\p => xor p (needsOddSwaps goal)) even) (xorFalseNeutral (needsOddSwaps goal)))

||| moves の手を先頭から順に回すと、状態 config が solved になるような moves がある
Solvable : Configuration -> Type
Solvable config = (moves : List Move ** turnAll moves config = Configuration.solved)

||| エッジピースのシールの場所の番号の列を、位置の交換 times 回で、solved での番号の列にできる
SolvedBySwaps : (times : Nat) -> Configuration -> Type
SolvedBySwaps times config = Swaps times (numberStickers (toList config.edges)) WellFormed.allNumbers

||| どのエッジピースも同じ辺を共有する面を向き、エッジピースの場所に重複がない
EdgesFilled : Configuration -> Type
EdgesFilled config = (all WellFormed.shareEdge config.edges = True, hasNoDuplicates (map MkEdgePlace (toList config.edges)) = True)

||| 奇数でない自然数は偶数である
evenIfNotOdd : (n : Nat) -> isOdd n = False -> isEven n = True
evenIfNotOdd n notOdd = trans (sameAnswer n) (cong not notOdd)
  where
    ||| isEven k は not (isOdd k) と等しい
    sameAnswer : (k : Nat) -> isEven k = not (isOdd k)
    sameAnswer Z     = Refl
    sameAnswer (S k) = cong not (sameAnswer k)

||| evenEdgeSwaps の条件は、状態 config を solved にするために必要である。
||| EdgesFilled を満たし solved にできる状態では、SolvedBySwaps の交換の回数は偶数である
requireEvenSwaps : {config : Configuration} -> {times : Nat} ->
                   EdgesFilled config -> Solvable config -> SolvedBySwaps times config -> isEven times = True
requireEvenSwaps (fit, noDuplicate) (moves ** done) swaps =
  let (n ** (even, byTurns)) = turnsAreEvenSwaps moves config (arrange config.edges fit noDuplicate)
      toSolved = replace {p = \c => Swaps n (numberStickers (toList config.edges)) (numberStickers (toList c.edges))} done byTurns
  in evenIfNotOdd times (trans (keepParity swaps toSolved) even)

||| needsOddEdgeSwaps config の値は、SolvedBySwaps の交換の回数が奇数かどうかと一致する
matchSwapCount : {config : Configuration} -> {times : Nat} -> SolvedBySwaps times config -> isOdd times = needsOddEdgeSwaps config
matchSwapCount swaps = trans (sym (dropFalse (isOdd times))) (sym (flipBySwaps swaps))

||| config が WellFormed なら、1 手回したあとの状態も evenEdgeSwaps の条件を満たす
turnKeepsEven : (move : Move) -> (config : Configuration) -> WellFormed config -> needsOddEdgeSwaps (turn move config) = False
turnKeepsEven move (MkConfiguration edges corners) wellFormed =
  let (_, swaps) = moveIsEvenSwaps move (toList edges) (arrange edges wellFormed.edgesFit wellFormed.noDuplicateEdgePlaces)
  in rewrite toListMap (turnBy move) edges in
     trans (sym (flipNever swaps)) wellFormed.evenEdgeSwaps

------------------------------------------------------------
-- 5 の条件についての証明
------------------------------------------------------------

------------------------------------------------------------
-- 面を 90 度回すと、エッジピースの輪とコーナーピースの輪が 1 つずつ進む
------------------------------------------------------------

||| solved での、エッジピースの場所の番号の列
edgePlaces : List Nat
edgePlaces = map WellFormed.numberEdgePlace (toList Configuration.solved.edges)

||| solved での、コーナーピースの場所の番号の列
cornerPlaces : List Nat
cornerPlaces = map WellFormed.numberCornerPlace (toList Configuration.solved.corners)

||| face を反時計回りに 90 度回したとき、コーナーピースが順に移っていく 4 か所のコーナーピースの場所。
||| 最後の場所のピースは先頭の場所へ移る
listCornerRing : Face -> List CornerState
listCornerRing U = [(U, F, L), (U, R, F), (U, B, R), (U, L, B)]
listCornerRing D = [(D, F, R), (D, L, F), (D, B, L), (D, R, B)]
listCornerRing R = [(R, U, B), (R, F, U), (R, D, F), (R, B, D)]
listCornerRing L = [(L, U, F), (L, B, U), (L, D, B), (L, F, D)]
listCornerRing F = [(F, U, R), (F, L, U), (F, D, L), (F, R, D)]
listCornerRing B = [(B, U, L), (B, R, U), (B, D, R), (B, L, D)]

||| face を反時計回りに 90 度回したときの、エッジピースの場所の番号の変わり方を、2 つの番号の付け替えの列で表したもの
edgeRingSwaps : Face -> List (Nat, Nat)
edgeRingSwaps face = splitRing (map WellFormed.numberEdgePlace (listRing face))

||| face を反時計回りに 90 度回したときの、コーナーピースの場所の番号の変わり方を、2 つの番号の付け替えの列で表したもの
cornerRingSwaps : Face -> List (Nat, Nat)
cornerRingSwaps face = splitRing (map WellFormed.numberCornerPlace (listCornerRing face))

||| エッジピースの状態 (a, b) の場所の番号に edgeRingSwaps f の付け替えを行った結果が、
||| f を反時計回りに 90 度回したあとの場所の番号と等しいとき True
checkEdgeTurn : Face -> Face -> Face -> Bool
checkEdgeTurn f a b = ((numberEdgePlace (rotateEdge f (a, b))) == (swapNumbers (edgeRingSwaps f) (numberEdgePlace (a, b))))

||| どの面 f と、どの面の組 (a, b) についても、checkEdgeTurn f a b が True である
edgeTurnWorks : checkFaces (\f => checkFaces (\a => checkFaces (\b => Preservation.checkEdgeTurn f a b))) = True
edgeTurnWorks = Refl

||| (a, b, c) が時計回りに並ばないか、その場所の番号に cornerRingSwaps f の付け替えを行った結果が、
||| f を反時計回りに 90 度回したあとの場所の番号と等しいとき True
checkCornerTurn : Face -> Face -> Face -> Face -> Bool
checkCornerTurn f a b c = not (isClockwise (a, b, c)) ||
  ((numberCornerPlace (rotateCorner f (a, b, c))) == (swapNumbers (cornerRingSwaps f) (numberCornerPlace (a, b, c))))

||| どの面 f と、どの面の組 (a, b, c) についても、checkCornerTurn f a b c が True である
cornerTurnWorks : checkFaces (\f => checkFaces (\a => checkFaces (\b => checkFaces (\c => Preservation.checkCornerTurn f a b c)))) = True
cornerTurnWorks = Refl

||| コーナーピースの状態の 3 つの面が、同じ頂点を共有し、時計回りに並んでいる
Clockwise3 : CornerState -> Type
Clockwise3 corner = isClockwise corner = True

||| エッジピースの状態 e の場所の番号に edgeRingSwaps f の付け替えを行うと、
||| f を反時計回りに 90 度回したあとの場所の番号になる
edgeTurned : (f : Face) -> (e : EdgeState) -> numberEdgePlace (rotateEdge f e) = swapNumbers (edgeRingSwaps f) (numberEdgePlace e)
edgeTurned f (a, b) =
  useSame _ _ (useFaces (\y => checkEdgeTurn f a y)
              (useFaces (\x => checkFaces (\y => checkEdgeTurn f x y))
              (useFaces (\g => checkFaces (\x => checkFaces (\y => checkEdgeTurn g x y))) edgeTurnWorks f) a) b)

||| 時計回りに並ぶコーナーピースの状態 c の場所の番号に cornerRingSwaps f の付け替えを行うと、
||| f を反時計回りに 90 度回したあとの場所の番号になる
cornerTurned : (f : Face) -> (c : CornerState) -> Clockwise3 c ->
               numberCornerPlace (rotateCorner f c) = swapNumbers (cornerRingSwaps f) (numberCornerPlace c)
cornerTurned f (a, b, c) valid =
  useSame _ _ (useImplied valid
    (useFaces (\z => checkCornerTurn f a b z)
    (useFaces (\y => checkFaces (\z => checkCornerTurn f a y z))
    (useFaces (\x => checkFaces (\y => checkFaces (\z => checkCornerTurn f x y z)))
    (useFaces (\g => checkFaces (\x => checkFaces (\y => checkFaces (\z => checkCornerTurn g x y z)))) cornerTurnWorks f) a) b) c))

||| edgeRingSwaps f のどの付け替えも、solved でのエッジピースの場所の番号の中で Usable である
edgeRingUsable : (f : Face) -> All (Usable Preservation.edgePlaces) (edgeRingSwaps f)
edgeRingUsable f = useUsable edgePlaces (edgeRingSwaps f) (useFaces (\g => areUsable edgePlaces (edgeRingSwaps g)) Refl f)

||| cornerRingSwaps f のどの付け替えも、solved でのコーナーピースの場所の番号の中で Usable である
cornerRingUsable : (f : Face) -> All (Usable Preservation.cornerPlaces) (cornerRingSwaps f)
cornerRingUsable f = useUsable cornerPlaces (cornerRingSwaps f) (useFaces (\g => areUsable cornerPlaces (cornerRingSwaps g)) Refl f)

||| edgeRingSwaps の付け替えは、どの面でも 3 個である
threeEdgeSwaps : (f : Face) -> length (edgeRingSwaps f) = 3
threeEdgeSwaps U = Refl
threeEdgeSwaps D = Refl
threeEdgeSwaps R = Refl
threeEdgeSwaps L = Refl
threeEdgeSwaps F = Refl
threeEdgeSwaps B = Refl

||| cornerRingSwaps の付け替えは、どの面でも 3 個である
threeCornerSwaps : (f : Face) -> length (cornerRingSwaps f) = 3
threeCornerSwaps U = Refl
threeCornerSwaps D = Refl
threeCornerSwaps R = Refl
threeCornerSwaps L = Refl
threeCornerSwaps F = Refl
threeCornerSwaps B = Refl

||| (a, b, c) が時計回りに並ばないか、f を反時計回りに 90 度回したあとも時計回りに並ぶとき True
checkStaysClockwise : Face -> Face -> Face -> Face -> Bool
checkStaysClockwise f a b c = not (isClockwise (a, b, c)) || isClockwise (rotateCorner f (a, b, c))

||| 時計回りに並ぶコーナーピースの状態は、f を反時計回りに 90 度回したあとも時計回りに並ぶ
staysClockwise : (f : Face) -> (c : CornerState) -> Clockwise3 c -> Clockwise3 (rotateCorner f c)
staysClockwise f (a, b, c) valid = useImplied valid
    (useFaces (\z => checkStaysClockwise f a b z)
    (useFaces (\y => checkFaces (\z => checkStaysClockwise f a y z))
    (useFaces (\x => checkFaces (\y => checkFaces (\z => checkStaysClockwise f x y z)))
    (useFaces (\g => checkFaces (\x => checkFaces (\y => checkFaces (\z => checkStaysClockwise g x y z)))) Refl f) a) b) c)

||| エッジピースの列 es が 12 か所のエッジピースの場所に 1 個ずつ、コーナーピースの列 cs が 8 か所のコーナーピースの場所に
||| 1 個ずつあり、cs のどの状態も時計回りに並ぶ
record PiecesArranged (es : List EdgeState) (cs : List CornerState) where
  constructor MkPiecesArranged
  edgesDistinct    : Distinct (map WellFormed.numberEdgePlace es)
  edgesFull        : Full Preservation.edgePlaces (map WellFormed.numberEdgePlace es)
  cornersDistinct  : Distinct (map WellFormed.numberCornerPlace cs)
  cornersFull      : Full Preservation.cornerPlaces (map WellFormed.numberCornerPlace cs)
  cornersClockwise : All Clockwise3 cs

||| エッジピースの列を f で反時計回りに 90 度回したあとの場所の番号の列は、
||| 回す前の番号の列のどの番号にも edgeRingSwaps f の付け替えを行った列と等しい
edgesTurned : (f : Face) -> (es : List EdgeState) ->
              map WellFormed.numberEdgePlace (map (rotateEdge f) es) = map (swapNumbers (edgeRingSwaps f)) (map WellFormed.numberEdgePlace es)
edgesTurned f [] = Refl
edgesTurned f (e :: es) = rewrite edgeTurned f e in rewrite edgesTurned f es in Refl

||| どれも時計回りに並ぶコーナーピースの列を f で反時計回りに 90 度回したあとの場所の番号の列は、
||| 回す前の番号の列のどの番号にも cornerRingSwaps f の付け替えを行った列と等しい
cornersTurned : (f : Face) -> (cs : List CornerState) -> All Clockwise3 cs ->
                map WellFormed.numberCornerPlace (map (rotateCorner f) cs) = map (swapNumbers (cornerRingSwaps f)) (map WellFormed.numberCornerPlace cs)
cornersTurned f [] _ = Refl
cornersTurned f (c :: cs) (valid :: valids) = rewrite cornerTurned f c valid in rewrite cornersTurned f cs valids in Refl

||| どれも時計回りに並ぶコーナーピースの列は、f を反時計回りに 90 度回したあとも、どれも時計回りに並ぶ
allStayClockwise : (f : Face) -> (cs : List CornerState) -> All Clockwise3 cs -> All Clockwise3 (map (rotateCorner f) cs)
allStayClockwise f [] _ = []
allStayClockwise f (c :: cs) (valid :: valids) = staysClockwise f c valid :: allStayClockwise f cs valids

||| PiecesArranged を満たすピースの列は、f を反時計回りに 90 度回したあとも PiecesArranged を満たす
quarterKeepsPieces : (f : Face) -> (es : List EdgeState) -> (cs : List CornerState) -> PiecesArranged es cs ->
                     PiecesArranged (map (rotateEdge f) es) (map (rotateCorner f) cs)
quarterKeepsPieces f es cs arranged = MkPiecesArranged
  (rewrite edgesTurned f es in listKeepsDistinct (edgeRingSwaps f) arranged.edgesDistinct)
  (rewrite edgesTurned f es in listKeepsFull (edgeRingSwaps f) (edgeRingUsable f) (arranged.edgesFull))
  (rewrite cornersTurned f cs arranged.cornersClockwise in listKeepsDistinct (cornerRingSwaps f) arranged.cornersDistinct)
  (rewrite cornersTurned f cs arranged.cornersClockwise in listKeepsFull (cornerRingSwaps f) (cornerRingUsable f) (arranged.cornersFull))
  (allStayClockwise f cs arranged.cornersClockwise)

||| エッジピースの場所の番号の列 startEdges を goalEdges に m 回、コーナーピースの場所の番号の列 startCorners を
||| goalCorners に n 回の位置の交換で移せて、m + n が偶数である
record EvenPieceSwaps (startEdges, goalEdges, startCorners, goalCorners : List Nat) where
  constructor MkEvenPieceSwaps
  m, n        : Nat
  even        : isOdd (m + n) = False
  edgeSwaps   : Swaps m startEdges goalEdges
  cornerSwaps : Swaps n startCorners goalCorners

||| PiecesArranged を満たすピースの列では、f を反時計回りに 90 度回す前と後のピースの場所の番号の列が、
||| EvenPieceSwaps の関係にある
quarterIsPieceSwaps : (f : Face) -> (es : List EdgeState) -> (cs : List CornerState) -> PiecesArranged es cs ->
                      EvenPieceSwaps (map WellFormed.numberEdgePlace es) (map WellFormed.numberEdgePlace (map (rotateEdge f) es))
                                     (map WellFormed.numberCornerPlace cs) (map WellFormed.numberCornerPlace (map (rotateCorner f) cs))
quarterIsPieceSwaps f es cs arranged =
  rewrite edgesTurned f es in
  rewrite cornersTurned f cs arranged.cornersClockwise in
  MkEvenPieceSwaps 3 3 Refl
    (replace {p = \k => Swaps k (map WellFormed.numberEdgePlace es) (map (swapNumbers (edgeRingSwaps f)) (map WellFormed.numberEdgePlace es))} (threeEdgeSwaps f)
      (doSwaps (edgeRingSwaps f) (edgeRingUsable f) arranged.edgesDistinct (arranged.edgesFull)))
    (replace {p = \k => Swaps k (map WellFormed.numberCornerPlace cs) (map (swapNumbers (cornerRingSwaps f)) (map WellFormed.numberCornerPlace cs))} (threeCornerSwaps f)
      (doSwaps (cornerRingSwaps f) (cornerRingUsable f) arranged.cornersDistinct (arranged.cornersFull)))

||| m + n が奇数かどうかは、m と n がそれぞれ奇数かどうかの xor で決まる
oddOfSum : (m, n : Nat) -> isOdd (m + n) = xor (isOdd m) (isOdd n)
oddOfSum Z n = sym (xorFalseNeutral (isOdd n))
oddOfSum (S m) n = trans (cong not (oddOfSum m n)) (notXor (isOdd m) (isOdd n))

||| xor (xor p q) (xor r s) は xor (xor p r) (xor q s) と等しい
mixXor : (p, q, r, s : Bool) -> xor (xor p q) (xor r s) = xor (xor p r) (xor q s)
mixXor p q r s =
  rewrite sym (xorAssociative p q (xor r s)) in rewrite swapXor q r s in xorAssociative p r (xor q s)

||| a + b と c + d が偶数なら、(a + c) + (b + d) も偶数である
sumEven : (a, b, c, d : Nat) -> isOdd (a + b) = False -> isOdd (c + d) = False -> isOdd ((a + c) + (b + d)) = False
sumEven a b c d first second =
  rewrite oddOfSum (a + c) (b + d) in rewrite oddOfSum a c in rewrite oddOfSum b d in
  rewrite mixXor (isOdd a) (isOdd c) (isOdd b) (isOdd d) in
  rewrite sym (oddOfSum a b) in rewrite sym (oddOfSum c d) in rewrite first in rewrite second in Refl

||| EvenPieceSwaps で 1 の列から 2 の列へ、2 の列から 3 の列へ移せるなら、1 の列から 3 の列へも EvenPieceSwaps で移せる
joinPieceSwaps : EvenPieceSwaps e1 e2 c1 c2 -> EvenPieceSwaps e2 e3 c2 c3 -> EvenPieceSwaps e1 e3 c1 c3
joinPieceSwaps (MkEvenPieceSwaps a b even edges corners) (MkEvenPieceSwaps c d even' edges' corners') =
  MkEvenPieceSwaps (a + c) (b + d) (sumEven a b c d even even') (joinSwaps edges edges') (joinSwaps corners corners')

||| ピースの列 es と cs が es' と cs' に変わったあとも PiecesArranged を満たし、
||| 変わる前と後のピースの場所の番号の列が EvenPieceSwaps の関係にある
PieceStep : (es, es' : List EdgeState) -> (cs, cs' : List CornerState) -> Type
PieceStep es es' cs cs' =
  (PiecesArranged es' cs',
   EvenPieceSwaps (map WellFormed.numberEdgePlace es) (map WellFormed.numberEdgePlace es')
                  (map WellFormed.numberCornerPlace cs) (map WellFormed.numberCornerPlace cs'))

||| PiecesArranged を満たすピースの列を f で反時計回りに 90 度回すと、その前後は PieceStep の関係にある
stepQuarter : (f : Face) -> (es : List EdgeState) -> (cs : List CornerState) -> PiecesArranged es cs ->
              PieceStep es (map (rotateEdge f) es) cs (map (rotateCorner f) cs)
stepQuarter f es cs arranged = (quarterKeepsPieces f es cs arranged, quarterIsPieceSwaps f es cs arranged)

||| PieceStep の関係を 2 つ続けても、PieceStep の関係になる
joinSteps : PieceStep es es' cs cs' -> PieceStep es' es'' cs' cs'' -> PieceStep es es'' cs cs''
joinSteps (_, first) (arranged, second) = (arranged, joinPieceSwaps first second)

||| PiecesArranged を満たすピースの列を 1 手回すと、その前後は PieceStep の関係にある
moveIsPieceSwaps : (move : Move) -> (es : List EdgeState) -> (cs : List CornerState) -> PiecesArranged es cs ->
                   PieceStep es (map (turnBy move) es) cs (map (turnBy move) cs)
moveIsPieceSwaps (f, Quarter) es cs arranged =
  rewrite mapPointwise (turnBy (f, Quarter)) (rotateEdge f) (\_ => Refl) es in
  rewrite mapPointwise (turnBy (f, Quarter)) (rotateCorner f) (\_ => Refl) cs in
  stepQuarter f es cs arranged
moveIsPieceSwaps (f, Half) es cs arranged =
  rewrite mapPointwise (turnBy (f, Half)) (\x => rotateEdge f (rotateEdge f x)) (\_ => Refl) es in
  rewrite mapPointwise (turnBy (f, Half)) (\x => rotateCorner f (rotateCorner f x)) (\_ => Refl) cs in
  rewrite sym (mapFusion (rotateEdge f) (rotateEdge f) es) in
  rewrite sym (mapFusion (rotateCorner f) (rotateCorner f) cs) in
  let once = stepQuarter f es cs arranged in joinSteps once (stepQuarter f _ _ (fst once))
moveIsPieceSwaps (f, ThreeQuarters) es cs arranged =
  rewrite mapPointwise (turnBy (f, ThreeQuarters)) (\x => rotateEdge f (rotateEdge f (rotateEdge f x))) (\_ => Refl) es in
  rewrite mapPointwise (turnBy (f, ThreeQuarters)) (\x => rotateCorner f (rotateCorner f (rotateCorner f x))) (\_ => Refl) cs in
  rewrite sym (mapFusion (rotateEdge f) (\x => rotateEdge f (rotateEdge f x)) es) in
  rewrite sym (mapFusion (rotateCorner f) (\x => rotateCorner f (rotateCorner f x)) cs) in
  rewrite sym (mapFusion (rotateEdge f) (rotateEdge f) es) in
  rewrite sym (mapFusion (rotateCorner f) (rotateCorner f) cs) in
  let once  = stepQuarter f es cs arranged
      twice = joinSteps once (stepQuarter f _ _ (fst once))
  in joinSteps twice (stepQuarter f _ _ (fst twice))

------------------------------------------------------------
-- 配置の条件から、12 か所と 8 か所にピースが 1 個ずつあることを示す
------------------------------------------------------------

||| 列の n 番目の要素。先頭を 0 番目と数え、列が短ければ other を返す
findAt : a -> Nat -> List a -> a
findAt other _     []        = other
findAt other Z     (x :: _)  = x
findAt other (S n) (_ :: xs) = findAt other n xs

||| solved で、番号 n のエッジピースの場所にあるピースの状態
getEdgeAt : Nat -> EdgeState
getEdgeAt n = findAt (U, U) n (toList Configuration.solved.edges)

||| solved で、番号 n のコーナーピースの場所にあるピースの状態
getCornerAt : Nat -> CornerState
getCornerAt n = findAt (U, U, U) n (toList Configuration.solved.corners)

||| 2 つ目のエッジピースの状態は、1 つ目の状態と同じか、シールを書く順を入れ替えたものである
data EdgeTurnOf : EdgeState -> EdgeState -> Type where
  EdgeSame    : EdgeTurnOf (a, b) (a, b)
  EdgeSwapped : EdgeTurnOf (a, b) (b, a)

||| 2 つ目のコーナーピースの状態は、1 つ目の状態と同じか、その 3 つの面の並びを 1 つか 2 つずらしたものである
data CornerTurnOf : CornerState -> CornerState -> Type where
  CornerSame  : CornerTurnOf (a, b, c) (a, b, c)
  CornerOnce  : CornerTurnOf (a, b, c) (b, c, a)
  CornerTwice : CornerTurnOf (a, b, c) (c, a, b)

||| エッジピースの状態が (a, b) と等しいかどうか
isPair : EdgeState -> Face -> Face -> Bool
isPair (x, y) a b = isSameFace x a && isSameFace y b

||| isPair p a b が True なら、p は (a, b) と等しい
usePair : (p : EdgeState) -> (a, b : Face) -> isPair p a b = True -> p = (a, b)
usePair (x, y) a b yes =
  rewrite useSameFace x a (andLeft yes) in rewrite useSameFace y b (andRight {p = isSameFace x a} yes) in Refl

||| コーナーピースの状態が (a, b, c) と等しいかどうか
isTriple : CornerState -> Face -> Face -> Face -> Bool
isTriple (x, y, z) a b c = isSameFace x a && (isSameFace y b && isSameFace z c)

||| isTriple p a b c が True なら、p は (a, b, c) と等しい
useTriple : (p : CornerState) -> (a, b, c : Face) -> isTriple p a b c = True -> p = (a, b, c)
useTriple (x, y, z) a b c yes =
  let rest = andRight {p = isSameFace x a} yes
  in rewrite useSameFace x a (andLeft yes) in
     rewrite useSameFace y b (andLeft rest) in
     rewrite useSameFace z c (andRight {p = isSameFace y b} rest) in Refl

||| (a, b) が同じ辺を共有しないか、solved で同じ場所にあるエッジピースの状態が (a, b) か (b, a) であるとき True
checkEdgeAt : Face -> Face -> Bool
checkEdgeAt a b = not (shareEdge (a, b)) || (let p = getEdgeAt (numberEdgePlace (a, b)) in isPair p a b || isPair p b a)

||| 同じ辺を共有する面を向くエッジピースの状態は、solved で同じ場所にあるピースの状態と同じか、
||| シールを書く順を入れ替えたものである
edgeAt : (e : EdgeState) -> Shares e -> EdgeTurnOf (getEdgeAt (numberEdgePlace e)) e
edgeAt (a, b) valid =
  case useOr (useImplied valid (useFaces (checkEdgeAt a) (useFaces (\x => checkFaces (\y => checkEdgeAt x y)) Refl a) b)) of
    Left yes  => rewrite usePair (getEdgeAt (numberEdgePlace (a, b))) a b yes in EdgeSame
    Right yes => rewrite usePair (getEdgeAt (numberEdgePlace (a, b))) b a yes in EdgeSwapped

||| (a, b, c) が時計回りに並ばないか、solved で同じ場所にあるコーナーピースの状態が、
||| (a, b, c) と同じか、その 3 つの面の並びをずらしたものであるとき True
checkCornerAt : Face -> Face -> Face -> Bool
checkCornerAt a b c = not (isClockwise (a, b, c)) ||
  (let p = getCornerAt (numberCornerPlace (a, b, c)) in isTriple p a b c || (isTriple p c a b || isTriple p b c a))

||| 時計回りに並ぶコーナーピースの状態は、solved で同じ場所にあるピースの状態と同じか、
||| その 3 つの面の並びを 1 つか 2 つずらしたものである
cornerAt : (c : CornerState) -> Clockwise3 c -> CornerTurnOf (getCornerAt (numberCornerPlace c)) c
cornerAt (a, b, c) valid =
  case useOr (useImplied valid
         (useFaces (checkCornerAt a b)
         (useFaces (\y => checkFaces (checkCornerAt a y))
         (useFaces (\x => checkFaces (\y => checkFaces (checkCornerAt x y))) Refl a) b) c)) of
    Left yes => rewrite useTriple (getCornerAt (numberCornerPlace (a, b, c))) a b c yes in CornerSame
    Right more => case useOr more of
      Left yes  => rewrite useTriple (getCornerAt (numberCornerPlace (a, b, c))) c a b yes in CornerOnce
      Right yes => rewrite useTriple (getCornerAt (numberCornerPlace (a, b, c))) b c a yes in CornerTwice

||| q が True なら、p || q も True である
orSkip : (p : Bool) -> {q : Bool} -> q = True -> (p || q) = True
orSkip True  _   = Refl
orSkip False yes = yes

||| p が True なら、p || q も True である
orHere : {p, q : Bool} -> p = True -> (p || q) = True
orHere {p = True}  _  = Refl
orHere {p = False} no = absurd no

||| 2 つの面の組を == で自分自身と比べると、True になる
export
pairSelf : (a, b : Face) -> ((a, b) == (a, b)) = True
pairSelf a b = rewrite checkFaceSelf a in checkFaceSelf b

||| 3 つの面の組を == で自分自身と比べると、True になる
export
tripleSelf : (a, b, c : Face) -> ((a, b, c) == (a, b, c)) = True
tripleSelf a b c = rewrite checkFaceSelf a in rewrite checkFaceSelf b in checkFaceSelf c

||| どちらも状態 t と EdgeTurnOf の関係にある 2 つのエッジピースの状態は、同じ場所にある
edgePlaceSame : {t, d, e : EdgeState} -> EdgeTurnOf t d -> EdgeTurnOf t e -> (MkEdgePlace d == MkEdgePlace e) = True
edgePlaceSame {t = (a, b)} EdgeSame    EdgeSame    = orHere (pairSelf a b)
edgePlaceSame {t = (a, b)} EdgeSame    EdgeSwapped = orSkip ((a, b) == (b, a)) (pairSelf b a)
edgePlaceSame {t = (a, b)} EdgeSwapped EdgeSame    = orSkip ((b, a) == (a, b)) (pairSelf a b)
edgePlaceSame {t = (a, b)} EdgeSwapped EdgeSwapped = orHere (pairSelf b a)

||| どちらも状態 t と CornerTurnOf の関係にある 2 つのコーナーピースの状態は、同じ場所にある
cornerPlaceSame : {t, d, e : CornerState} -> CornerTurnOf t d -> CornerTurnOf t e -> (MkCornerPlace d == MkCornerPlace e) = True
cornerPlaceSame {t = (a, b, c)} CornerSame  CornerSame  = orHere (tripleSelf a b c)
cornerPlaceSame {t = (a, b, c)} CornerSame  CornerOnce  = orSkip ((a, b, c) == (b, c, a)) (orHere (tripleSelf b c a))
cornerPlaceSame {t = (a, b, c)} CornerSame  CornerTwice = orSkip ((a, b, c) == (c, a, b)) (orSkip ((b, c, a) == (c, a, b)) (tripleSelf c a b))
cornerPlaceSame {t = (a, b, c)} CornerOnce  CornerSame  = orSkip ((b, c, a) == (a, b, c)) (orSkip ((c, a, b) == (a, b, c)) (tripleSelf a b c))
cornerPlaceSame {t = (a, b, c)} CornerOnce  CornerOnce  = orHere (tripleSelf b c a)
cornerPlaceSame {t = (a, b, c)} CornerOnce  CornerTwice = orSkip ((b, c, a) == (c, a, b)) (orHere (tripleSelf c a b))
cornerPlaceSame {t = (a, b, c)} CornerTwice CornerSame  = orSkip ((c, a, b) == (a, b, c)) (orHere (tripleSelf a b c))
cornerPlaceSame {t = (a, b, c)} CornerTwice CornerOnce  = orSkip ((c, a, b) == (b, c, a)) (orSkip ((a, b, c) == (b, c, a)) (tripleSelf b c a))
cornerPlaceSame {t = (a, b, c)} CornerTwice CornerTwice = orHere (tripleSelf c a b)

||| 同じ辺を共有する面を向く 2 つのエッジピースが別の場所にあれば、場所の番号も異なる
edgesApart : (d, e : EdgeState) -> Shares d -> Shares e -> (MkEdgePlace d == MkEdgePlace e) = False -> Not (numberEdgePlace d = numberEdgePlace e)
edgesApart d e validD validE different same =
  falseNotTrue (edgePlaceSame (replace {p = \n => EdgeTurnOf (getEdgeAt n) d} same (edgeAt d validD)) (edgeAt e validE)) different

||| 時計回りに並ぶ 2 つのコーナーピースが別の場所にあれば、場所の番号も異なる
cornersApart : (d, e : CornerState) -> Clockwise3 d -> Clockwise3 e -> (MkCornerPlace d == MkCornerPlace e) = False -> Not (numberCornerPlace d = numberCornerPlace e)
cornersApart d e validD validE different same =
  falseNotTrue (cornerPlaceSame (replace {p = \n => CornerTurnOf (getCornerAt n) d} same (cornerAt d validD)) (cornerAt e validE)) different

||| valid を満たすピースどうしは、場所が異なれば番号も異なるとする。
||| どれも valid を満たすピースの列で場所に重複がなければ、番号にも重複がない
placesDistinct : Eq place => {0 valid : piece -> Type} -> (getPlaceOf : piece -> place) -> (number : piece -> Nat) ->
                 ((d, e : piece) -> valid d -> valid e -> (getPlaceOf d == getPlaceOf e) = False -> Not (number d = number e)) ->
                 (pieces : List piece) -> All valid pieces -> hasNoDuplicates (map getPlaceOf pieces) = True -> Distinct (map number pieces)
placesDistinct getPlaceOf number separate [] _ _ = []
placesDistinct getPlaceOf number separate (d :: ds) (validD :: valids) yes =
  go ds valids (useNone (getPlaceOf d) (map getPlaceOf ds) (useNot (andLeft yes)))
    :: placesDistinct getPlaceOf number separate ds valids (andRight {p = not (elem (getPlaceOf d) (map getPlaceOf ds))} yes)
  where
    ||| es のどのピースも d と場所が異なるなら、どれも d と番号が異なる
    go : (es : List piece) -> All valid es -> All (\y => (getPlaceOf d == y) = False) (map getPlaceOf es) -> All (\n => Not (number d = n)) (map number es)
    go [] _ _ = []
    go (e :: es) (validE :: valids) (no :: nos) = separate d e validD validE no :: go es valids nos

||| (a, b) が同じ辺を共有しないか、その場所の番号が solved でのエッジピースの場所の番号のどれかであるとき True
checkEdgeKnown : Face -> Face -> Bool
checkEdgeKnown a b = not (shareEdge (a, b)) || elem (numberEdgePlace (a, b)) edgePlaces

||| 同じ辺を共有する面を向くエッジピースの場所の番号は、solved でのエッジピースの場所の番号のどれかである
edgeKnown : (e : EdgeState) -> Shares e -> Elem (numberEdgePlace e) Preservation.edgePlaces
edgeKnown (a, b) valid = useHas _ _ (useImplied valid (useFaces (checkEdgeKnown a) (useFaces (\x => checkFaces (checkEdgeKnown x)) Refl a) b))

||| (a, b, c) が時計回りに並ばないか、その場所の番号が solved でのコーナーピースの場所の番号のどれかであるとき True
checkCornerKnown : Face -> Face -> Face -> Bool
checkCornerKnown a b c = not (isClockwise (a, b, c)) || elem (numberCornerPlace (a, b, c)) cornerPlaces

||| 時計回りに並ぶコーナーピースの場所の番号は、solved でのコーナーピースの場所の番号のどれかである
cornerKnown : (c : CornerState) -> Clockwise3 c -> Elem (numberCornerPlace c) Preservation.cornerPlaces
cornerKnown (a, b, c) valid = useHas _ _ (useImplied valid
  (useFaces (checkCornerKnown a b) (useFaces (\y => checkFaces (checkCornerKnown a y))
  (useFaces (\x => checkFaces (\y => checkFaces (checkCornerKnown x y))) Refl a) b) c))

||| valid を満たすピースの番号がいつも universe にあるなら、どれも valid を満たすピースの列の番号も、どれも universe にある
allKnown : {0 valid : piece -> Type} -> (number : piece -> Nat) -> {universe : List Nat} -> ((d : piece) -> valid d -> Elem (number d) universe) ->
           (pieces : List piece) -> All valid pieces -> All (\n => Elem n universe) (map number pieces)
allKnown number known [] _ = []
allKnown number known (d :: ds) (valid :: valids) = known d valid :: allKnown number known ds valids

||| エッジピースがどれも同じ辺を共有する面を向き、コーナーピースがどれも時計回りに並び、
||| どちらもピースの場所に重複がなければ、PiecesArranged を満たす
arrangePieces : (edges : Vect 12 EdgeState) -> (corners : Vect 8 CornerState) ->
                all WellFormed.shareEdge edges = True -> all WellFormed.isClockwise corners = True ->
                hasNoDuplicates (map MkEdgePlace (toList edges)) = True -> hasNoDuplicates (map MkCornerPlace (toList corners)) = True ->
                PiecesArranged (toList edges) (toList corners)
arrangePieces edges corners edgesFit cornersFit noEdges noCorners =
  let validE = useAll shareEdge edges edgesFit
      validC = useAll isClockwise corners cornersFit
      distinctE = placesDistinct MkEdgePlace numberEdgePlace edgesApart (toList edges) validE noEdges
      distinctC = placesDistinct MkCornerPlace numberCornerPlace cornersApart (toList corners) validC noCorners
  in MkPiecesArranged
       distinctE
       (coverAll _ edgePlaces distinctE (allKnown numberEdgePlace edgeKnown (toList edges) validE) (trans (Data.List.lengthMap {f = numberEdgePlace} (toList edges)) (toListLength edges)))
       distinctC
       (coverAll _ cornerPlaces distinctC (allKnown numberCornerPlace cornerKnown (toList corners) validC) (trans (Data.List.lengthMap {f = numberCornerPlace} (toList corners)) (toListLength corners)))
       validC

------------------------------------------------------------
-- ピースの位置の交換の回数は偶数である
------------------------------------------------------------

||| どのピースの場所の番号の列も、EvenPieceSwaps で自分自身に移せる
noPieceSwaps : (es, cs : List Nat) -> EvenPieceSwaps es es cs cs
noPieceSwaps es cs = MkEvenPieceSwaps 0 0 Refl Done Done

||| PiecesArranged を満たす状態では、moves の手を先頭から順に回す前と後のピースの場所の番号の列が、
||| EvenPieceSwaps の関係にある
turnsArePieceSwaps : (moves : List Move) -> (config : Configuration) -> PiecesArranged (toList config.edges) (toList config.corners) ->
                     EvenPieceSwaps (map WellFormed.numberEdgePlace (toList config.edges)) (map WellFormed.numberEdgePlace (toList (turnAll moves config).edges))
                                    (map WellFormed.numberCornerPlace (toList config.corners)) (map WellFormed.numberCornerPlace (toList (turnAll moves config).corners))
turnsArePieceSwaps [] config _ = noPieceSwaps _ _
turnsArePieceSwaps (move :: moves) (MkConfiguration edges corners) arranged =
  let step = moveIsPieceSwaps move (toList edges) (toList corners) arranged
      listedE = toListMap (turnBy move) edges
      listedC = toListMap (turnBy move) corners
      first : EvenPieceSwaps (map WellFormed.numberEdgePlace (toList edges)) (map WellFormed.numberEdgePlace (toList (map (turnBy move) edges)))
                             (map WellFormed.numberCornerPlace (toList corners)) (map WellFormed.numberCornerPlace (toList (map (turnBy move) corners)))
            = rewrite listedE in rewrite listedC in snd step
      next  : PiecesArranged (toList (map (turnBy move) edges)) (toList (map (turnBy move) corners))
            = rewrite listedE in rewrite listedC in fst step
  in joinPieceSwaps first (turnsArePieceSwaps moves (turn move (MkConfiguration edges corners)) next)

||| ピースの場所の番号の列を、エッジピースとコーナーピースを合わせて times 回の位置の交換で、solved での番号の列にできる
record SolvedByPieceSwaps (times : Nat) (config : Configuration) where
  constructor MkSolvedByPieceSwaps
  edgeTimes, cornerTimes : Nat
  addsUp      : times = edgeTimes + cornerTimes
  edgeSwaps   : Swaps edgeTimes (map WellFormed.numberEdgePlace (toList config.edges)) Preservation.edgePlaces
  cornerSwaps : Swaps cornerTimes (map WellFormed.numberCornerPlace (toList config.corners)) Preservation.cornerPlaces

||| エッジピースがどれも同じ辺を共有する面を向き、コーナーピースがどれも時計回りに並び、どちらもピースの場所に重複がない
record PiecesFilled (config : Configuration) where
  constructor MkPiecesFilled
  edgesFit    : all WellFormed.shareEdge config.edges = True
  cornersFit  : all WellFormed.isClockwise config.corners = True
  edgesOnce   : hasNoDuplicates (map MkEdgePlace (toList config.edges)) = True
  cornersOnce : hasNoDuplicates (map MkCornerPlace (toList config.corners)) = True

||| evenPieceSwaps の条件は、状態 config を solved にするために必要である。
||| PiecesFilled を満たし solved にできる状態では、SolvedByPieceSwaps の交換の回数は偶数である
requireEvenPieceSwaps : {config : Configuration} -> {times : Nat} ->
                        PiecesFilled config -> Solvable config -> SolvedByPieceSwaps times config -> isEven times = True
requireEvenPieceSwaps filled (moves ** done) (MkSolvedByPieceSwaps e c addsUp edgeSwaps cornerSwaps) =
  let MkEvenPieceSwaps m n even byEdges byCorners =
        turnsArePieceSwaps moves config (arrangePieces config.edges config.corners filled.edgesFit filled.cornersFit filled.edgesOnce filled.cornersOnce)
      byEdges'   = replace {p = \goal => Swaps m (map WellFormed.numberEdgePlace (toList config.edges)) (map WellFormed.numberEdgePlace (toList goal.edges))} done byEdges
      byCorners' = replace {p = \goal => Swaps n (map WellFormed.numberCornerPlace (toList config.corners)) (map WellFormed.numberCornerPlace (toList goal.corners))} done byCorners
      odd : (isOdd (e + c) = False)
          = trans (oddOfSum e c)
              (trans (cong (\p => xor p (isOdd c)) (keepParity edgeSwaps byEdges'))
              (trans (cong (xor (isOdd m)) (keepParity cornerSwaps byCorners'))
              (trans (sym (oddOfSum m n)) even)))
  in evenIfNotOdd times (trans (cong isOdd addsUp) odd)

||| needsOddPieceSwaps config の値は、SolvedByPieceSwaps の交換の回数が奇数かどうかと一致する
matchPieceSwapCount : {config : Configuration} -> {times : Nat} -> SolvedByPieceSwaps times config -> isOdd times = needsOddPieceSwaps config
matchPieceSwapCount (MkSolvedByPieceSwaps e c addsUp edgeSwaps cornerSwaps) =
  trans (cong isOdd addsUp) (trans (oddOfSum e c)
    (sym (trans (cong (\p => xor p (needsOddSwaps (map WellFormed.numberCornerPlace (toList config.corners)))) (count edgeSwaps Refl))
                (cong (xor (isOdd e)) (count cornerSwaps Refl)))))
  where
    ||| needsOddSwaps goal が False の列 goal に位置の交換 k 回で移せるなら、needsOddSwaps start は k が奇数かどうかと等しい
    count : {k : Nat} -> {goal : List Nat} -> Swaps k start goal -> needsOddSwaps goal = False -> needsOddSwaps start = isOdd k
    count swaps sorted = trans (flipBySwaps swaps) (trans (cong (xor (isOdd k)) sorted) (dropFalse (isOdd k)))

||| EvenPieceSwaps の関係にある前後の列では、エッジピースの列とコーナーピースの列の needsOddSwaps の xor が等しい
keepPieceParity : {e1, e2, c1, c2 : List Nat} -> EvenPieceSwaps e1 e2 c1 c2 ->
                  xor (needsOddSwaps e1) (needsOddSwaps c1) = xor (needsOddSwaps e2) (needsOddSwaps c2)
keepPieceParity (MkEvenPieceSwaps m n even edges corners) =
  trans (cong (\p => xor p (needsOddSwaps c1)) (flipBySwaps edges))
    (trans (cong (xor (xor (isOdd m) (needsOddSwaps e2))) (flipBySwaps corners))
    (trans (mixXor (isOdd m) (needsOddSwaps e2) (isOdd n) (needsOddSwaps c2))
           (trans (cong (\p => xor p (xor (needsOddSwaps e2) (needsOddSwaps c2))) (trans (sym (oddOfSum m n)) even))
                  (xorFalseNeutral (xor (needsOddSwaps e2) (needsOddSwaps c2))))))

||| config が WellFormed なら、1 手回したあとの状態も evenPieceSwaps の条件を満たす
turnKeepsEvenPieces : (move : Move) -> (config : Configuration) -> WellFormed config -> needsOddPieceSwaps (turn move config) = False
turnKeepsEvenPieces move (MkConfiguration edges corners) wellFormed =
  let (_, swaps) = moveIsPieceSwaps move (toList edges) (toList corners)
                     (arrangePieces edges corners wellFormed.edgesFit wellFormed.cornersFit wellFormed.noDuplicateEdgePlaces wellFormed.noDuplicateCornerPlaces)
  in rewrite toListMap (turnBy move) edges in
     rewrite toListMap (turnBy move) corners in
     trans (sym (keepPieceParity swaps)) wellFormed.evenPieceSwaps

------------------------------------------------------------
-- 4 の条件についての証明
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

||| hasNoDuplicates ns が True なら、ns に重複はない
distinctNumbers : (ns : List Nat) -> hasNoDuplicates ns = True -> Distinct ns
distinctNumbers [] _ = []
distinctNumbers (n :: ns) yes = go ns (useNone n ns (useNot (andLeft yes))) :: distinctNumbers ns (andRight {p = not (elem n ns)} yes)
  where
    ||| ms のどの番号も n と == で比べて False なら、どれも n と異なる
    go : (ms : List Nat) -> All (\m => (n == m) = False) ms -> All (\m => Not (n = m)) ms
    go [] _ = []
    go (m :: ms) (no :: nos) = useDifferent n m no :: go ms nos

||| universe のどの番号も xs にあるという事実を、All の形に直す
allFull : (universe : List Nat) -> {xs : List Nat} -> ((u : Nat) -> Elem u universe -> Elem u xs) -> All (\u => Elem u xs) universe
allFull [] _ = []
allFull (u :: us) found = found u Here :: allFull us (\v, later => found v (There later))

||| f を反時計回りに 90 度回したとき、コーナーピースの場所の番号 n にあるピースのひねりの数が増える量
shiftTwist : (f : Face) -> (n : Nat) -> Fin 3
shiftTwist f n = measureTwist (rotateCorner f (getCornerAt n))

||| (a, b, c) が時計回りに並ばないか、f を反時計回りに 90 度回したあとのひねりの数が、
||| 回す前のひねりの数に shiftTwist の量を足したものと等しいとき True
checkShift : Face -> Face -> Face -> Face -> Bool
checkShift f a b c = not (isClockwise (a, b, c)) ||
  finToNat (measureTwist (rotateCorner f (a, b, c))) == finToNat (addTwist (shiftTwist f (numberCornerPlace (a, b, c))) (measureTwist (a, b, c)))

||| どの面 f と、どの面の組 (a, b, c) についても、checkShift f a b c が True である
shiftWorks : checkFaces (\f => checkFaces (\a => checkFaces (\b => checkFaces (\c => Preservation.checkShift f a b c)))) = True
shiftWorks = Refl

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

||| 時計回りに並ぶコーナーピースを f で反時計回りに 90 度回すと、ひねりの数は、ピースのある場所だけで決まる量だけ増える
shiftByPlace : (f : Face) -> (c : CornerState) -> Clockwise3 c ->
               measureTwist (rotateCorner f c) = addTwist (shiftTwist f (numberCornerPlace c)) (measureTwist c)
shiftByPlace f (a, b, c) valid =
  sameTwist _ _ (useImplied valid
    (useFaces (checkShift f a b)
    (useFaces (\y => checkFaces (checkShift f a y))
    (useFaces (\x => checkFaces (\y => checkFaces (checkShift f x y)))
    (useFaces (\g => checkFaces (\x => checkFaces (\y => checkFaces (checkShift g x y)))) shiftWorks f) a) b) c))

||| f を反時計回りに 90 度回したとき、8 か所での shiftTwist の量の合計を 3 で割った余りは 0 である
shiftsCancel : (f : Face) -> addUp (map (shiftTwist f) Preservation.cornerPlaces) = 0
shiftsCancel U = Refl
shiftsCancel D = Refl
shiftsCancel R = Refl
shiftsCancel L = Refl
shiftsCancel F = Refl
shiftsCancel B = Refl

||| 時計回りに並ぶコーナーピースの列を f で反時計回りに 90 度回したあとのひねりの数の合計は、
||| 回す前の合計に、各ピースの場所での shiftTwist の量の合計を足したものである
splitShifts : (f : Face) -> (cs : List CornerState) -> All Clockwise3 cs ->
              addUp (map WellFormed.measureTwist (map (rotateCorner f) cs)) =
              addTwist (addUp (map (shiftTwist f) (map WellFormed.numberCornerPlace cs))) (addUp (map WellFormed.measureTwist cs))
splitShifts f [] _ = Refl
splitShifts f (c :: cs) (valid :: valids) =
  rewrite shiftByPlace f c valid in rewrite splitShifts f cs valids in
  addPairs (shiftTwist f (numberCornerPlace c)) (measureTwist c) (addUp (map (shiftTwist f) (map numberCornerPlace cs))) (addUp (map measureTwist cs))

||| PiecesArranged を満たし、コーナーピースが 8 個なら、f を反時計回りに 90 度回しても、
||| ひねりの数の合計を 3 で割った余りは変わらない
quarterKeepsTwists : (f : Face) -> (es : List EdgeState) -> (cs : List CornerState) -> PiecesArranged es cs -> length cs = 8 ->
                     addUp (map WellFormed.measureTwist (map (rotateCorner f) cs)) = addUp (map WellFormed.measureTwist cs)
quarterKeepsTwists f es cs arranged eight =
  let covered = sameTotal (shiftTwist f) cornerPlaces (map numberCornerPlace cs) (distinctNumbers cornerPlaces Refl)
                  (allFull cornerPlaces (\u, known => arranged.cornersFull known))
                  (sym (trans (Data.List.lengthMap {f = WellFormed.numberCornerPlace} cs) eight))
  in trans (splitShifts f cs arranged.cornersClockwise)
           (cong (\amount => addTwist amount (addUp (map WellFormed.measureTwist cs))) (trans (sym covered) (shiftsCancel f)))

||| PiecesArranged を満たし、コーナーピースが 8 個なら、1 手回しても、ひねりの数の合計を 3 で割った余りは変わらない
moveKeepsTwists : (move : Move) -> (es : List EdgeState) -> (cs : List CornerState) -> PiecesArranged es cs -> length cs = 8 ->
                  addUp (map WellFormed.measureTwist (map (turnBy move) cs)) = addUp (map WellFormed.measureTwist cs)
moveKeepsTwists (f, Quarter) es cs arranged eight =
  rewrite mapPointwise (turnBy (f, Quarter)) (rotateCorner f) (\_ => Refl) cs in
  quarterKeepsTwists f es cs arranged eight
moveKeepsTwists (f, Half) es cs arranged eight =
  rewrite mapPointwise (turnBy (f, Half)) (\x => rotateCorner f (rotateCorner f x)) (\_ => Refl) cs in
  rewrite sym (mapFusion (rotateCorner f) (rotateCorner f) cs) in
  let once = quarterKeepsPieces f es cs arranged
      eight1 = trans (Data.List.lengthMap {f = rotateCorner f} cs) eight
  in trans (quarterKeepsTwists f _ _ once eight1) (quarterKeepsTwists f es cs arranged eight)
moveKeepsTwists (f, ThreeQuarters) es cs arranged eight =
  rewrite mapPointwise (turnBy (f, ThreeQuarters)) (\x => rotateCorner f (rotateCorner f (rotateCorner f x))) (\_ => Refl) cs in
  rewrite sym (mapFusion (rotateCorner f) (\x => rotateCorner f (rotateCorner f x)) cs) in
  rewrite sym (mapFusion (rotateCorner f) (rotateCorner f) cs) in
  let once = quarterKeepsPieces f es cs arranged
      twice = quarterKeepsPieces f _ _ once
      eight1 = trans (Data.List.lengthMap {f = rotateCorner f} cs) eight
      eight2 = trans (Data.List.lengthMap {f = rotateCorner f} (map (rotateCorner f) cs)) eight1
  in trans (quarterKeepsTwists f _ _ twice eight2) (trans (quarterKeepsTwists f _ _ once eight1) (quarterKeepsTwists f es cs arranged eight))

||| PiecesArranged を満たす状態では、1 手回しても sumTwists は変わらない
moveKeepsSum : (move : Move) -> (config : Configuration) -> PiecesArranged (toList config.edges) (toList config.corners) ->
               sumTwists (turn move config) = sumTwists config
moveKeepsSum move (MkConfiguration edges corners) arranged =
  rewrite toListMap (turnBy move) corners in
  moveKeepsTwists move (toList edges) (toList corners) arranged (toListLength corners)

||| PiecesArranged を満たす状態は、1 手回したあとも PiecesArranged を満たす
arrangedAfter : (move : Move) -> (config : Configuration) -> PiecesArranged (toList config.edges) (toList config.corners) ->
                PiecesArranged (toList (turn move config).edges) (toList (turn move config).corners)
arrangedAfter move (MkConfiguration edges corners) arranged =
  rewrite toListMap (turnBy move) edges in rewrite toListMap (turnBy move) corners in
  fst (moveIsPieceSwaps move (toList edges) (toList corners) arranged)

||| PiecesArranged を満たす状態では、moves の手を先頭から順に回しても sumTwists は変わらない
turnsKeepSum : (moves : List Move) -> (config : Configuration) -> PiecesArranged (toList config.edges) (toList config.corners) ->
               sumTwists (turnAll moves config) = sumTwists config
turnsKeepSum [] config _ = Refl
turnsKeepSum (move :: moves) config arranged =
  trans (turnsKeepSum moves (turn move config) (arrangedAfter move config arranged)) (moveKeepsSum move config arranged)

||| twistsDivisible の条件は、状態 config を solved にするために必要である。
||| PiecesFilled を満たし solved にできる状態では、sumTwists は 0 である
requireTwists : {config : Configuration} -> PiecesFilled config -> Solvable config -> sumTwists config = 0
requireTwists filled (moves ** done) =
  trans (sym (turnsKeepSum moves config (arrangePieces config.edges config.corners filled.edgesFit filled.cornersFit filled.edgesOnce filled.cornersOnce)))
        (cong sumTwists done)

||| config が WellFormed なら、1 手回したあとの状態も twistsDivisible の条件を満たす
turnKeepsTwists : (move : Move) -> (config : Configuration) -> WellFormed config -> sumTwists (turn move config) = 0
turnKeepsTwists move config wellFormed =
  trans (moveKeepsSum move config (arrangePieces config.edges config.corners wellFormed.edgesFit wellFormed.cornersFit
                                                 wellFormed.noDuplicateEdgePlaces wellFormed.noDuplicateCornerPlaces))
        wellFormed.twistsDivisible

------------------------------------------------------------
-- 面を回しても、すべての条件が保たれることの証明
------------------------------------------------------------

||| Vect のどの要素でも p が True なら、all p の結果は True である
allBack : (p : a -> Bool) -> (xs : Vect n a) -> All (\x => p x = True) (toList xs) -> all p xs = True
allBack p xs each = go True xs Refl each
  where
    ||| all の計算の途中の値 done が True で、ys のどの要素でも p が True なら、計算を続けた結果も True である
    go : (done : Lazy Bool) -> (ys : Vect k a) -> force done = True -> All (\x => p x = True) (toList ys) ->
         force (foldl (\so, x => force so && p x) done ys) = True
    go done [] yes _ = yes
    go done (y :: ys) yes each =
      let (this :: later) : All (\x => p x = True) (y :: toList ys) = rewrite sym (toListCons y ys) in each
      in go (force done && p y) ys (rewrite yes in this) later

||| ys のどの要素も x と == で等しくないなら、elem x ys は False である
noneBack : Eq a => (x : a) -> (ys : List a) -> All (\y => (x == y) = False) ys -> elem x ys = False
noneBack x ys = go False ys Refl
  where
    ||| elem の計算の途中の値 found が False で、zs のどの要素も x と == で等しくないなら、計算を続けた結果も False である
    go : (found : Lazy Bool) -> (zs : List a) -> force found = False -> All (\y => (x == y) = False) zs ->
         force (foldl (\so, y => force so || (x == y)) found zs) = False
    go found [] no _ = no
    go found (z :: zs) no (this :: later) = go (force found || (x == z)) zs (rewrite no in this) later

||| keep を満たす値を f で移した値も keep を満たすなら、どの要素も keep を満たす列の各要素を f で移した列も、
||| どの要素も keep を満たす
allMapped : {0 keep : a -> Type} -> (f : a -> a) -> ((x : a) -> keep x -> keep (f x)) -> (xs : List a) -> All keep xs -> All keep (map f xs)
allMapped f kept [] _ = []
allMapped f kept (x :: xs) (this :: later) = kept x this :: allMapped f kept xs later

||| (a, b) が同じ辺を共有しないか、f を反時計回りに 90 度回したあとのエッジピースの状態も同じ辺を共有するとき True
checkStaysShared : Face -> Face -> Face -> Bool
checkStaysShared f a b = not (shareEdge (a, b)) || shareEdge (rotateEdge f (a, b))

||| 同じ辺を共有する面を向くエッジピースは、f を反時計回りに 90 度回したあとも、同じ辺を共有する面を向く
quarterStaysShared : (f : Face) -> (e : EdgeState) -> Shares e -> Shares (rotateEdge f e)
quarterStaysShared f (a, b) shared = useImplied shared
  (useFaces (checkStaysShared f a)
  (useFaces (\x => checkFaces (checkStaysShared f x))
  (useFaces (\g => checkFaces (\x => checkFaces (checkStaysShared g x))) Refl f) a) b)

||| 同じ辺を共有する面を向くエッジピースは、1 手回したあとも、同じ辺を共有する面を向く
staysShared : (move : Move) -> (e : EdgeState) -> Shares e -> Shares (turnBy move e)
staysShared (f, Quarter)       e shared = quarterStaysShared f _ shared
staysShared (f, Half)          e shared = quarterStaysShared f _ (quarterStaysShared f _ shared)
staysShared (f, ThreeQuarters) e shared = quarterStaysShared f _ (quarterStaysShared f _ (quarterStaysShared f _ shared))

||| a == b が False か、isSameFace a b が True のとき True
checkSameFace : Face -> Face -> Bool
checkSameFace a b = not (a == b) || isSameFace a b

||| == で比べて等しい 2 つの面は、同じ面である
useEqual : (a, b : Face) -> (a == b) = True -> a = b
useEqual a b same = useSameFace a b (useImplied same
  (useFaces (checkSameFace a) (useFaces (\x => checkFaces (checkSameFace x)) Refl a) b))

||| == で比べて等しい 2 つの面の組は、等しい
export
useEqualPair : (a, b, x, y : Face) -> ((a, b) == (x, y)) = True -> (a, b) = (x, y)
useEqualPair a b x y same =
  rewrite useEqual a x (andLeft same) in rewrite useEqual b y (andRight {p = a == x} same) in Refl

||| == で比べて等しい 3 つの面の組は、等しい
export
useEqualTriple : (a, b, c, x, y, z : Face) -> ((a, b, c) == (x, y, z)) = True -> (a, b, c) = (x, y, z)
useEqualTriple a b c x y z same =
  let rest = andRight {p = a == x} same
  in rewrite useEqual a x (andLeft same) in rewrite useEqual b y (andLeft rest) in rewrite useEqual c z (andRight {p = b == y} rest) in Refl

||| エッジピースの状態 (a, b) と、シールを書く順を入れ替えた (b, a) の場所の番号が等しいとき True
checkEdgeNumber : Face -> Face -> Bool
checkEdgeNumber a b = numberEdgePlace (a, b) == numberEdgePlace (b, a)

||| コーナーピースの状態 (a, b, c) と、面の並びを 1 つずらした (b, c, a) の場所の番号が等しいとき True
checkCornerNumber : Face -> Face -> Face -> Bool
checkCornerNumber a b c = numberCornerPlace (a, b, c) == numberCornerPlace (b, c, a)

||| コーナーピースの状態の 3 つの面の並びを 1 つずらしても、場所の番号は変わらない
turnedNumber : (a, b, c : Face) -> numberCornerPlace (a, b, c) = numberCornerPlace (b, c, a)
turnedNumber a b c = useSame _ _
  (useFaces (checkCornerNumber a b)
  (useFaces (\y => checkFaces (checkCornerNumber a y))
  (useFaces (\x => checkFaces (\y => checkFaces (checkCornerNumber x y))) Refl a) b) c)

||| 同じ場所にある 2 つのエッジピースの状態は、場所の番号も同じである
edgeNumberSame : (d, e : EdgeState) -> (MkEdgePlace d == MkEdgePlace e) = True -> numberEdgePlace d = numberEdgePlace e
edgeNumberSame (a, b) (x, y) same = case useOr same of
  Left  one => cong numberEdgePlace (useEqualPair a b x y one)
  Right one => trans (useSame _ _ (useFaces (checkEdgeNumber a) (useFaces (\u => checkFaces (checkEdgeNumber u)) Refl a) b))
                     (cong numberEdgePlace (useEqualPair b a x y one))

||| 同じ場所にある 2 つのコーナーピースの状態は、場所の番号も同じである
cornerNumberSame : (d, e : CornerState) -> (MkCornerPlace d == MkCornerPlace e) = True -> numberCornerPlace d = numberCornerPlace e
cornerNumberSame (a, b, c) (x, y, z) same = case useOr same of
  Left  one  => cong numberCornerPlace (useEqualTriple a b c x y z one)
  Right more => case useOr more of
    Left  one => trans (turnedNumber a b c) (cong numberCornerPlace (useEqualTriple b c a x y z one))
    Right one => trans (turnedNumber a b c) (trans (turnedNumber b c a) (cong numberCornerPlace (useEqualTriple c a b x y z one)))

||| 場所が同じなら番号も同じであるピースの列で、番号に重複がなければ、場所にも重複がない
numbersToPlaces : Eq place => (getPlaceOf : piece -> place) -> (number : piece -> Nat) ->
                  ((d, e : piece) -> (getPlaceOf d == getPlaceOf e) = True -> number d = number e) ->
                  (pieces : List piece) -> Distinct (map number pieces) -> hasNoDuplicates (map getPlaceOf pieces) = True
numbersToPlaces getPlaceOf number same [] _ = Refl
numbersToPlaces getPlaceOf number same (d :: ds) (new :: distinct) =
  rewrite noneBack (getPlaceOf d) (map getPlaceOf ds) (go ds new) in numbersToPlaces getPlaceOf number same ds distinct
  where
    ||| d と e の番号が異なるなら、d と e の場所は == で比べて等しくない
    apartFrom : (e : piece) -> Not (number d = number e) -> (getPlaceOf d == getPlaceOf e) = False
    apartFrom e differs with (getPlaceOf d == getPlaceOf e) proof equal
      _ | True  = absurd (differs (same d e equal))
      _ | False = Refl
    ||| es のどのピースも d と番号が異なるなら、どれも d と場所が == で比べて等しくない
    go : (es : List piece) -> All (\n => Not (number d = n)) (map number es) -> All (\y => (getPlaceOf d == y) = False) (map getPlaceOf es)
    go [] _ = []
    go (e :: es) (differs :: later) = apartFrom e differs :: go es later

||| config が WellFormed なら、1 手回したあとの状態も WellFormed である
export
turnKeepsWellFormed : {config : Configuration} -> (move : Move) -> WellFormed config -> WellFormed (turn move config)
turnKeepsWellFormed {config = MkConfiguration edges corners} move wellFormed =
  let arranged = arrangePieces edges corners wellFormed.edgesFit wellFormed.cornersFit
                               wellFormed.noDuplicateEdgePlaces wellFormed.noDuplicateCornerPlaces
      after    = arrangedAfter move (MkConfiguration edges corners) arranged
      shared   : All Shares (toList (map (turnBy move) edges))
               = rewrite toListMap (turnBy move) edges in
                 allMapped (turnBy move) (staysShared move) (toList edges) (useAll shareEdge edges wellFormed.edgesFit)
  in MkWellFormed
       (allBack shareEdge _ shared)
       (allBack isClockwise _ after.cornersClockwise)
       (numbersToPlaces MkEdgePlace numberEdgePlace edgeNumberSame _ after.edgesDistinct)
       (numbersToPlaces MkCornerPlace numberCornerPlace cornerNumberSame _ after.cornersDistinct)
       (turnKeepsEven move _ wellFormed)
       (turnKeepsTwists move _ wellFormed)
       (turnKeepsEvenPieces move _ wellFormed)

||| config が WellFormed なら、moves の手を先頭から順に回したあとの状態も WellFormed である
export
turnAllKeepsWellFormed : {config : Configuration} -> (moves : List Move) -> WellFormed config -> WellFormed (turnAll moves config)
turnAllKeepsWellFormed []              wellFormed = wellFormed
turnAllKeepsWellFormed (move :: moves) wellFormed = turnAllKeepsWellFormed moves (turnKeepsWellFormed move wellFormed)

------------------------------------------------------------
-- 列全体についての条件を、番号 i のピースについての事実に直す
------------------------------------------------------------

||| Vect のどの要素も p を満たすなら、i 番目の要素も p を満たす
lookupIn : {0 n : Nat} -> {0 p : a -> Type} -> (xs : Vect n a) -> All p (toList xs) -> (i : Fin n) -> p (Vect.index i xs)
lookupIn (x :: xs) all i with (replace {p = All p} (toListCons x xs) all)
  lookupIn (x :: xs) all FZ     | px :: pxs = px
  lookupIn (x :: xs) all (FS i) | px :: pxs = lookupIn xs pxs i

||| Vect の各要素を f で移した列のどの要素も p を満たすなら、i 番目の要素を f で移した値も p を満たす
lookupMapped : {0 n : Nat} -> {0 p : b -> Type} -> (f : a -> b) -> (xs : Vect n a) -> All p (map f (toList xs)) ->
               (i : Fin n) -> p (f (Vect.index i xs))
lookupMapped f (x :: xs) all i with (replace {p = \ys => All p (map f ys)} (toListCons x xs) all)
  lookupMapped f (x :: xs) all FZ     | px :: pxs = px
  lookupMapped f (x :: xs) all (FS i) | px :: pxs = lookupMapped f xs pxs i

||| ピースの場所に重複のない Vect では、j 番目のピースと、j より後ろの i 番目のピースは別の場所にある
separatePlaces : {0 n : Nat} -> Eq place => (getPlaceOf : piece -> place) -> (pieces : Vect n piece) ->
                 hasNoDuplicates (map getPlaceOf (toList pieces)) = True -> (j, i : Fin n) -> (finToNat j < finToNat i) = True ->
                 (getPlaceOf (Vect.index j pieces) == getPlaceOf (Vect.index i pieces)) = False
separatePlaces getPlaceOf []        _      = \j, _, _ => absurd j
separatePlaces getPlaceOf (x :: xs) unique = go
  where
    ||| x の場所のあとに xs の場所を並べた列には、重複がない
    unique' : hasNoDuplicates (getPlaceOf x :: map getPlaceOf (toList xs)) = True
    unique' = replace {p = \ys => hasNoDuplicates (map getPlaceOf ys) = True} (toListCons x xs) unique
    ||| xs のどのピースの場所も、x の場所と == で比べて等しくない
    first : All (\y => (getPlaceOf x == y) = False) (map getPlaceOf (toList xs))
    first = useNone (getPlaceOf x) (map getPlaceOf (toList xs)) (useNot (andLeft unique'))
    ||| xs のピースの場所には、重複がない
    rest : hasNoDuplicates (map getPlaceOf (toList xs)) = True
    rest = andRight {p = not (elem (getPlaceOf x) (map getPlaceOf (toList xs)))} unique'
    ||| x :: xs の j 番目のピースと、j より後ろの i 番目のピースは、別の場所にある
    go : (j, i : Fin (S _)) -> (finToNat j < finToNat i) = True ->
         (getPlaceOf (Vect.index j (x :: xs)) == getPlaceOf (Vect.index i (x :: xs))) = False
    go FZ     FZ     less = absurd less
    go FZ     (FS i) less = lookupMapped getPlaceOf xs first i
    go (FS j) FZ     less = absurd less
    go (FS j) (FS i) less = separatePlaces getPlaceOf xs rest j i less

||| config が WellFormed なら、config.edges の i 番目のエッジピースは、同じ辺を共有する面を向く
export
lookupShared : {config : Configuration} -> WellFormed config -> (i : Fin 12) -> shareEdge (Vect.index i config.edges) = True
lookupShared wellFormed = lookupIn config.edges (useAll shareEdge config.edges wellFormed.edgesFit)

||| config が WellFormed なら、config.corners の i 番目のコーナーピースは、時計回りに並ぶ
export
lookupClockwise : {config : Configuration} -> WellFormed config -> (i : Fin 8) -> isClockwise (Vect.index i config.corners) = True
lookupClockwise wellFormed = lookupIn config.corners (useAll isClockwise config.corners wellFormed.cornersFit)

||| config が WellFormed なら、config.edges の j 番目と、j より後ろの i 番目のエッジピースは、別の場所にある
export
separateEdges : {config : Configuration} -> WellFormed config -> (j, i : Fin 12) -> (finToNat j < finToNat i) = True ->
                (MkEdgePlace (Vect.index j config.edges) == MkEdgePlace (Vect.index i config.edges)) = False
separateEdges wellFormed = separatePlaces MkEdgePlace config.edges wellFormed.noDuplicateEdgePlaces

||| config が WellFormed なら、config.corners の j 番目と、j より後ろの i 番目のコーナーピースは、別の場所にある
export
separateCorners : {config : Configuration} -> WellFormed config -> (j, i : Fin 8) -> (finToNat j < finToNat i) = True ->
                  (MkCornerPlace (Vect.index j config.corners) == MkCornerPlace (Vect.index i config.corners)) = False
separateCorners wellFormed = separatePlaces MkCornerPlace config.corners wellFormed.noDuplicateCornerPlaces
