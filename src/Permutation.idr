||| 置換群と、置換の符号
module Permutation

import public Cyclic
import Data.Bool
import Data.Vect.Elem
import public Decidable.Equality

%default total

------------------------------------------------------------
-- 置換
------------------------------------------------------------

||| 元が列に含まれるか
public export
isMember : Fin n -> Vect k (Fin n) -> Bool
isMember x []        = False
isMember x (y :: ys) = x == y || isMember x ys

||| 列を、番号に元を対応させる写像とみたとき、単射であるか
public export
isInjective : Vect k (Fin n) -> Bool
isInjective []        = True
isInjective (x :: xs) = not (isMember x xs) && isInjective xs

||| n 次の置換。0 から n - 1 までの像を順に並べて表す
public export
record Permutation (n : Nat) where
  constructor MkPermutation
  images      : Vect n (Fin n)
  0 injective : isInjective images = True

------------------------------------------------------------
-- 列についての補題
------------------------------------------------------------

||| どの番号の成分も等しい 2 つの列は等しい
export
vectorExtensionality : (xs, ys : Vect k a) -> ((i : Fin k) -> index i xs = index i ys) -> xs = ys
vectorExtensionality []        []        _    = Refl
vectorExtensionality (x :: xs) (y :: ys) same =
  rewrite the (x = y) (same FZ) in cong (y ::) (vectorExtensionality xs ys (\i => same (FS i)))

||| 写像を施した列の成分は、もとの列の成分に写像を施したものである
export
indexMap : (f : a -> b) -> (xs : Vect k a) -> (i : Fin k) -> index i (map f xs) = f (index i xs)
indexMap f (x :: _)  FZ     = Refl
indexMap f (_ :: xs) (FS i) = indexMap f xs i

||| 0 から n - 1 までを並べた列の i 番目は i である
export
indexAllFins : {n : Nat} -> (i : Fin n) -> index i (allFins n) = i
indexAllFins {n = S _} FZ     = Refl
indexAllFins {n = S n} (FS i) = trans (indexMap FS (allFins n) i) (cong FS (indexAllFins i))

||| 列 xs の番号を順に引き直すと、xs に戻る
mapIndexAllFins : {n : Nat} -> (xs : Vect n a) -> map (\i => index i xs) (allFins n) = xs
mapIndexAllFins xs = vectorExtensionality _ _ $ \i =>
  trans (indexMap (\j => index j xs) (allFins n) i) (cong (\j => index j xs) (indexAllFins i))

||| i 番目の成分は、列に含まれる
indexIsElem : (xs : Vect k a) -> (i : Fin k) -> Elem (index i xs) xs
indexIsElem (_ :: _)  FZ     = Here
indexIsElem (_ :: xs) (FS i) = There (indexIsElem xs i)

||| 0 から n - 1 までを並べた列は、n 未満のどの数も含む
allFinsIsFull : {n : Nat} -> (i : Fin n) -> Elem i (allFins n)
allFinsIsFull i = replace {p = \j => Elem j (allFins n)} (indexAllFins i) (indexIsElem (allFins n) i)

||| 列から v を 1 つ除いても、v と異なる元は列に残る
elemStays : {xs : Vect (S k) a} -> Not (x = v) -> (at : Elem v xs) -> Elem x xs -> Elem x (dropElem xs at)
elemStays differs Here Here = absurd (differs Refl)
elemStays differs Here (There later) = later
elemStays {xs = _ :: _ :: _} differs (There at) Here = Here
elemStays {xs = _ :: _ :: _} differs (There at) (There later) = There (elemStays differs at later)

------------------------------------------------------------
-- 単射の判定
------------------------------------------------------------

||| 自分自身との比較は True になる
export
equalsItself : (x : Fin n) -> (x == x) = True
equalsItself FZ     = Refl
equalsItself (FS x) = equalsItself x

||| 比較が True になる 2 つの元は等しい
export
equalsMeansSame : (x, y : Fin n) -> (x == y) = True -> x = y
equalsMeansSame FZ     FZ     _    = Refl
equalsMeansSame FZ     (FS _) same = absurd same
equalsMeansSame (FS _) FZ     same = absurd same
equalsMeansSame (FS x) (FS y) same = cong FS (equalsMeansSame x y same)

||| 列に含まれる元は、判定も True になる
elemIsMember : {x : Fin n} -> {xs : Vect k (Fin n)} -> Elem x xs -> isMember x xs = True
elemIsMember Here = rewrite equalsItself x in Refl
elemIsMember {xs = y :: _} (There later) = rewrite elemIsMember later in orTrueTrue (x == y)

||| 2 つの真偽値の論理積が True なら、左の真偽値は True である
export
andLeft : (p, q : Bool) -> (p && q) = True -> p = True
andLeft True _ _ = Refl
andLeft False _ no = absurd no

||| 2 つの真偽値の論理積が True なら、右の真偽値は True である
export
andRight : (p, q : Bool) -> (p && q) = True -> q = True
andRight True _ yes = yes
andRight False _ no = absurd no

||| 単射である列では、先頭の元は残りの列に含まれない
headIsNew : (x : Fin n) -> (xs : Vect k (Fin n)) -> isInjective (x :: xs) = True -> Not (Elem x xs)
headIsNew x xs inj at =
  absurd (trans (sym (cong not (elemIsMember at))) (andLeft (not (isMember x xs)) (isInjective xs) inj))

||| 単射である列は、先頭を除いても単射である
tailIsInjective : (x : Fin n) -> (xs : Vect k (Fin n)) -> isInjective (x :: xs) = True -> isInjective xs = True
tailIsInjective x xs = andRight (not (isMember x xs)) (isInjective xs)

||| 単射である列では、成分が等しい番号は等しい
export
indexInjective : (xs : Vect k (Fin n)) -> isInjective xs = True -> (i, j : Fin k) ->
                 index i xs = index j xs -> i = j
indexInjective (_ :: _)  _   FZ     FZ     _    = Refl
indexInjective (x :: xs) inj FZ     (FS j) same =
  absurd (headIsNew x xs inj (rewrite same in indexIsElem xs j))
indexInjective (x :: xs) inj (FS i) FZ     same =
  absurd (headIsNew x xs inj (rewrite sym same in indexIsElem xs i))
indexInjective (x :: xs) inj (FS i) (FS j) same =
  cong FS (indexInjective xs (tailIsInjective x xs inj) i j same)

||| 単射は、比較の結果を変えない
injectionKeepsEquals : (f : Fin m -> Fin n) -> ((a, b : Fin m) -> f a = f b -> a = b) ->
                       (x, y : Fin m) -> (f x == f y) = (x == y)
injectionKeepsEquals f inj x y with (x == y) proof same
  _ | True  = rewrite equalsMeansSame x y same in equalsItself (f y)
  _ | False with (f x == f y) proof mapped
    _ | False = Refl
    _ | True  = absurd (trans (sym same)
                  (rewrite inj x y (equalsMeansSame (f x) (f y) mapped) in equalsItself y))

||| 単射を施しても、列に含まれるかは変わらない
injectionKeepsMember : (f : Fin m -> Fin n) -> ((a, b : Fin m) -> f a = f b -> a = b) ->
                       (x : Fin m) -> (ys : Vect k (Fin m)) -> isMember (f x) (map f ys) = isMember x ys
injectionKeepsMember f inj x []        = Refl
injectionKeepsMember f inj x (y :: ys) =
  rewrite injectionKeepsEquals f inj x y in rewrite injectionKeepsMember f inj x ys in Refl

||| 単射である列に単射を施しても、単射である
mapIsInjective : (f : Fin m -> Fin n) -> ((a, b : Fin m) -> f a = f b -> a = b) ->
                 (xs : Vect k (Fin m)) -> isInjective xs = True -> isInjective (map f xs) = True
mapIsInjective f inj []        _  = Refl
mapIsInjective f inj (x :: xs) ok =
  rewrite injectionKeepsMember f inj x xs in
  rewrite mapIsInjective f inj xs (tailIsInjective x xs ok) in
  rewrite andLeft (not (isMember x xs)) (isInjective xs) ok in Refl

||| 0 は、1 以上の数を並べた列に含まれない
zeroIsNew : (xs : Vect k (Fin n)) -> isMember FZ (map FS xs) = False
zeroIsNew []        = Refl
zeroIsNew (_ :: xs) = zeroIsNew xs

||| 0 から n - 1 までを並べた列は単射である
allFinsIsInjective : (n : Nat) -> isInjective (allFins n) = True
allFinsIsInjective Z     = Refl
allFinsIsInjective (S n) =
  rewrite zeroIsNew (allFins n) in
  mapIsInjective FS (\_, _, same => injective same) (allFins n) (allFinsIsInjective n)

------------------------------------------------------------
-- 全射と全単射
------------------------------------------------------------

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、ys のどの元も xs に含まれる
coversAll : (xs, ys : Vect k (Fin n)) -> isInjective xs = True ->
            ((z : Fin n) -> Elem z xs -> Elem z ys) -> {j : Fin n} -> Elem j ys -> Elem j xs
coversAll []        []        _   _      found = absurd found
coversAll (x :: xs) ys inj within {j} found with (decEq j x)
  _ | Yes same   = rewrite same in Here
  _ | No differs =
    There (coversAll xs (dropElem ys (within x Here)) (tailIsInjective x xs inj)
      (\z, at => elemStays (\same => headIsNew x xs inj (rewrite sym same in at)) (within x Here) (within z (There at)))
      (elemStays differs (within x Here) found))

||| 列に含まれる元の番号を求める
public export
findIndex : (j : Fin n) -> (xs : Vect k (Fin n)) -> Either (Not (Elem j xs)) (i : Fin k ** index i xs = j)
findIndex j []        = Left absurd
findIndex j (x :: xs) with (decEq x j)
  _ | Yes same = Right (FZ ** same)
  _ | No differs with (findIndex j xs)
    _ | Right (i ** same) = Right (FS i ** same)
    _ | Left missing = Left $ \at => case at of
          Here        => differs Refl
          There later => missing later

||| 置換は全射である
public export
(.surjective) : {n : Nat} -> (p : Permutation n) -> (j : Fin n) -> (i : Fin n ** index i p.images = j)
(.surjective) p j with (findIndex j p.images)
  _ | Right found  = found
  _ | Left missing =
    void (missing (coversAll p.images (allFins n) p.injective (\z, _ => allFinsIsFull z) (allFinsIsFull j)))

||| 置換は全単射である。どの元にも、それを像とする元がただ 1 つある
export
0 (.bijective) : {n : Nat} -> (p : Permutation n) -> (j : Fin n) ->
                 (i : Fin n ** (index i p.images = j, (k : Fin n) -> index k p.images = j -> k = i))
(.bijective) p j =
  let (i ** same) = p.surjective j in
  (i ** (same, \k, other => indexInjective p.images p.injective k i (trans other (sym same))))

------------------------------------------------------------
-- 群の演算
------------------------------------------------------------

||| 恒等置換
public export
identity : {n : Nat} -> Permutation n
identity = MkPermutation (allFins n) (allFinsIsInjective n)

||| 逆置換
public export
inverse : {n : Nat} -> Permutation n -> Permutation n
inverse p = MkPermutation (map (\j => fst (p.surjective j)) (allFins n))
  (mapIsInjective (\j => fst (p.surjective j)) unique (allFins n) (allFinsIsInjective n))
  where
    ||| 逆像が等しい元は等しい
    0 unique : (a, b : Fin n) -> fst (p.surjective a) = fst (p.surjective b) -> a = b
    unique a b same =
      trans (sym (snd (p.surjective a))) (trans (cong (\i => index i p.images) same) (snd (p.surjective b)))

||| 置換の合成。p を施してから q を施す。i の像は q (p i) である
public export
compose : Permutation n -> Permutation n -> Permutation n
compose p q = MkPermutation (map (\i => index i q.images) p.images)
  (mapIsInjective (\i => index i q.images) (indexInjective q.images q.injective) p.images p.injective)

------------------------------------------------------------
-- 群の公理
------------------------------------------------------------

||| 像の列が等しい 2 つの置換は等しい
export
samePermutation : (p, q : Permutation n) -> p.images = q.images -> p = q
samePermutation (MkPermutation xs a) (MkPermutation ys b) same = go a b same
  where
    ||| 真偽値の等式の証明はどれも等しい
    0 uniqueProof : {x, y : Bool} -> (s, t : x = y) -> s = t
    uniqueProof Refl Refl = Refl

    ||| 等しい像の列から作った置換は、単射であることの証明によらず等しい
    go : {0 us, vs : Vect n (Fin n)} -> (0 c : isInjective us = True) -> (0 d : isInjective vs = True) ->
         us = vs -> MkPermutation us c = MkPermutation vs d
    go c d Refl = rewrite uniqueProof c d in Refl

||| 合成した置換による i の像
export
indexCompose : (p, q : Permutation n) -> (i : Fin n) ->
               index i (compose p q).images = index (index i p.images) q.images
indexCompose p q i = indexMap (\j => index j q.images) p.images i

||| 置換の合成は結合的である
export
composeAssociative : (p, q, r : Permutation n) -> compose p (compose q r) = compose (compose p q) r
composeAssociative p q r = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p (compose q r) i)
    (trans (indexCompose q r (index i p.images))
      (trans (cong (\j => index j r.images) (sym (indexCompose p q i))) (sym (indexCompose (compose p q) r i))))

||| 恒等置換は左単位元である
export
identityLeft : {n : Nat} -> (p : Permutation n) -> compose Permutation.identity p = p
identityLeft p = samePermutation _ _ (mapIndexAllFins p.images)

||| 恒等置換は右単位元である
export
identityRight : {n : Nat} -> (p : Permutation n) -> compose p Permutation.identity = p
identityRight p = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p identity i) (indexAllFins (index i p.images))

||| 逆置換による j の像は、j の逆像である
indexInverse : {n : Nat} -> (p : Permutation n) -> (j : Fin n) ->
               index j (Permutation.inverse p).images = fst (p.surjective j)
indexInverse p j =
  trans (indexMap (\i => fst (p.surjective i)) (allFins n) j) (cong (\i => fst (p.surjective i)) (indexAllFins j))

||| 逆置換を先に施して合成すると、恒等置換になる
export
inverseLeft : {n : Nat} -> (p : Permutation n) -> compose (Permutation.inverse p) p = Permutation.identity
inverseLeft p = samePermutation _ _ $ vectorExtensionality _ _ $ \j =>
  trans (indexCompose (inverse p) p j)
    (trans (cong (\i => index i p.images) (indexInverse p j))
      (trans (snd (p.surjective j)) (sym (indexAllFins j))))

||| 逆置換をあとに施して合成すると、恒等置換になる
export
inverseRight : {n : Nat} -> (p : Permutation n) -> compose p (Permutation.inverse p) = Permutation.identity
inverseRight p = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p (inverse p) i)
    (trans (indexInverse p (index i p.images))
      (trans (irrelevantEq (indexInjective p.images p.injective _ i (snd (p.surjective (index i p.images)))))
        (sym (indexAllFins i))))

||| n 次対称群
public export
symmetricGroup : {n : Nat} -> Group (Permutation n) Permutation.identity Permutation.inverse Permutation.compose
symmetricGroup = MkGroup
  (composeAssociative _ _ _)
  (identityLeft _)
  (identityRight _)
  (inverseLeft _)
  (inverseRight _)

------------------------------------------------------------
-- 符号
------------------------------------------------------------

||| 符号 1 と -1
public export
data Sign = Plus | Minus

||| 符号の積
public export
(*) : Sign -> Sign -> Sign
Plus  * t     = t
Minus * Plus  = Minus
Minus * Minus = Plus

||| 列に並んだ符号の総乗
public export
multiplyAll : Vect k Sign -> Sign
multiplyAll []        = Plus
multiplyAll (s :: ss) = s * multiplyAll ss

||| 2 つの数の組の符号。転倒していれば -1、していなければ 1 である
public export
pairSign : Fin n -> Fin n -> Sign
pairSign FZ     _      = Plus
pairSign (FS _) FZ     = Minus
pairSign (FS x) (FS y) = pairSign x y

||| 列に並んだ元の組すべてについて、組に対応する符号を掛け合わせた積
public export
multiplyPairs : (a -> a -> Sign) -> Vect k a -> Sign
multiplyPairs t []        = Plus
multiplyPairs t (x :: xs) = multiplyAll (map (t x) xs) * multiplyPairs t xs

||| 置換の符号。転倒数が偶数なら 1、奇数なら -1 である
public export
sign : Permutation n -> Sign
sign p = multiplyPairs pairSign p.images

||| 1 を 0 に、-1 を 1 に写す
public export
Cast Sign (Cyclic 2) where
  cast Plus  = 0
  cast Minus = 1

||| 置換の parity。偶置換なら 0、奇置換なら 1 である
public export
parity : Permutation n -> Cyclic 2
parity p = cast (sign p)

------------------------------------------------------------
-- 符号の積の性質
------------------------------------------------------------

||| 符号の積は結合的である
signAssociative : (s, t, u : Sign) -> s * (t * u) = (s * t) * u
signAssociative Plus  _     _     = Refl
signAssociative Minus Plus  _     = Refl
signAssociative Minus Minus Plus  = Refl
signAssociative Minus Minus Minus = Refl

||| 符号の積は可換である
signCommutative : (s, t : Sign) -> s * t = t * s
signCommutative Plus  Plus  = Refl
signCommutative Plus  Minus = Refl
signCommutative Minus Plus  = Refl
signCommutative Minus Minus = Refl

||| 4 つの符号の積で、中の 2 つを入れ替えても値は変わらない
signInterchange : (s, t, u, v : Sign) -> (s * t) * (u * v) = (s * u) * (t * v)
signInterchange s t u v =
  rewrite sym (signAssociative s t (u * v)) in
  rewrite signAssociative t u v in
  rewrite signCommutative t u in
  rewrite sym (signAssociative u t v) in
  signAssociative s u (t * v)

||| 同じ符号を 2 回掛けても値は変わらない
signCancels : (s, t : Sign) -> s * (s * t) = t
signCancels Plus  _     = Refl
signCancels Minus Plus  = Refl
signCancels Minus Minus = Refl

||| 組の順序を逆にすると、符号が逆になる
pairSignFlips : (x, y : Fin n) -> Not (x = y) -> pairSign x y = Minus * pairSign y x
pairSignFlips FZ     FZ     differs = absurd (differs Refl)
pairSignFlips FZ     (FS _) _       = Refl
pairSignFlips (FS _) FZ     _       = Refl
pairSignFlips (FS x) (FS y) differs = pairSignFlips x y (\same => differs (cong FS same))

------------------------------------------------------------
-- 並べ替えによらない積
------------------------------------------------------------

||| 総乗では、列の中のどの元の因子も先頭に移せる
multiplyAllFront : (f : a -> Sign) -> (ys : Vect (S k) a) -> (at : Elem x ys) ->
                   multiplyAll (map f ys) = f x * multiplyAll (map f (dropElem ys at))
multiplyAllFront f (_ :: _) Here = Refl
multiplyAllFront {x} f (y :: z :: zs) (There at) =
  rewrite multiplyAllFront f (z :: zs) at in
  rewrite signAssociative (f y) (f x) (multiplyAll (map f (dropElem (z :: zs) at))) in
  rewrite signCommutative (f y) (f x) in
  sym (signAssociative (f x) (f y) (multiplyAll (map f (dropElem (z :: zs) at))))

||| 対称な符号の組すべての積では、列の中のどの元も先頭に移せる
multiplyPairsFront : (t : a -> a -> Sign) -> ((x, y : a) -> t x y = t y x) ->
                     (ys : Vect (S k) a) -> {x : a} -> (at : Elem x ys) ->
                     multiplyPairs t ys = multiplyAll (map (t x) (dropElem ys at)) * multiplyPairs t (dropElem ys at)
multiplyPairsFront t symmetric (_ :: _) Here = Refl
multiplyPairsFront t symmetric (y :: z :: zs) {x} (There at) =
  rewrite multiplyPairsFront t symmetric (z :: zs) at in
  rewrite multiplyAllFront (t y) (z :: zs) at in
  rewrite symmetric y x in
  signInterchange (t x y) (multiplyAll (map (t y) (dropElem (z :: zs) at)))
    (multiplyAll (map (t x) (dropElem (z :: zs) at))) (multiplyPairs t (dropElem (z :: zs) at))

||| 先頭の元を除いた xs の元は、ys から先頭の元を除いた列に含まれる
tailWithin : (x : Fin n) -> (xs : Vect k (Fin n)) -> (ys : Vect (S k) (Fin n)) -> isInjective (x :: xs) = True ->
             (within : (z : Fin n) -> Elem z (x :: xs) -> Elem z ys) ->
             (z : Fin n) -> Elem z xs -> Elem z (dropElem ys (within x Here))
tailWithin x xs ys inj within z at =
  elemStays (\same => headIsNew x xs inj (rewrite sym same in at)) (within x Here) (within z (There at))

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、2 つの列の総乗は等しい
multiplyAllReorder : (f : Fin n -> Sign) -> (xs, ys : Vect k (Fin n)) -> isInjective xs = True ->
                     ((z : Fin n) -> Elem z xs -> Elem z ys) -> multiplyAll (map f xs) = multiplyAll (map f ys)
multiplyAllReorder f []        []  _   _      = Refl
multiplyAllReorder f (x :: xs) ys inj within =
  rewrite multiplyAllFront f ys (within x Here) in
  cong (f x *) (multiplyAllReorder f xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、
||| 対称な符号の組すべての積は 2 つの列で等しい
multiplyPairsReorder : (t : Fin n -> Fin n -> Sign) -> ((x, y : Fin n) -> t x y = t y x) ->
                       (xs, ys : Vect k (Fin n)) -> isInjective xs = True ->
                       ((z : Fin n) -> Elem z xs -> Elem z ys) -> multiplyPairs t xs = multiplyPairs t ys
multiplyPairsReorder t symmetric []        []  _   _      = Refl
multiplyPairsReorder t symmetric (x :: xs) ys inj within =
  rewrite multiplyPairsFront t symmetric ys (within x Here) in
  rewrite multiplyAllReorder (t x) xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within) in
  cong (multiplyAll (map (t x) (dropElem ys (within x Here))) *)
    (multiplyPairsReorder t symmetric xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| 総和では、列の中のどの元の項も先頭に移せる
addAllFront : {m : Nat} -> (f : a -> Cyclic (S m)) -> (ys : Vect (S k) a) -> {x : a} -> (at : Elem x ys) ->
              addAll (map f ys) = add (f x) (addAll (map f (dropElem ys at)))
addAllFront f (_ :: _) Here = Refl
addAllFront f (y :: z :: zs) {x} (There at) =
  rewrite addAllFront f (z :: zs) at in
  rewrite addAssociative (f y) (f x) (addAll (map f (dropElem (z :: zs) at))) in
  rewrite addCommutative (f y) (f x) in
  sym (addAssociative (f x) (f y) (addAll (map f (dropElem (z :: zs) at))))

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、2 つの列の総和は等しい
addAllReorder : {m : Nat} -> (f : Fin n -> Cyclic (S m)) -> (xs, ys : Vect k (Fin n)) -> isInjective xs = True ->
                ((z : Fin n) -> Elem z xs -> Elem z ys) -> addAll (map f xs) = addAll (map f ys)
addAllReorder f []        []  _   _      = Refl
addAllReorder f (x :: xs) ys inj within =
  rewrite addAllFront f ys (within x Here) in
  cong (add (f x)) (addAllReorder f xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| 列を置換で並べ替えても、総和は変わらない
export
addAllPermuted : {n, m : Nat} -> (p : Permutation n) -> (xs : Vect n (Cyclic (S m))) ->
                 addAll (map (\i => index i xs) p.images) = addAll xs
addAllPermuted p xs = irrelevantEq $
  trans (addAllReorder (\i => index i xs) p.images (allFins n) p.injective (\z, _ => allFinsIsFull z))
    (cong addAll (mapIndexAllFins xs))

------------------------------------------------------------
-- 符号の準同型性
------------------------------------------------------------

||| 総乗では、写像を施してから符号を対応させても、合成した写像で対応させても同じである
multiplyAllMap : (f : b -> Sign) -> (g : a -> b) -> (xs : Vect k a) ->
                 multiplyAll (map f (map g xs)) = multiplyAll (map (\x => f (g x)) xs)
multiplyAllMap f g []        = Refl
multiplyAllMap f g (x :: xs) = cong (f (g x) *) (multiplyAllMap f g xs)

||| 組すべての積では、写像を施してから符号を対応させても、合成した写像で対応させても同じである
multiplyPairsMap : (t : b -> b -> Sign) -> (g : a -> b) -> (xs : Vect k a) ->
                   multiplyPairs t (map g xs) = multiplyPairs (\x, y => t (g x) (g y)) xs
multiplyPairsMap t g []        = Refl
multiplyPairsMap t g (x :: xs) =
  rewrite multiplyAllMap (t (g x)) g xs in
  cong (multiplyAll (map (\y => t (g x) (g y)) xs) *) (multiplyPairsMap t g xs)

||| 因子ごとの積の総乗は、それぞれの総乗の積である
multiplyAllSplit : (f, g, h : a -> Sign) -> ((x : a) -> h x = f x * g x) -> (xs : Vect k a) ->
                   multiplyAll (map h xs) = multiplyAll (map f xs) * multiplyAll (map g xs)
multiplyAllSplit f g h split []        = Refl
multiplyAllSplit f g h split (x :: xs) =
  rewrite split x in
  rewrite multiplyAllSplit f g h split xs in
  signInterchange (f x) (g x) (multiplyAll (map f xs)) (multiplyAll (map g xs))

||| 因子ごとの積を組すべてについて掛け合わせた積は、それぞれを組すべてについて掛け合わせたものの積である
multiplyPairsSplit : (f, g, h : a -> a -> Sign) -> ((x, y : a) -> h x y = f x y * g x y) -> (xs : Vect k a) ->
                     multiplyPairs h xs = multiplyPairs f xs * multiplyPairs g xs
multiplyPairsSplit f g h split []        = Refl
multiplyPairsSplit f g h split (x :: xs) =
  rewrite multiplyAllSplit (f x) (g x) (h x) (split x) xs in
  rewrite multiplyPairsSplit f g h split xs in
  signInterchange (multiplyAll (map (f x) xs)) (multiplyAll (map (g x) xs)) (multiplyPairs f xs) (multiplyPairs g xs)

||| 0 を前に置いた組は、どれも転倒していない
zeroRow : (xs : Vect k (Fin (S n))) -> multiplyAll (map (pairSign FZ) xs) = Plus
zeroRow []        = Refl
zeroRow (_ :: xs) = zeroRow xs

||| 恒等置換の符号は 1 である
export
signIdentity : (n : Nat) -> sign (Permutation.identity {n}) = Plus
signIdentity Z     = Refl
signIdentity (S n) =
  trans (cong (* multiplyPairs pairSign (map FS (allFins n))) (zeroRow (map FS (allFins n))))
    (trans (multiplyPairsMap pairSign FS (allFins n)) (signIdentity n))

||| 符号は準同型である
export
signIsHomomorphism : (p, q : Permutation n) -> sign (compose p q) = sign p * sign q
signIsHomomorphism p q = irrelevantEq (go p q)
  where
    ||| 写像 f を施したときに組の転倒が変われば -1、変わらなければ 1 になる符号
    change : (Fin m -> Fin m) -> Fin m -> Fin m -> Sign
    change f x y = pairSign x y * pairSign (f x) (f y)

    ||| 単射による転倒の変化は、組の順序によらない
    changeSymmetric : (f : Fin m -> Fin m) -> ((a, b : Fin m) -> f a = f b -> a = b) ->
                      (x, y : Fin m) -> change f x y = change f y x
    changeSymmetric f inj x y with (decEq x y)
      _ | Yes same   = rewrite same in Refl
      _ | No differs =
        rewrite pairSignFlips x y differs in
        rewrite pairSignFlips (f x) (f y) (\same => differs (inj x y same)) in
        signInterchange Minus (pairSign y x) Minus (pairSign (f y) (f x))

    ||| 合成の符号は p の符号と、q による転倒の変化の積に分かれ、変化の積は p の並べ方によらず q の符号に等しい
    0 go : {m : Nat} -> (r, s : Permutation m) -> sign (compose r s) = sign r * sign s
    go r s =
      let f : Fin m -> Fin m
          f = \i => index i s.images
          0 split : (x, y : Fin m) -> pairSign (f x) (f y) = pairSign x y * change f x y
          split = \x, y => sym (signCancels (pairSign x y) (pairSign (f x) (f y)))
          0 changes : multiplyPairs (change f) r.images = sign s
          changes = trans
            (multiplyPairsReorder (change f) (changeSymmetric f (indexInjective s.images s.injective))
              r.images (allFins m) r.injective (\z, _ => allFinsIsFull z))
            (trans (multiplyPairsSplit pairSign (\x, y => pairSign (f x) (f y)) (change f) (\_, _ => Refl) (allFins m))
              (rewrite signIdentity m in
               trans (sym (multiplyPairsMap pairSign f (allFins m)))
                 (cong (multiplyPairs pairSign) (mapIndexAllFins s.images))))
      in trans (multiplyPairsMap pairSign f r.images)
           (trans (multiplyPairsSplit pairSign (change f) (\x, y => pairSign (f x) (f y)) split r.images)
             (cong (sign r *) changes))

||| 符号の積を位数 2 の巡回群に写すと、和になる
castIsHomomorphism : (s, t : Sign) -> cast {to = Cyclic 2} (the Sign (s * t)) = add (cast s) (cast t)
castIsHomomorphism Plus  _     = Refl
castIsHomomorphism Minus Plus  = Refl
castIsHomomorphism Minus Minus = Refl

||| parity は、対称群から位数 2 の巡回群への準同型である
export
parityIsHomomorphism : (p, q : Permutation n) -> parity (compose p q) = add (parity p) (parity q)
parityIsHomomorphism p q =
  trans (cong cast (signIsHomomorphism p q)) (castIsHomomorphism (sign p) (sign q))
