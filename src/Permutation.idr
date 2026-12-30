module Permutation

import public Cyclic
import public Decidability
import Algebra.Solver.Product
import public Control.Function
import Data.Vect.Elem
import public Data.Vect.Properties
import Data.Vect.Quantifiers
import public Decidable.Decidable.Extra
import public Decidable.Equality
import public Decidable.Finite.Fin

%default total

------------------------------------------------------------
-- 置換
------------------------------------------------------------

||| 列を、番号に元を対応させる写像とみたとき、単射であるかは決定可能である
public export
isInjective : {k : Nat} -> (xs : Vect k (Fin n)) -> Dec (Injective (\i => index i xs))
isInjective xs =
  case finiteDecAll (\i => finiteDecAll (\j => implies (decEq (index i xs) (index j xs)) (decEq i j))) of
    Yes inj    => Yes (MkInjective (\same => inj _ _ same))
    No refuted => No (\inj => refuted (\_, _, same => injective @{inj} same))

||| n 次の置換。0 から n - 1 までの像を順に並べて表す。
||| 像の列が単射であることは等式で表す。標準ライブラリの IsYes で表すと、型検査に数倍の時間がかかるからである
public export
record Permutation (n : Nat) where
  constructor MkPermutation
  images      : Vect n (Fin n)
  0 injective : isYes (isInjective images) = True

------------------------------------------------------------
-- 列についての補題
------------------------------------------------------------

||| 列 xs の番号を順に引き直すと、xs に戻る
mapIndexRange : {n : Nat} -> (xs : Vect n a) -> map (\i => index i xs) Fin.range = xs
mapIndexRange xs = vectorExtensionality _ _ $ \i =>
  trans (indexNaturality i (\j => index j xs) range) (cong (\j => index j xs) (indexRange i))

||| 0 から n - 1 までを並べた列は、n 未満のどの数も含む
rangeIsFull : {n : Nat} -> (i : Fin n) -> Elem i (Fin.range {len = n})
rangeIsFull i = replace {p = \j => Elem j (Fin.range {len = n})} (indexRange i) (finToElem range i)

||| 列から v を 1 つ除いても、v と異なる元は列に残る
elemStays : {xs : Vect (S k) a} -> Not (x = v) -> (at : Elem v xs) -> Elem x xs -> Elem x (dropElem xs at)
elemStays differs Here Here = absurd (differs Refl)
elemStays differs Here (There later) = later
elemStays {xs = _ :: _ :: _} differs (There at) Here = Here
elemStays {xs = _ :: _ :: _} differs (There at) (There later) = There (elemStays differs at later)

------------------------------------------------------------
-- 単射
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

||| 単射である列は、先頭を除いても単射である
tailIsInjective : (x : a) -> (xs : Vect k a) -> Injective (\i => index i (x :: xs)) -> Injective (\i => index i xs)
tailIsInjective x xs inj = ComposeInjective {f = FS, g = \i => index i (x :: xs)}

||| 単射である列では、先頭の元は残りの列に含まれない
headIsNew : (x : a) -> (xs : Vect k a) -> Injective (\i => index i (x :: xs)) -> Not (Elem x xs)
headIsNew x xs inj at =
  void (get (tabulate {p = \y => Not (y = x)} (\i, same => absurd (injective @{inj} {x = FS i, y = FZ} same))) at Refl)

||| 番号 i の成分が単射 f による i の像である列は、単射である
imagesAreInjective : {k : Nat} -> (f : Fin k -> Fin n) -> Injective f -> (xs : Vect k (Fin n)) ->
                     ((i : Fin k) -> index i xs = f i) -> isYes (isInjective xs) = True
imagesAreInjective f inj xs image = toYes (isInjective xs) $ MkInjective $ \same =>
  injective @{inj} (trans (sym (image _)) (trans same (image _)))

||| 置換は単射である
export
0 indexInjective : {n : Nat} -> (p : Permutation n) -> Injective (\i => index i p.images)
indexInjective p = fromYes (isInjective p.images) p.injective

------------------------------------------------------------
-- 全射と全単射
------------------------------------------------------------

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、ys のどの元も xs に含まれる
coversAll : (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
            ((z : Fin n) -> Elem z xs -> Elem z ys) -> {j : Fin n} -> Elem j ys -> Elem j xs
coversAll []        []        _   _      found = absurd found
coversAll (x :: xs) ys inj within {j} found with (decEq j x)
  _ | Yes same   = rewrite same in Here
  _ | No differs =
    There (coversAll xs (dropElem ys (within x Here)) (tailIsInjective x xs inj)
      (\z, at => elemStays (\same => headIsNew x xs inj (rewrite sym same in at)) (within x Here) (within z (There at)))
      (elemStays differs (within x Here) found))

||| 置換は全射である
public export
(.surjective) : {n : Nat} -> (p : Permutation n) -> (j : Fin n) -> (i : Fin n ** index i p.images = j)
(.surjective) p j with (any (\x => decEq x j) p.images)
  _ | Yes found  = anyToFinV found
  _ | No missing =
    void (get (negAnyAll missing) (coversAll p.images range (indexInjective p) (\z, _ => rangeIsFull z) (rangeIsFull j)) Refl)

||| 置換は全単射である。どの元にも、それを像とする元がただ 1 つある
0 (.bijective) : {n : Nat} -> (p : Permutation n) -> (j : Fin n) ->
                 (i : Fin n ** (index i p.images = j, (k : Fin n) -> index k p.images = j -> k = i))
(.bijective) p j =
  let (i ** same) = p.surjective j in
  (i ** (same, \k, other => injective @{indexInjective p} (trans other (sym same))))

------------------------------------------------------------
-- 群の演算
------------------------------------------------------------

||| 恒等置換
public export
identity : {n : Nat} -> Permutation n
identity = MkPermutation range (imagesAreInjective id IdInjective range indexRange)

||| 逆置換
public export
inverse : {n : Nat} -> Permutation n -> Permutation n
inverse p = MkPermutation (tabulate (\j => fst (p.surjective j)))
  (imagesAreInjective (\j => fst (p.surjective j)) (MkInjective unique) _ (indexTabulate _))
  where
    ||| 逆像が等しい元は等しい
    0 unique : {a, b : Fin n} -> fst (p.surjective a) = fst (p.surjective b) -> a = b
    unique same =
      trans (sym (snd (p.surjective a))) (trans (cong (\i => index i p.images) same) (snd (p.surjective b)))

||| 置換の合成。p を施してから q を施す。i の像は q (p i) である
public export
compose : Permutation n -> Permutation n -> Permutation n
compose p q = MkPermutation (map (\i => index i q.images) p.images)
  (imagesAreInjective (\i => index (index i p.images) q.images)
    (ComposeInjective @{(indexInjective p, indexInjective q)}) _
    (\i => indexNaturality i (\j => index j q.images) p.images))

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
    go : {0 us, vs : Vect n (Fin n)} -> (0 c : isYes (isInjective us) = True) -> (0 d : isYes (isInjective vs) = True) ->
         us = vs -> MkPermutation us c = MkPermutation vs d
    go c d Refl = rewrite uniqueProof c d in Refl

||| 合成した置換による i の像
export
indexCompose : (p, q : Permutation n) -> (i : Fin n) ->
               index i (compose p q).images = index (index i p.images) q.images
indexCompose p q i = indexNaturality i (\j => index j q.images) p.images

||| 置換の合成は結合的である
composeAssociative : (p, q, r : Permutation n) -> compose p (compose q r) = compose (compose p q) r
composeAssociative p q r = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p (compose q r) i)
    (trans (indexCompose q r (index i p.images))
      (trans (cong (\j => index j r.images) (sym (indexCompose p q i))) (sym (indexCompose (compose p q) r i))))

||| 恒等置換は左単位元である
identityLeft : {n : Nat} -> (p : Permutation n) -> compose Permutation.identity p = p
identityLeft p = samePermutation _ _ (mapIndexRange p.images)

||| 恒等置換は右単位元である
identityRight : {n : Nat} -> (p : Permutation n) -> compose p Permutation.identity = p
identityRight p = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p identity i) (indexRange (index i p.images))

||| 逆置換を先に施して合成すると、恒等置換になる
inverseLeft : {n : Nat} -> (p : Permutation n) -> compose (Permutation.inverse p) p = Permutation.identity
inverseLeft p = samePermutation _ _ $ vectorExtensionality _ _ $ \j =>
  trans (indexCompose (inverse p) p j)
    (trans (cong (\i => index i p.images) (indexTabulate (\k => fst (p.surjective k)) j))
      (trans (snd (p.surjective j)) (sym (indexRange j))))

||| 逆置換をあとに施して合成すると、恒等置換になる
inverseRight : {n : Nat} -> (p : Permutation n) -> compose p (Permutation.inverse p) = Permutation.identity
inverseRight p = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p (inverse p) i)
    (trans (indexTabulate (\k => fst (p.surjective k)) (index i p.images))
      (trans (inj (\j => index j p.images) @{indexInjective p} (snd (p.surjective (index i p.images))))
        (sym (indexRange i))))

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

||| 符号は、積についてアーベル群をなす
signGroup : AbelianGroup Sign Plus Prelude.id (*)
signGroup = MkAbelianGroup (associative _ _ _) (commutative _ _) Refl (selfInverse _)
  where
    ||| 積は結合的である
    associative : (s, t, u : Sign) -> s * (t * u) = (s * t) * u
    associative Plus  _     _     = Refl
    associative Minus Plus  _     = Refl
    associative Minus Minus Plus  = Refl
    associative Minus Minus Minus = Refl

    ||| 積は可換である
    commutative : (s, t : Sign) -> s * t = t * s
    commutative Plus  Plus  = Refl
    commutative Plus  Minus = Refl
    commutative Minus Plus  = Refl
    commutative Minus Minus = Refl

    ||| どの符号も、2 回掛けると 1 になる
    selfInverse : (s : Sign) -> s * s = Plus
    selfInverse Plus  = Refl
    selfInverse Minus = Refl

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
  irrelevantEq (lemma213 signGroup.csgrp)

||| 対称な符号の組すべての積では、列の中のどの元も先頭に移せる
multiplyPairsFront : (t : a -> a -> Sign) -> ((x, y : a) -> t x y = t y x) ->
                     (ys : Vect (S k) a) -> {x : a} -> (at : Elem x ys) ->
                     multiplyPairs t ys = multiplyAll (map (t x) (dropElem ys at)) * multiplyPairs t (dropElem ys at)
multiplyPairsFront t symmetric (_ :: _) Here = Refl
multiplyPairsFront t symmetric (y :: z :: zs) {x} (There at) =
  rewrite multiplyPairsFront t symmetric (z :: zs) at in
  rewrite multiplyAllFront (t y) (z :: zs) at in
  rewrite symmetric y x in
  irrelevantEq (lemma1324 signGroup.csgrp)

||| 先頭の元を除いた xs の元は、ys から先頭の元を除いた列に含まれる
tailWithin : (x : Fin n) -> (xs : Vect k (Fin n)) -> (ys : Vect (S k) (Fin n)) -> Injective (\i => index i (x :: xs)) ->
             (within : (z : Fin n) -> Elem z (x :: xs) -> Elem z ys) ->
             (z : Fin n) -> Elem z xs -> Elem z (dropElem ys (within x Here))
tailWithin x xs ys inj within z at =
  elemStays (\same => headIsNew x xs inj (rewrite sym same in at)) (within x Here) (within z (There at))

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、2 つの列の総乗は等しい
multiplyAllReorder : (f : Fin n -> Sign) -> (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
                     ((z : Fin n) -> Elem z xs -> Elem z ys) -> multiplyAll (map f xs) = multiplyAll (map f ys)
multiplyAllReorder f []        []  _   _      = Refl
multiplyAllReorder f (x :: xs) ys inj within =
  rewrite multiplyAllFront f ys (within x Here) in
  cong (f x *) (multiplyAllReorder f xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、
||| 対称な符号の組すべての積は 2 つの列で等しい
multiplyPairsReorder : (t : Fin n -> Fin n -> Sign) -> ((x, y : Fin n) -> t x y = t y x) ->
                       (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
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
  irrelevantEq (lemma213 cyclicGroup.csgrp)

||| 同じ長さの列 xs と ys があり、xs が単射で、xs のどの元も ys に含まれるなら、2 つの列の総和は等しい
addAllReorder : {m : Nat} -> (f : Fin n -> Cyclic (S m)) -> (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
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
  trans (addAllReorder (\i => index i xs) p.images range (indexInjective p) (\z, _ => rangeIsFull z))
    (cong addAll (mapIndexRange xs))

------------------------------------------------------------
-- 符号の準同型性
------------------------------------------------------------

||| 組すべての積では、写像を施してから符号を対応させても、合成した写像で対応させても同じである
multiplyPairsMap : (t : b -> b -> Sign) -> (g : a -> b) -> (xs : Vect k a) ->
                   multiplyPairs t (map g xs) = multiplyPairs (\x, y => t (g x) (g y)) xs
multiplyPairsMap t g []        = Refl
multiplyPairsMap t g (x :: xs) =
  rewrite cong multiplyAll (mapFusion (t (g x)) g xs) in
  cong (multiplyAll (map (\y => t (g x) (g y)) xs) *) (multiplyPairsMap t g xs)

||| 因子ごとの積の総乗は、それぞれの総乗の積である
multiplyAllSplit : (f, g, h : a -> Sign) -> ((x : a) -> h x = f x * g x) -> (xs : Vect k a) ->
                   multiplyAll (map h xs) = multiplyAll (map f xs) * multiplyAll (map g xs)
multiplyAllSplit f g h split []        = Refl
multiplyAllSplit f g h split (x :: xs) =
  rewrite split x in
  rewrite multiplyAllSplit f g h split xs in
  irrelevantEq (lemma1324 signGroup.csgrp)

||| 因子ごとの積を組すべてについて掛け合わせた積は、それぞれを組すべてについて掛け合わせたものの積である
multiplyPairsSplit : (f, g, h : a -> a -> Sign) -> ((x, y : a) -> h x y = f x y * g x y) -> (xs : Vect k a) ->
                     multiplyPairs h xs = multiplyPairs f xs * multiplyPairs g xs
multiplyPairsSplit f g h split []        = Refl
multiplyPairsSplit f g h split (x :: xs) =
  rewrite multiplyAllSplit (f x) (g x) (h x) (split x) xs in
  rewrite multiplyPairsSplit f g h split xs in
  irrelevantEq (lemma1324 signGroup.csgrp)

||| 0 を前に置いた組は、どれも転倒していない
zeroRow : (xs : Vect k (Fin (S n))) -> multiplyAll (map (pairSign FZ) xs) = Plus
zeroRow []        = Refl
zeroRow (_ :: xs) = zeroRow xs

||| 恒等置換の符号は 1 である
export
signIdentity : (n : Nat) -> sign (Permutation.identity {n}) = Plus
signIdentity Z     = Refl
signIdentity (S n) =
  trans (cong (* multiplyPairs pairSign (tabulate {len = n} FS)) (zeroRow (tabulate {len = n} FS)))
    (trans (cong (multiplyPairs pairSign) (mapTabulate FS id))
      (trans (multiplyPairsMap pairSign FS range) (signIdentity n)))

||| 符号は準同型である
signIsHomomorphism : (p, q : Permutation n) -> sign (compose p q) = sign p * sign q
signIsHomomorphism p q = irrelevantEq (go p q)
  where
    ||| 写像 f を施したときに組の転倒が変われば -1、変わらなければ 1 になる符号
    change : (Fin m -> Fin m) -> Fin m -> Fin m -> Sign
    change f x y = pairSign x y * pairSign (f x) (f y)

    ||| 単射による転倒の変化は、組の順序によらない
    changeSymmetric : (f : Fin m -> Fin m) -> Injective f ->
                      (x, y : Fin m) -> change f x y = change f y x
    changeSymmetric f inj x y with (decEq x y)
      _ | Yes same   = rewrite same in Refl
      _ | No differs =
        rewrite pairSignFlips x y differs in
        rewrite pairSignFlips (f x) (f y) (\same => differs (injective @{inj} same)) in
        irrelevantEq (lemma1324 signGroup.csgrp {k = Minus, m = Minus})

    ||| 合成の符号は p の符号と、q による転倒の変化の積に分かれ、変化の積は p の並べ方によらず q の符号に等しい
    0 go : {m : Nat} -> (r, s : Permutation m) -> sign (compose r s) = sign r * sign s
    go r s =
      let f : Fin m -> Fin m
          f = \i => index i s.images
          0 split : (x, y : Fin m) -> pairSign (f x) (f y) = pairSign x y * change f x y
          split = \x, y => sym (signCancels (pairSign x y) (pairSign (f x) (f y)))
          0 changes : multiplyPairs (change f) r.images = sign s
          changes = trans
            (multiplyPairsReorder (change f) (changeSymmetric f (indexInjective s))
              r.images range (indexInjective r) (\z, _ => rangeIsFull z))
            (trans (multiplyPairsSplit pairSign (\x, y => pairSign (f x) (f y)) (change f) (\_, _ => Refl) range)
              (rewrite signIdentity m in
               trans (sym (multiplyPairsMap pairSign f range))
                 (cong (multiplyPairs pairSign) (mapIndexRange s.images))))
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
