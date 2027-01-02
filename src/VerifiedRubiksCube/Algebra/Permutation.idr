module VerifiedRubiksCube.Algebra.Permutation

import public VerifiedRubiksCube.Algebra.Action
import public VerifiedRubiksCube.Algebra.Homomorphism
import public VerifiedRubiksCube.Algebra.ZMod
import public VerifiedRubiksCube.Category.Applicative
import public VerifiedRubiksCube.Logic.Decidability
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

||| 写像 i ↦ images[i] が単射であるかは、決定可能である
public export
isInjective : {n : Nat} -> (images : Vect n (Fin n)) -> Dec (Injective (\i => index i images))
isInjective images =
  case finiteDecAll (\i => finiteDecAll (\j => implies (decEq (index i images) (index j images)) (decEq i j))) of
    Yes inj    => Yes (MkInjective (\same => inj _ _ same))
    No refuted => No (\inj => refuted (\_, _, same => injective @{inj} same))

||| n 次の置換。0 から n - 1 までの像を順に並べて表す。
||| injective を IsYes で表さないのは、ItIsYes で証明すると、証明全体が書き出されて型検査が遅くなるからである
public export
record Permutation (n : Nat) where
  constructor MkPermutation
  images      : Vect n (Fin n)
  0 injective : isYes (isInjective images) = True

------------------------------------------------------------
-- 単射
------------------------------------------------------------

||| 写像 i ↦ (x :: xs)[i] が単射なら、写像 i ↦ xs[i] も単射である
tailIsInjective : (x : a) -> (xs : Vect k a) -> Injective (\i => index i (x :: xs)) -> Injective (\i => index i xs)
tailIsInjective x xs inj = ComposeInjective {f = FS, g = \i => index i (x :: xs)}

||| 写像 i ↦ (x :: xs)[i] が単射なら、x は xs に含まれない
headIsNew : (x : a) -> (xs : Vect k a) -> Injective (\i => index i (x :: xs)) -> Not (Elem x xs)
headIsNew x xs inj at =
  void (get (tabulate {p = \y => Not (y = x)} (\i, same => absurd (injective @{inj} {x = FS i, y = FZ} same))) at Refl)

||| f が単射で、どの i でも images[i] = f i なら、写像 i ↦ images[i] は単射である
export
imagesAreInjective : {n : Nat} -> (f : Fin n -> Fin n) -> Injective f -> (images : Vect n (Fin n)) ->
                     ((i : Fin n) -> index i images = f i) -> isYes (isInjective images) = True
imagesAreInjective f inj images image = toYes (isInjective images) $ MkInjective $ \same =>
  injective @{inj} (trans (sym (image _)) (trans same (image _)))

||| 置換は単射である
export
0 indexInjective : {n : Nat} -> (p : Permutation n) -> Injective (\i => index i p.images)
indexInjective p = fromYes (isInjective p.images) p.injective

------------------------------------------------------------
-- 恒等置換と合成
------------------------------------------------------------

||| 恒等置換
public export
identity : {n : Nat} -> Permutation n
identity = MkPermutation range (imagesAreInjective id IdInjective range indexRange)

||| 置換の合成。p を施してから q を施す。i の像は q (p i) である
public export
compose : Permutation n -> Permutation n -> Permutation n
compose p q = MkPermutation (map (\i => index i q.images) p.images)
  (imagesAreInjective (\i => index (index i p.images) q.images)
    (ComposeInjective @{(indexInjective p, indexInjective q)}) _
    (\i => indexNaturality i (\j => index j q.images) p.images))

------------------------------------------------------------
-- モノイドの公理
------------------------------------------------------------

||| i の像がどの i でも等しい 2 つの置換は等しい
export
samePermutation : (p, q : Permutation n) -> p.images = q.images -> p = q
samePermutation (MkPermutation xs a) (MkPermutation ys b) same = go a b same
  where
    ||| 真偽値の等式の証明はどれも等しい
    0 uniqueProof : {x, y : Bool} -> (s, t : x = y) -> s = t
    uniqueProof Refl Refl = Refl

    ||| i の像がどの i でも等しければ、単射であることの証明が違っても、2 つの置換は等しい
    go : {0 us, vs : Vect n (Fin n)} -> (0 c : isYes (isInjective us) = True) -> (0 d : isYes (isInjective vs) = True) ->
         us = vs -> MkPermutation us c = MkPermutation vs d
    go c d Refl = rewrite uniqueProof c d in Refl

||| p と q の合成による i の像は、q (p i) に等しい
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

||| i = 0, …, n - 1 に対する xs[i] を順に並べると、xs に戻る
mapIndexRange : {n : Nat} -> (xs : Vect n a) -> map (\i => index i xs) Fin.range = xs
mapIndexRange xs = vectorExtensionality _ _ $ \i =>
  trans (indexNaturality i (\j => index j xs) range) (cong (\j => index j xs) (indexRange i))

||| 恒等置換は左単位元である
identityLeft : {n : Nat} -> (p : Permutation n) -> compose Permutation.identity p = p
identityLeft p = samePermutation _ _ (mapIndexRange p.images)

||| 恒等置換は右単位元である
identityRight : {n : Nat} -> (p : Permutation n) -> compose p Permutation.identity = p
identityRight p = samePermutation _ _ $ vectorExtensionality _ _ $ \i =>
  trans (indexCompose p identity i) (indexRange (index i p.images))

||| n 次の置換は、合成についてモノイドをなす
export
permutationMonoid : {n : Nat} -> Monoid (Permutation n) Permutation.identity Permutation.compose
permutationMonoid = MkMonoid (composeAssociative _ _ _) (identityRight _) (identityLeft _)

||| 2 つの置換の積は、左の置換を施してから右の置換を施す合成である
public export
Prelude.Semigroup (Permutation n) where
  (<+>) = compose

||| 置換の単位元は恒等置換である
public export
{n : Nat} -> Prelude.Monoid (Permutation n) where
  neutral = identity

------------------------------------------------------------
-- 置換が列を並べ替える作用
------------------------------------------------------------

||| 置換は、列の要素を並べ替えて列を動かす。
||| 動かしたあとの列で各番号にある要素は、元の列で、その番号を置換で写した番号にある要素である
public export
{k : Nat} -> LAct (Vect k a) (Permutation k) where
  lact p xs = map (\i => index i xs) p.images
  lactNeutral = mapIndexRange
  lactCompose p q xs = vectorExtensionality _ _ $ \i =>
    trans (indexNaturality i (\j => index j xs) (compose p q).images)
      (trans (cong (\j => index j xs) (indexCompose p q i))
        (sym (trans (indexNaturality i (\j => index j (map (\l => index l xs) q.images)) p.images)
          (indexNaturality (index i p.images) (\j => index j xs) q.images))))

||| 列を並べ替えることは、要素ごとの積と、単位元だけを並べた列を保つ
public export
{k : Nat} -> Prelude.Monoid a => LActMorphism (Vect k a) (Permutation k) where
  lactProduct p xs ys = vectorExtensionality _ _ $ \i =>
    trans (indexNaturality i (\j => index j (zipWith (<+>) xs ys)) p.images)
      (trans (zipWithIndexLinear (<+>) xs ys (index i p.images))
        (sym (trans (zipWithIndexLinear (<+>) (map (\j => index j xs) p.images) (map (\j => index j ys) p.images) i)
          (cong2 (<+>) (indexNaturality i (\j => index j xs) p.images) (indexNaturality i (\j => index j ys) p.images)))))
  lactNeutralElement p = vectorExtensionality _ _ $ \i =>
    trans (indexNaturality i (\j => index j (replicate k Prelude.neutral)) p.images)
      (trans (indexReplicate (index i p.images) Prelude.neutral) (sym (indexReplicate i Prelude.neutral)))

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

||| 符号の積のモノイドの積は、符号の積である
public export
Prelude.Semigroup Sign where
  (<+>) = (*)

||| 符号の積のモノイドの単位元は 1 である
public export
Prelude.Monoid Sign where
  neutral = Plus

||| 符号の総乗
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

||| i < j であるすべての組について、t xs[i] xs[j] を掛け合わせた積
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
Cast Sign (ZMod 2) where
  cast Plus  = 0
  cast Minus = 1

||| 置換の parity。偶置換なら 0、奇置換なら 1 である
public export
parity : Permutation n -> ZMod 2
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

||| 総乗は、どの因子を先頭に移しても変わらない
multiplyAllFront : (f : a -> Sign) -> (ys : Vect (S k) a) -> (at : Elem x ys) ->
                   multiplyAll (map f ys) = f x * multiplyAll (map f (dropElem ys at))
multiplyAllFront f (_ :: _) Here = Refl
multiplyAllFront {x} f (y :: z :: zs) (There at) =
  rewrite multiplyAllFront f (z :: zs) at in
  irrelevantEq (lemma213 signGroup.csgrp)

||| t が対称なら、すべての組についての積は、どの元を先頭に移しても変わらない
multiplyPairsFront : (t : a -> a -> Sign) -> ((x, y : a) -> t x y = t y x) ->
                     (ys : Vect (S k) a) -> {x : a} -> (at : Elem x ys) ->
                     multiplyPairs t ys = multiplyAll (map (t x) (dropElem ys at)) * multiplyPairs t (dropElem ys at)
multiplyPairsFront t symmetric (_ :: _) Here = Refl
multiplyPairsFront t symmetric (y :: z :: zs) {x} (There at) =
  rewrite multiplyPairsFront t symmetric (z :: zs) at in
  rewrite multiplyAllFront (t y) (z :: zs) at in
  rewrite symmetric y x in
  irrelevantEq (lemma1324 signGroup.csgrp)

||| xs から v を 1 つ除いても、v と異なる元は残る
elemStays : {xs : Vect (S k) a} -> Not (x = v) -> (at : Elem v xs) -> Elem x xs -> Elem x (dropElem xs at)
elemStays differs Here Here = absurd (differs Refl)
elemStays differs Here (There later) = later
elemStays {xs = _ :: _ :: _} differs (There at) Here = Here
elemStays {xs = _ :: _ :: _} differs (There at) (There later) = There (elemStays differs at later)

||| x :: xs の元が互いに異なり、どれも ys に含まれるなら、xs のどの元も、ys から x を 1 つ除いたものに含まれる
tailWithin : (x : Fin n) -> (xs : Vect k (Fin n)) -> (ys : Vect (S k) (Fin n)) -> Injective (\i => index i (x :: xs)) ->
             (within : (z : Fin n) -> Elem z (x :: xs) -> Elem z ys) ->
             (z : Fin n) -> Elem z xs -> Elem z (dropElem ys (within x Here))
tailWithin x xs ys inj within z at =
  elemStays (\same => headIsNew x xs inj (rewrite sym same in at)) (within x Here) (within z (There at))

||| 総乗は、因子を並べ替えても変わらない
multiplyAllReorder : (f : Fin n -> Sign) -> (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
                     ((z : Fin n) -> Elem z xs -> Elem z ys) -> multiplyAll (map f xs) = multiplyAll (map f ys)
multiplyAllReorder f []        []  _   _      = Refl
multiplyAllReorder f (x :: xs) ys inj within =
  rewrite multiplyAllFront f ys (within x Here) in
  cong (f x *) (multiplyAllReorder f xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| t が対称なら、すべての組についての積は、元を並べ替えても変わらない
multiplyPairsReorder : (t : Fin n -> Fin n -> Sign) -> ((x, y : Fin n) -> t x y = t y x) ->
                       (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
                       ((z : Fin n) -> Elem z xs -> Elem z ys) -> multiplyPairs t xs = multiplyPairs t ys
multiplyPairsReorder t symmetric []        []  _   _      = Refl
multiplyPairsReorder t symmetric (x :: xs) ys inj within =
  rewrite multiplyPairsFront t symmetric ys (within x Here) in
  rewrite multiplyAllReorder (t x) xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within) in
  cong (multiplyAll (map (t x) (dropElem ys (within x Here))) *)
    (multiplyPairsReorder t symmetric xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| 総和は、どの項を先頭に移しても変わらない
addAllFront : {m : Nat} -> (f : a -> ZMod (S m)) -> (ys : Vect (S k) a) -> {x : a} -> (at : Elem x ys) ->
              addAll (map f ys) = add (f x) (addAll (map f (dropElem ys at)))
addAllFront f (_ :: _) Here = Refl
addAllFront f (y :: z :: zs) {x} (There at) =
  rewrite addAllFront f (z :: zs) at in
  irrelevantEq (lemma213 cyclicGroup.csgrp)

||| 総和は、項を並べ替えても変わらない
addAllReorder : {m : Nat} -> (f : Fin n -> ZMod (S m)) -> (xs, ys : Vect k (Fin n)) -> Injective (\i => index i xs) ->
                ((z : Fin n) -> Elem z xs -> Elem z ys) -> addAll (map f xs) = addAll (map f ys)
addAllReorder f []        []  _   _      = Refl
addAllReorder f (x :: xs) ys inj within =
  rewrite addAllFront f ys (within x Here) in
  cong (add (f x)) (addAllReorder f xs (dropElem ys (within x Here)) (tailIsInjective x xs inj) (tailWithin x xs ys inj within))

||| 0 から n - 1 までのどの数も、range に含まれる
rangeIsFull : {n : Nat} -> (i : Fin n) -> Elem i (Fin.range {len = n})
rangeIsFull i = replace {p = \j => Elem j (Fin.range {len = n})} (indexRange i) (finToElem range i)

||| 総和は、項を置換で並べ替えても変わらない
export
addAllPermuted : {n, m : Nat} -> (p : Permutation n) -> (xs : Vect n (ZMod (S m))) ->
                 addAll (map (\i => index i xs) p.images) = addAll xs
addAllPermuted p xs = irrelevantEq $
  trans (addAllReorder (\i => index i xs) p.images range (indexInjective p) (\z, _ => rangeIsFull z))
    (cong addAll (mapIndexRange xs))

------------------------------------------------------------
-- 符号の準同型性
------------------------------------------------------------

||| xs の各元に g を施してから、すべての組について t を掛け合わせた積は、
||| xs のすべての組について t (g x) (g y) を掛け合わせた積に等しい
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
signIdentity : (n : Nat) -> sign (Permutation.identity {n}) = Plus
signIdentity Z     = Refl
signIdentity (S n) =
  trans (cong (* multiplyPairs pairSign (tabulate {len = n} FS)) (zeroRow (tabulate {len = n} FS)))
    (trans (cong (multiplyPairs pairSign) (mapTabulate FS id))
      (trans (multiplyPairsMap pairSign FS range) (signIdentity n)))

||| 符号は、置換がなすモノイドから、符号がなすモノイドへの準同型である
export
signHomomorphism : {n : Nat} -> Homomorphism (sign {n})
signHomomorphism = MkHomomorphism (signIdentity n) (\p, q => irrelevantEq (go p q))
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

||| 1 を 0 に、-1 を 1 に写す写像は、符号がなすモノイドから、位数 2 の巡回群への準同型である
export
signToZModHomomorphism : Homomorphism (cast {from = Sign} {to = ZMod 2})
signToZModHomomorphism = MkHomomorphism Refl productToSum
  where
    ||| 符号の積を位数 2 の巡回群に写すと、和になる
    productToSum : (s, t : Sign) -> cast {to = ZMod 2} (the Sign (s <+> t)) = cast s <+> cast t
    productToSum Plus  _     = Refl
    productToSum Minus Plus  = Refl
    productToSum Minus Minus = Refl

||| parity は、n 次の置換がなすモノイドから、位数 2 の巡回群への準同型である
export
parityHomomorphism : {n : Nat} -> Homomorphism (parity {n})
parityHomomorphism = composeHomomorphism signToZModHomomorphism signHomomorphism

------------------------------------------------------------
-- 2 つの元の入れ替え
------------------------------------------------------------

||| i と j を入れ替え、ほかの元を動かさない写像による像
public export
swapAt : (i, j, k : Fin n) -> Fin n
swapAt i j k = case decEq k i of
  Yes _ => j
  No _  => case decEq k j of
    Yes _ => i
    No _  => k

||| 異なる 2 つの元 i と j の入れ替えが奇置換であること
export
OddSwap : {n : Nat} -> (i, j : Fin n) -> Type
OddSwap i j = Not (i = j) -> cast {to = ZMod 2} (multiplyPairs Permutation.pairSign (tabulate (swapAt i j))) = 1

||| 異なる 2 つの元 i と j の入れ替えが奇置換であるかは決定可能である
public export
isOddSwap : {n : Nat} -> (i, j : Fin n) -> Dec (OddSwap i j)
isOddSwap i j = implies (negateDec (decEq i j)) (decEq _ _)

||| 2 つの元だけを入れ替える置換は奇置換である
export
swapIsOdd : {n : Nat} -> (p : Permutation n) -> (i, j : Fin n) -> OddSwap i j -> Not (i = j) ->
            index i p.images = j -> index j p.images = i ->
            ((k : Fin n) -> Not (k = i) -> Not (k = j) -> index k p.images = k) -> parity p = 1
swapIsOdd p i j odd differs toJ toI fixed =
  trans (cong (\xs => cast {to = ZMod 2} (multiplyPairs pairSign xs)) (vectorExtensionality _ _ same)) (odd differs)
  where
    ||| どの元の像も、i と j の入れ替えによる像に等しい
    image : (k : Fin n) -> index k p.images = swapAt i j k
    image k with (decEq k i)
      _ | Yes first = rewrite first in toJ
      _ | No notI with (decEq k j)
        _ | Yes second = rewrite second in toI
        _ | No notJ    = fixed k notI notJ

    ||| p による k の像は、i と j の入れ替えによる像を順に並べたものの k 番目に等しい
    same : (k : Fin n) -> index k p.images = index k (tabulate (swapAt i j))
    same k = trans (image k) (sym (indexTabulate (swapAt i j) k))
