module VerifiedRubiksCube.Algebra.ZMod

import public Algebra.Group
import Algebra.Solver.Product
import public Data.Fin
import Data.Fin.Properties
import Data.Nat
import public Data.Vect
import public VerifiedRubiksCube.Algebra.Cyclic

%default total

------------------------------------------------------------
-- 群の演算
------------------------------------------------------------

||| 位数 n の巡回群の台集合
public export
ZMod : Nat -> Type
ZMod n = Fin n

||| 生成元 1 を足す。標準ライブラリの finS は Refl での証明に使えないので、自作する
public export
succ : {n : Nat} -> ZMod (S n) -> ZMod (S n)
succ {n = Z}   FZ     = FZ
succ {n = S _} FZ     = FS FZ
succ {n = S _} (FS x) = case succ x of
  FZ   => FZ
  FS y => FS (FS y)

||| 群の演算
public export
add : {n : Nat} -> ZMod (S n) -> ZMod (S n) -> ZMod (S n)
add x y = iterate (finToNat x) succ y

||| 逆元
public export
inverse : {n : Nat} -> ZMod (S n) -> ZMod (S n)
inverse x = iterate (S n `minus` finToNat x) succ 0

||| 元の総和
public export
addAll : {n : Nat} -> Vect k (ZMod (S n)) -> ZMod (S n)
addAll []        = 0
addAll (x :: xs) = add x (addAll xs)

------------------------------------------------------------
-- 生成元の位数
------------------------------------------------------------

||| 最大でない元に生成元を足すと、表す数が 1 増える
succWeaken : {n : Nat} -> (x : Fin n) -> ZMod.succ (weaken x) = FS x
succWeaken {n = S _} FZ     = Refl
succWeaken {n = S _} (FS x) = rewrite succWeaken x in Refl

||| 最大の元に生成元を足すと 0 に戻る
succLast : {n : Nat} -> ZMod.succ (last {n}) = FZ
succLast {n = Z}   = Refl
succLast {n = S n} = rewrite succLast {n} in Refl

||| 生成元を足して 0 になる元は、最大の元である
succToZero : {n : Nat} -> (x : ZMod (S n)) -> ZMod.succ x = FZ -> finToNat x = n
succToZero {n = Z}   FZ     _    = Refl
succToZero {n = S _} FZ     same = absurd same
succToZero {n = S _} (FS x) same with (ZMod.succ x) proof found
  _ | FZ   = cong S (succToZero x found)
  _ | FS _ = absurd same

||| 生成元を足して 0 にならなければ、表す数はちょうど 1 増えている
succToSuccessor : {n : Nat} -> (x : ZMod (S n)) -> (y : Fin n) -> ZMod.succ x = FS y -> finToNat x = finToNat y
succToSuccessor {n = S _} FZ     FZ     _    = Refl
succToSuccessor {n = S _} FZ     (FS _) same = absurd (injective same)
succToSuccessor {n = S _} (FS x) y      same with (ZMod.succ x) proof found
  succToSuccessor {n = S _} (FS x) y      same | FZ   = absurd same
  succToSuccessor {n = S _} (FS x) (FS z) Refl | FS z = cong S (succToSuccessor x z found)

||| どの元も、0 に生成元を繰り返し足して得られる
generates : {n : Nat} -> (k : Nat) -> (x : ZMod (S n)) -> finToNat x = k -> iterate k ZMod.succ FZ = x
generates           Z     FZ     _    = Refl
generates           (S _) FZ     same = absurd same
generates           Z     (FS _) same = absurd same
generates {n = S _} (S k) (FS x) same =
  rewrite generates k (weaken x) (trans finToNatWeakenNeutral (injective same)) in
  rewrite succWeaken x in Refl

||| 生成元の位数は n + 1 である
succHasOrder : {n : Nat} -> (x : ZMod (S n)) -> iterate (S n) ZMod.succ x = x
succHasOrder x =
  trans (cong (iterate (S n) succ) (sym (generates (finToNat x) x Refl)))
    (trans (iterateCommutes (S n) (finToNat x) succ FZ)
      (trans (cong (iterate (finToNat x) succ) fromZero) (generates (finToNat x) x Refl)))
  where
    ||| 0 に生成元を n + 1 回足すと 0 に戻る
    fromZero : iterate (S n) (succ {n}) FZ = FZ
    fromZero = rewrite generates n (last {n}) finToNatLastIsBound in rewrite succLast {n} in Refl

------------------------------------------------------------
-- 群の公理
------------------------------------------------------------

||| 0 は右単位元である
addZeroRight : {n : Nat} -> (x : ZMod (S n)) -> add x 0 = x
addZeroRight x = generates (finToNat x) x Refl

||| 演算は可換である
addCommutative : {n : Nat} -> (x, y : ZMod (S n)) -> add x y = add y x
addCommutative x y =
  trans (cong (add x) (sym (addZeroRight y)))
    (trans (iterateCommutes (finToNat x) (finToNat y) succ FZ) (cong (add y) (addZeroRight x)))

||| 生成元を足してから y を足した結果は、y を足してから生成元を足した結果に等しい
addSucc : {n : Nat} -> (x, y : ZMod (S n)) -> add (succ x) y = succ (add x y)
addSucc x y with (ZMod.succ x) proof found
  _ | FZ   = rewrite succToZero x found in sym (succHasOrder y)
  _ | FS z = rewrite succToSuccessor x z found in Refl

||| 演算は結合的である
addAssociative : {n : Nat} -> (x, y, z : ZMod (S n)) -> add x (add y z) = add (add x y) z
addAssociative x y z = go (finToNat x)
  where
    ||| y に生成元を k 回足したものと z の和は、y と z の和に生成元を k 回足したものである
    go : (k : Nat) -> iterate k ZMod.succ (add y z) = add (iterate k ZMod.succ y) z
    go Z     = Refl
    go (S k) = trans (cong succ (go k)) (sym (addSucc (iterate k succ y) z))

||| 逆元を右から足すと 0 になる
addInverseRight : {n : Nat} -> (x : ZMod (S n)) -> add x (inverse x) = 0
addInverseRight x =
  trans (iterateAdds (finToNat x) (S n `minus` finToNat x) succ FZ)
    (trans (cong (\k => iterate k succ FZ) (trans (plusCommutative _ _) (plusMinusLte _ _ (lteSuccLeft (elemSmallerThanBound x)))))
      (succHasOrder FZ))

||| 位数 n + 1 (> 0) の巡回群
export
cyclicGroup : {n : Nat} -> AbelianGroup (ZMod (S n)) 0 ZMod.inverse ZMod.add
cyclicGroup =
  let monoid = mkCommutativeMonoid {z = 0, p = ZMod.add} addAssociative addCommutative (\_ => Refl)
  in MkAbelianGroup monoid.associative monoid.commutative monoid.leftNeutral
       (leftInverse {i = ZMod.inverse, p = ZMod.add} (addInverseRight _) monoid.commutative)

||| 巡回群の 2 つの元の積は、2 つの元の和である
public export
{n : Nat} -> Prelude.Semigroup (ZMod (S n)) where
  (<+>) = add

||| 巡回群の単位元は 0 である
public export
{n : Nat} -> Prelude.Monoid (ZMod (S n)) where
  neutral = 0

------------------------------------------------------------
-- 巡回する型
------------------------------------------------------------

||| 巡回群は、生成元 1 を足すことで巡回する。
||| どの元からどの元へも、行き先の元から出発点の元を引いた差を足せば届く
public export
{n : Nat} -> Cyclic (S n) (ZMod (S n)) where
  next = succ
  returns = succHasOrder
  reachesAll x y = (add y (inverse x) ** reached)
    where
      ||| 出発点の元に、行き先の元から出発点の元を引いた差を足すと、行き先の元になる
      0 reached : add (add y (inverse x)) x = y
      reached =
        trans (sym (addAssociative y (inverse x) x))
          (trans (cong (add y) (trans (addCommutative (inverse x) x) (addInverseRight x))) (addZeroRight y))

------------------------------------------------------------
-- 総和
------------------------------------------------------------

||| 成分ごとの和の総和は、それぞれの総和の和である
export
addAllZip : {n : Nat} -> (xs, ys : Vect k (ZMod (S n))) ->
            addAll (zipWith ZMod.add xs ys) = add (addAll xs) (addAll ys)
addAllZip []        []        = Refl
addAllZip (x :: xs) (y :: ys) =
  rewrite addAllZip xs ys in irrelevantEq (lemma1324 cyclicGroup.csgrp)

||| 0 でない項が 1 つしかなければ、総和はその項に等しい。
||| たとえば、4 つの項 0、0、2、0 の総和は 2 である
export
sumIsSingleTerm :
  {m : Nat} -> (terms : Vect k (ZMod (S m))) -> (i : Fin k) ->
  ((other : Fin k) ->           -- どの番号 other についても、
    Not (other = i) ->          -- other が i でないなら、
    index other terms = 0) ->   -- other 番目の項は 0 である
  addAll terms = index i terms  -- このとき、総和は i 番目の項に等しい
sumIsSingleTerm (x :: xs) FZ zeros = trans (cong (add x) (allZero xs (\i => zeros (FS i) absurd))) cyclicGroup.rightNeutral
  where
    ||| どの項も 0 なら、総和は 0 である
    allZero : (ys : Vect j (ZMod (S m))) -> ((i : Fin j) -> index i ys = 0) -> addAll ys = 0
    allZero []        _     = Refl
    allZero (y :: ys) every = rewrite the (y = 0) (every FZ) in allZero ys (\i => every (FS i))
sumIsSingleTerm (x :: xs) (FS i) zeros =
  rewrite the (x = 0) (zeros FZ absurd) in
  sumIsSingleTerm xs i (\other, differs => zeros (FS other) (\same => differs (injective same)))

||| 位数 2 の巡回群では、2 つの元が等しいことと、2 つの元の和が 0 であることは同値である
export
equalIffSumIsZero : (x, y : ZMod 2) -> (x = y) <=> (add x y = 0)
equalIffSumIsZero x y = MkEquivalence (sumIsZero x y) (isEqual x y)
  where
    ||| 等しい 2 つの元の和は 0 である
    sumIsZero : (u, v : ZMod 2) -> u = v -> add u v = 0
    sumIsZero FZ      FZ      Refl = Refl
    sumIsZero (FS FZ) (FS FZ) Refl = Refl

    ||| 和が 0 である 2 つの元は等しい
    isEqual : (u, v : ZMod 2) -> add u v = 0 -> u = v
    isEqual FZ      FZ      _    = Refl
    isEqual (FS FZ) (FS FZ) _    = Refl
    isEqual FZ      (FS FZ) same = absurd same
    isEqual (FS FZ) FZ      same = absurd same
