||| 巡回群
module Cyclic

import public Algebra.Group
import public Data.Fin
import public Data.Vect

%default total

------------------------------------------------------------
-- 群の演算
------------------------------------------------------------

||| 位数 n の巡回群の台集合
public export
Cyclic : Nat -> Type
Cyclic n = Fin n

||| 0 から n - 1 までの数を、n 未満の数の型に移す。n には移り先がない
public export
lower : {n : Nat} -> Fin (S n) -> Maybe (Fin n)
lower {n = Z}   _      = Nothing
lower {n = S _} FZ     = Just FZ
lower {n = S _} (FS x) = map FS (lower x)

||| 生成元 1 を足す
public export
next : {n : Nat} -> Cyclic (S n) -> Cyclic (S n)
next x = maybe FZ FS (lower x)

||| 写像の反復合成
public export
iterate : Nat -> (a -> a) -> a -> a
iterate Z     f x = x
iterate (S k) f x = f (iterate k f x)

||| 群の演算
public export
add : {n : Nat} -> Cyclic (S n) -> Cyclic (S n) -> Cyclic (S n)
add x y = iterate (finToNat x) next y

||| 逆元
public export
inverse : {n : Nat} -> Cyclic (S n) -> Cyclic (S n)
inverse x = iterate (S n `minus` finToNat x) next 0

||| 列に並んだ元の総和
public export
addAll : {n : Nat} -> Vect k (Cyclic (S n)) -> Cyclic (S n)
addAll []        = 0
addAll (x :: xs) = add x (addAll xs)

------------------------------------------------------------
-- 生成元の位数
------------------------------------------------------------

||| 反復合成の回数は足し算できる
iterateAdds : (j, k : Nat) -> (f : a -> a) -> (x : a) -> iterate j f (iterate k f x) = iterate (j + k) f x
iterateAdds Z     k f x = Refl
iterateAdds (S j) k f x = cong f (iterateAdds j k f x)

||| 同じ写像の反復合成どうしは可換である
iterateCommutes : (j, k : Nat) -> (f : a -> a) -> (x : a) ->
                  iterate j f (iterate k f x) = iterate k f (iterate j f x)
iterateCommutes j k f x =
  rewrite iterateAdds j k f x in rewrite iterateAdds k j f x in rewrite plusCommutative j k in Refl

||| 埋め込みで広げた元は、lower でもとに戻る
lowerWeaken : {n : Nat} -> (x : Fin n) -> lower (weaken x) = Just x
lowerWeaken {n = S _} FZ     = Refl
lowerWeaken {n = S _} (FS x) = rewrite lowerWeaken x in Refl

||| 最大の元は、lower の移り先がない
lowerLast : {n : Nat} -> lower (last {n}) = Nothing
lowerLast {n = Z}   = Refl
lowerLast {n = S n} = rewrite lowerLast {n} in Refl

||| lower の移り先がある元は、移しても表す数が変わらない
lowerKeepsNat : {n : Nat} -> (x : Fin (S n)) -> (y : Fin n) -> lower x = Just y -> finToNat x = finToNat y
lowerKeepsNat {n = S _} FZ     FZ     _    = Refl
lowerKeepsNat {n = S _} FZ     (FS _) same = case same of Refl impossible
lowerKeepsNat {n = S _} (FS x) y same with (lower x) proof found
  lowerKeepsNat {n = S _} (FS x) (FS z) Refl | Just z = cong S (lowerKeepsNat x z found)
  lowerKeepsNat {n = S _} (FS x) y same | Nothing = case same of Refl impossible

||| lower の移り先がない元は、最大の元である
lowerMissing : {n : Nat} -> (x : Fin (S n)) -> lower x = Nothing -> finToNat x = n
lowerMissing {n = Z}   FZ     _    = Refl
lowerMissing {n = S _} FZ     same = case same of Refl impossible
lowerMissing {n = S _} (FS x) same with (lower x) proof found
  _ | Nothing = cong S (lowerMissing x found)
  _ | Just _  = case same of Refl impossible

||| 埋め込みで広げても、表す数は変わらない
weakenKeepsNat : (x : Fin n) -> finToNat (weaken x) = finToNat x
weakenKeepsNat FZ     = Refl
weakenKeepsNat (FS x) = cong S (weakenKeepsNat x)

||| 最大の元が表す数
lastNat : {n : Nat} -> finToNat (last {n}) = n
lastNat {n = Z}   = Refl
lastNat {n = S _} = cong S lastNat

||| どの元も、0 に生成元を繰り返し足して得られる
generates : {n : Nat} -> (k : Nat) -> (x : Cyclic (S n)) -> finToNat x = k -> iterate k Cyclic.next FZ = x
generates           Z     FZ     _    = Refl
generates           (S _) FZ     same = absurd same
generates           Z     (FS _) same = absurd same
generates {n = S _} (S k) (FS x) same =
  rewrite generates k (weaken x) (trans (weakenKeepsNat x) (injective same)) in
  rewrite lowerWeaken x in Refl

||| 生成元の位数は n + 1 である
nextHasOrder : {n : Nat} -> (x : Cyclic (S n)) -> iterate (S n) Cyclic.next x = x
nextHasOrder x =
  trans (cong (iterate (S n) next) (sym (generates (finToNat x) x Refl)))
    (trans (iterateCommutes (S n) (finToNat x) next FZ)
      (trans (cong (iterate (finToNat x) next) fromZero) (generates (finToNat x) x Refl)))
  where
    ||| 0 に生成元を n + 1 回足すと 0 に戻る
    fromZero : iterate (S n) (next {n}) FZ = FZ
    fromZero = rewrite generates n (last {n}) lastNat in rewrite lowerLast {n} in Refl

------------------------------------------------------------
-- 群の公理
------------------------------------------------------------

||| 0 は右単位元である
export
addZeroRight : {n : Nat} -> (x : Cyclic (S n)) -> add x 0 = x
addZeroRight x = generates (finToNat x) x Refl

||| 演算は可換である
export
addCommutative : {n : Nat} -> (x, y : Cyclic (S n)) -> add x y = add y x
addCommutative x y =
  trans (cong (add x) (sym (addZeroRight y)))
    (trans (iterateCommutes (finToNat x) (finToNat y) next FZ) (cong (add y) (addZeroRight x)))

||| 生成元を足してから y を足した結果は、y を足してから生成元を足した結果に等しい
addNext : {n : Nat} -> (x, y : Cyclic (S n)) -> add (next x) y = next (add x y)
addNext x y with (lower x) proof found
  _ | Just z  = rewrite lowerKeepsNat x z found in Refl
  _ | Nothing = rewrite lowerMissing x found in sym (nextHasOrder y)

||| 演算は結合的である
export
addAssociative : {n : Nat} -> (x, y, z : Cyclic (S n)) -> add x (add y z) = add (add x y) z
addAssociative x y z = go (finToNat x)
  where
    ||| y に生成元を k 回足したものと z の和は、y と z の和に生成元を k 回足したものである
    go : (k : Nat) -> iterate k Cyclic.next (add y z) = add (iterate k Cyclic.next y) z
    go Z     = Refl
    go (S k) = trans (cong next (go k)) (sym (addNext (iterate k next y) z))

||| 逆元を右から足すと 0 になる
export
addInverseRight : {n : Nat} -> (x : Cyclic (S n)) -> add x (inverse x) = 0
addInverseRight x =
  trans (iterateAdds (finToNat x) (S n `minus` finToNat x) next FZ)
    (trans (cong (\k => iterate k next FZ) (fill x)) (nextHasOrder FZ))
  where
    ||| 位数から元の表す数を引き、その数を足すと、位数に戻る
    fill : {m : Nat} -> (y : Fin m) -> finToNat y + (m `minus` finToNat y) = m
    fill {m = S _} FZ     = Refl
    fill {m = S _} (FS y) = cong S (fill y)

||| 逆元を左から足すと 0 になる
export
addInverseLeft : {n : Nat} -> (x : Cyclic (S n)) -> add (inverse x) x = 0
addInverseLeft x = trans (addCommutative (inverse x) x) (addInverseRight x)

||| 位数 n + 1 (> 0) の巡回群
public export
cyclicGroup : {n : Nat} -> Group (Cyclic (S n)) 0 Cyclic.inverse Cyclic.add
cyclicGroup = MkGroup
  (addAssociative _ _ _)
  Refl
  (addZeroRight _)
  (addInverseLeft _)
  (addInverseRight _)

------------------------------------------------------------
-- 総和
------------------------------------------------------------

||| 4 つの元の和で、中の 2 つを入れ替えても値は変わらない
addInterchange : {n : Nat} -> (w, x, y, z : Cyclic (S n)) -> add (add w x) (add y z) = add (add w y) (add x z)
addInterchange w x y z =
  rewrite sym (addAssociative w x (add y z)) in
  rewrite addAssociative x y z in
  rewrite addCommutative x y in
  rewrite sym (addAssociative y x z) in
  addAssociative w y (add x z)

||| 成分ごとの和の総和は、それぞれの総和の和である
export
addAllZip : {n : Nat} -> (xs, ys : Vect k (Cyclic (S n))) ->
            addAll (zipWith Cyclic.add xs ys) = add (addAll xs) (addAll ys)
addAllZip []        []        = Refl
addAllZip (x :: xs) (y :: ys) =
  rewrite addAllZip xs ys in addInterchange x y (addAll xs) (addAll ys)
