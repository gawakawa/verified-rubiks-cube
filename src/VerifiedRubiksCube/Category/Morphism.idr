module VerifiedRubiksCube.Category.Morphism

import public Control.Function
import public Data.Fin
import public Data.Fin.Split
import Data.Nat

%default total

------------------------------------------------------------
-- 反復合成
------------------------------------------------------------

||| 写像を、与えた回数だけ続けて使ったもの
public export
iterate : Nat -> (a -> a) -> a -> a
iterate Z     f x = x
iterate (S k) f x = f (iterate k f x)

||| 写像を続けて使う回数は足し算できる
export
iterateAdds : (j, k : Nat) -> (f : a -> a) -> (x : a) -> iterate j f (iterate k f x) = iterate (j + k) f x
iterateAdds Z     k f x = Refl
iterateAdds (S j) k f x = cong f (iterateAdds j k f x)

||| 同じ写像を続けて使うとき、先に使う回数と後に使う回数を入れ替えても、結果は変わらない
export
iterateCommutes : (j, k : Nat) -> (f : a -> a) -> (x : a) ->
                  iterate j f (iterate k f x) = iterate k f (iterate j f x)
iterateCommutes j k f x =
  rewrite iterateAdds j k f x in rewrite iterateAdds k j f x in rewrite plusCommutative j k in Refl

------------------------------------------------------------
-- 逆写像と同型
------------------------------------------------------------

||| 1 つ目の写像が 2 つ目の写像の左逆写像であること。
||| どの値も、2 つ目の写像で写してから 1 つ目の写像で写すと、元の値に戻る
public export
0 LeftInverse : (b -> a) -> (a -> b) -> Type
LeftInverse g f = (x : a) -> g (f x) = x

||| 1 つ目の写像が 2 つ目の写像の右逆写像であること。
||| どの値も、1 つ目の写像で写してから 2 つ目の写像で写すと、元の値に戻る
public export
0 RightInverse : (b -> a) -> (a -> b) -> Type
RightInverse g f = LeftInverse f g

||| 片方の向きだけ往復できる 2 つの写像の組。
||| 1 つ目の型の値は、2 つ目の型に写してから戻すと、元の値に戻る
public export
record Retract a b where
  constructor MkRetract
  to : a -> b
  from : b -> a
  0 fromTo : LeftInverse from to

||| 2 つの型の同型。2 つの写像が互いに逆の写像である。
||| 関数外延性がないので、法則は値ごとの等式で書く
public export
record Iso a b where
  constructor MkIso
  to : a -> b
  from : b -> a
  0 fromTo : LeftInverse from to
  0 toFrom : RightInverse from to

namespace Iso
  ||| 同型から、1 つ目の型から 2 つ目の型に写して戻す向きの往復だけを取り出したもの
  public export
  (.retract) : Iso a b -> Retract a b
  (.retract) iso = MkRetract iso.to iso.from iso.fromTo

  ||| 2 つ目の型の上の写像を使って、1 つ目の型の値を動かす。値を同型で 2 つ目の型に直し、写像を使い、1 つ目の型に戻す
  public export
  over : Iso a b -> (b -> b) -> a -> a
  over iso f x = iso.from (f (iso.to x))

  ||| 同型で移した写像を続けて使った結果は、値を 2 つ目の型に直し、元の写像を同じ回数だけ続けて使い、1 つ目の型に戻したものに等しい
  export
  0 iterateOver : (iso : Iso a b) -> (f : b -> b) -> (k : Nat) -> (x : a) -> iterate k (over iso f) x = over iso (iterate k f) x
  iterateOver iso f Z     x = sym (iso.fromTo x)
  iterateOver iso f (S k) x =
    trans (cong (over iso f) (iterateOver iso f k x))
      (cong (\y => iso.from (f y)) (iso.toFrom (iterate k f (iso.to x))))

namespace Retract
  ||| 往復の組の 1 つ目の写像は単射である。
  ||| 1 つ目の写像で写した 2 つの値が等しければ、2 つ目の写像で戻した元の値も等しい
  export
  toInjective : (retract : Retract a b) -> Injective retract.to
  toInjective retract =
    MkInjective (\same => irrelevantEq (trans (sym (retract.fromTo _)) (trans (cong retract.from same) (retract.fromTo _))))

||| どの型も、恒等写像で自分自身と同型である
public export
isoRefl : Iso a a
isoRefl = MkIso id id (\_ => Refl) (\_ => Refl)

||| 1 つ目の型と 2 つ目の型の同型と、2 つ目の型と 3 つ目の型の同型を続けると、1 つ目の型と 3 つ目の型の同型になる
public export
isoTrans : Iso a b -> Iso b c -> Iso a c
isoTrans first second =
  MkIso (second.to . first.to) (first.from . second.from)
    (\x => trans (cong first.from (second.fromTo (first.to x))) (first.fromTo x))
    (\z => trans (cong second.to (first.toFrom (second.from z))) (second.toFrom z))

||| 同型の 2 つの写像を入れ替えると、逆の向きの同型になる
public export
isoSym : Iso a b -> Iso b a
isoSym iso = MkIso iso.from iso.to iso.toFrom iso.fromTo

||| 組の成分ごとの同型から、組の同型を作る
public export
pairCong : Iso a c -> Iso b d -> Iso (a, b) (c, d)
pairCong first second =
  MkIso (bimap first.to second.to) (bimap first.from second.from) fromToPair toFromPair
  where
    ||| 組を成分ごとに写してから戻すと、元の組に戻る
    0 fromToPair : (pair : (a, b)) -> bimap first.from second.from (bimap first.to second.to pair) = pair
    fromToPair (x, y) = cong2 MkPair (first.fromTo x) (second.fromTo y)

    ||| 写した先の組を成分ごとに戻してから写すと、元の組に戻る
    0 toFromPair : (pair : (c, d)) -> bimap first.to second.to (bimap first.from second.from pair) = pair
    toFromPair (x, y) = cong2 MkPair (first.toFrom x) (second.toFrom y)

||| 2 つの番号の組と、組を辞書式に並べた順の番号の同型。
||| 組の番号は、1 つ目の番号に 2 つ目の番号の個数を掛け、2 つ目の番号を足したものである
public export
finPairTimes : {m, n : Nat} -> Iso (Fin m, Fin n) (Fin (m * n))
finPairTimes = MkIso (uncurry indexProd) splitProd fromToPair indexOfSplitProdInverse
  where
    ||| 番号の組を番号に直してから組に戻すと、元の組に戻る
    0 fromToPair : (pair : (Fin m, Fin n)) -> splitProd (uncurry (indexProd {m} {n}) pair) = pair
    fromToPair (i, j) = splitOfIndexProdInverse i j
