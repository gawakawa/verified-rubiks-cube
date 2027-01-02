module VerifiedRubiksCube.Algebra.Cyclic

import public Data.Fin
import public VerifiedRubiksCube.Category.Morphism

%default total

------------------------------------------------------------
-- 巡回する型
------------------------------------------------------------

||| 値が巡回する型。型の引数は巡回の長さである。
||| next を巡回の長さの回数だけ続けると、どの値も元の値に戻る。
||| どの値からも、next を巡回の長さより少ない回数だけ続けて、どの値にも届く
public export
interface Cyclic (0 n : Nat) a | a where
  constructor MkCyclic
  ||| 巡回の順で次の値
  next : a -> a
  ||| どの値も、next を巡回の長さの回数だけ続けると、元の値に戻る
  0 returns : (x : a) -> iterate n next x = x
  ||| どの 2 つの値についても、1 つ目の値から、next を巡回の長さより少ない回数だけ続けて、2 つ目の値に届く
  0 reachesAll : (x, y : a) -> (k : Fin n ** iterate (finToNat k) next x = y)

------------------------------------------------------------
-- 同型に沿って構造を移す
------------------------------------------------------------

||| 同型に沿って、2 つ目の型の巡回の構造を 1 つ目の型に移したもの。
||| 1 つ目の型の next は、値を 2 つ目の型に直して next を使い、1 つ目の型に戻したものである
public export
transport : {0 n : Nat} -> Iso a b -> Cyclic n b => Cyclic n a
transport iso = MkCyclic (over iso (next {n})) returnsTransported reachesAllTransported
  where
    ||| 移した next も、巡回の長さの回数だけ続けると、元の値に戻る
    0 returnsTransported : (x : a) -> iterate n (over iso (next {n})) x = x
    returnsTransported x =
      trans (Iso.iterateOver iso (next {n}) n x) (trans (cong iso.from (returns (iso.to x))) (iso.fromTo x))

    ||| 移した next でも、どの値からも、巡回の長さより少ない回数だけ続けて、どの値にも届く
    0 reachesAllTransported : (x, y : a) -> (k : Fin n ** iterate (finToNat k) (over iso (next {n})) x = y)
    reachesAllTransported x y =
      let (k ** reached) = reachesAll {n} (iso.to x) (iso.to y)
      in (k ** trans (Iso.iterateOver iso (next {n}) (finToNat k) x) (trans (cong iso.from reached) (iso.fromTo y)))
