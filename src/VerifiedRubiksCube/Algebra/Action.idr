module VerifiedRubiksCube.Algebra.Action

%default total

||| モノイドの元は、型の値を左から動かす。単位元は値を動かさず、2 つの元の積で動かすことは、右の元で動かしてから左の元で動かすことである
public export
interface Monoid s => LAct x s | x where
  constructor MkLAct
  lact : s -> x -> x
  0 lactNeutral : (y : x) -> lact Prelude.neutral y = y
  0 lactCompose : (g, h : s) -> (y : x) -> lact (g <+> h) y = lact g (lact h y)

||| モノイドの元は、型の値を右から動かす。単位元は値を動かさず、2 つの元の積で動かすことは、左の元で動かしてから右の元で動かすことである
public export
interface Monoid s => RAct x s | x where
  ract : x -> s -> x
  0 ractNeutral : (y : x) -> ract y Prelude.neutral = y
  0 ractCompose : (y : x) -> (g, h : s) -> ract y (g <+> h) = ract (ract y g) h

||| どの元で動かすことも、積と単位元を保つ
public export
interface (Prelude.Monoid x, LAct x s) => LActMorphism x s | x where
  0 lactProduct : (g : s) -> (y, z : x) -> lact g (y <+> z) = lact g y <+> lact g z
  0 lactNeutralElement : (g : s) -> lact g (Prelude.neutral {ty = x}) = Prelude.neutral {ty = x}

||| 写像が同変であるとは、どのモノイドの元についても、引数をその元で動かしてから写した結果と、写した結果をその元で動かしたものが等しいことである
public export
0 Equivariant : (0 m : Type) -> (LAct a m, LAct b m) => (a -> b) -> Type
Equivariant m f = (g : m) -> (y : a) -> f (lact g y) = lact g (f y)

||| 列を前から順に処理する 2 つの関数は、要素が 1 つだけの列で結果が同じなら、どの列でも結果が同じになる。
|||
||| 例: 10 に列 [2, 3] を足すとき、
||| 前から 1 つずつ足す関数: (10 + 2) + 3 = 15
||| 先に合計してから足す関数: 10 + (2 + 3) = 15
||| 要素が 1 つだけの列 [2] なら、どちらも 10 + 2 になる。
export
listRActEq :
  (first, second : x -> List a -> x) ->
  ((start : x) -> first start [] = start) ->                          -- 1 つ目の関数は、空の列では値を変えず、
  ((start : x) -> (front, back : List a) ->                           -- 2 つの列をつないだ列を処理することは、
    first start (front ++ back) = first (first start front) back) ->  -- 前の列を処理してから後ろの列を処理することである。
  ((start : x) -> second start [] = start) ->                         -- 2 つ目の関数も、空の列では値を変えず、
  ((start : x) -> (front, back : List a) ->                           -- 2 つの列をつないだ列を処理することは、
    second start (front ++ back) = second (second start front) back) -> -- 前の列を処理してから後ろの列を処理することである。
  ((start : x) -> (item : a) -> first start [item] = second start [item]) -> -- 要素が 1 つだけの列で 2 つの関数の結果が同じなら、
  (items : List a) -> (start : x) -> first start items = second start items -- どの列でも 2 つの関数の結果は同じである
listRActEq first second firstNeutral firstAppend secondNeutral secondAppend single [] start =
  trans (firstNeutral start) (sym (secondNeutral start))
listRActEq first second firstNeutral firstAppend secondNeutral secondAppend single (item :: items) start =
  trans (firstAppend start [item] items)
    (trans (cong (\value => first value items) (single start item))
      (trans (listRActEq first second firstNeutral firstAppend secondNeutral secondAppend single items (second start [item]))
        (sym (secondAppend start [item] items))))
