||| 正しい形のルービックキューブとは何かを、ここだけで定める。
||| 並べた性質は、solve に渡されるキューブについての仮定（事前条件）になる。
|||
||| エッジピース：シールが 2 枚の部品。コーナーピース：シールが 3 枚の部品。
||| 辺、頂点：全体を 1 つの立方体と見たときの辺と頂点。部品のことは指さない。
module WellFormed

import Configuration
import Data.Bool
import Data.Bool.Xor
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total

------------------------------------------------------------
-- 1. シールがある面の組み合わせ
------------------------------------------------------------

||| 向かい合う面
public export
getOpposite : Face -> Face
getOpposite Up    = Down
getOpposite Down  = Up
getOpposite Right = Left
getOpposite Left  = Right
getOpposite Front = Back
getOpposite Back  = Front

||| 2 つの面が同じ辺を共有する
public export
shareEdge : EdgeState -> Bool
shareEdge (a, b) = a /= b && a /= getOpposite b

||| 8 つの頂点。頂点を共有する 3 つの面を時計回りに並べて表す
public export
vertices : List (Face, Face, Face)
vertices =
  [ (Up,   Right, Front), (Up,   Back,  Right), (Up,   Left,  Back), (Up,   Front, Left)
  , (Down, Front, Right), (Down, Right, Back),  (Down, Back,  Left), (Down, Left,  Front)
  ]

||| 3 つの面が同じ頂点を共有し、時計回りに並んでいる
public export
isClockwise : CornerState -> Bool
isClockwise (a, b, c) = elem (a, b, c) vertices || elem (b, c, a) vertices || elem (c, a, b) vertices

------------------------------------------------------------
-- 2. ピースの場所に重複はない
------------------------------------------------------------

||| エッジピースの場所。どちらのシールがどちらの面にあるかは区別しない
public export
data EdgePlace = MkEdgePlace EdgeState

public export
Eq EdgePlace where
  MkEdgePlace (a, b) == MkEdgePlace other = (a, b) == other || (b, a) == other

||| コーナーピースの場所。どのシールがどの面にあるかは区別しない
public export
data CornerPlace = MkCornerPlace CornerState

public export
Eq CornerPlace where
  MkCornerPlace (a, b, c) == MkCornerPlace other =
    (a, b, c) == other || (b, c, a) == other || (c, a, b) == other

||| リストに重複がない
public export
hasNoDuplicates : Eq a => List a -> Bool
hasNoDuplicates []              = True
hasNoDuplicates (first :: rest) = not (elem first rest) && hasNoDuplicates rest

------------------------------------------------------------
-- 3. エッジピースのシールの位置の交換の回数が偶数
------------------------------------------------------------

||| 列の中に、x より小さい番号が奇数個ある
public export
hasOddSmaller : Nat -> List Nat -> Bool
hasOddSmaller x []        = False
hasOddSmaller x (y :: ys) = xor (x > y) (hasOddSmaller x ys)

||| 番号の列を小さい順に戻すのに、2 つの番号の位置の交換が奇数回必要である。
||| 大きい番号が小さい番号より前にある組を数え、その数が奇数かどうかで調べる
public export
needsOddSwaps : List Nat -> Bool
needsOddSwaps []        = False
needsOddSwaps (x :: xs) = xor (hasOddSmaller x xs) (needsOddSwaps xs)

||| エッジピースのシールがある 24 か所。場所は、シールがある面と、同じピースのもう 1 枚がある面の組で表す
public export
listStickerPlaces : List EdgeState -> List EdgeState
listStickerPlaces []        = []
listStickerPlaces (e :: es) = e :: swap e :: listStickerPlaces es

||| 列の中で place が最初に現れる位置。0 から数え、見つからなければ列の長さ
public export
findNumber : Eq a => a -> List a -> Nat
findNumber place []              = 0
findNumber place (first :: rest) = if place == first then 0 else S (findNumber place rest)

||| 場所の番号。完成形でのシールの順番で付ける
public export
numberPlace : EdgeState -> Nat
numberPlace place = findNumber place (listStickerPlaces (toList Configuration.solved.edges))

||| 24 枚のシールについて、今ある場所の番号を並べた列
public export
numberStickers : List EdgeState -> List Nat
numberStickers []        = []
numberStickers (e :: es) = numberPlace e :: numberPlace (swap e) :: numberStickers es

||| 完成形での番号の列
public export
allNumbers : List Nat
allNumbers = numberStickers (toList Configuration.solved.edges)

||| 完成形に戻すのに、エッジピースのシール 2 枚の位置の交換が奇数回必要である
public export
needsOddEdgeSwaps : Configuration -> Bool
needsOddEdgeSwaps config = needsOddSwaps (numberStickers (toList config.edges))

------------------------------------------------------------
-- 4. コーナーピースのひねりの数の合計が 3 の倍数
------------------------------------------------------------

||| コーナーピースのひねりの数。黄か白のシールが、上か下の面にあれば 0、
||| そこから時計回りに 1 つ隣の面にあれば 1、2 つ隣の面にあれば 2
public export
measureTwist : CornerState -> Fin 3
measureTwist (marked, next, last) =
  if isUpOrDown marked then 0 else if isUpOrDown last then 1 else 2
  where
    ||| 面が上か下である
    isUpOrDown : Face -> Bool
    isUpOrDown face = face == Up || face == Down

||| 3 で割った余りに 1 を足す
public export
addOne : Fin 3 -> Fin 3
addOne FZ           = 1
addOne (FS FZ)      = 2
addOne (FS (FS FZ)) = 0

||| 3 で割った余りどうしの足し算。標準の Fin の + は、型検査のときに計算が進まないので使えない
public export
addTwist : Fin 3 -> Fin 3 -> Fin 3
addTwist FZ           b = b
addTwist (FS FZ)      b = addOne b
addTwist (FS (FS FZ)) b = addOne (addOne b)

||| 8 個のコーナーピースのひねりの数の合計を 3 で割った余り
public export
sumTwists : Configuration -> Fin 3
sumTwists config = foldr addTwist 0 (map measureTwist (toList config.corners))

------------------------------------------------------------
-- 5. ピースの位置の交換の回数が偶数
------------------------------------------------------------

||| エッジピースの場所の番号。完成形での順番で付ける
public export
numberEdgePlace : EdgeState -> Nat
numberEdgePlace edge = findNumber (MkEdgePlace edge) (map MkEdgePlace (toList Configuration.solved.edges))

||| コーナーピースの場所の番号。完成形での順番で付ける
public export
numberCornerPlace : CornerState -> Nat
numberCornerPlace corner = findNumber (MkCornerPlace corner) (map MkCornerPlace (toList Configuration.solved.corners))

||| 完成形に戻すのに、ピース 2 個の位置の交換が奇数回必要である
public export
needsOddPieceSwaps : Configuration -> Bool
needsOddPieceSwaps config = xor (needsOddSwaps (map numberEdgePlace (toList config.edges)))
                                (needsOddSwaps (map numberCornerPlace (toList config.corners)))

------------------------------------------------------------
-- まとめ
------------------------------------------------------------

||| 正しい形のルービックキューブ。
||| 色の枚数は書かない。どのピースが何色かは Configuration の並び順で決まっていて、変えようがないからである。
public export
record WellFormed (config : Configuration) where
  constructor MkWellFormed

  ||| エッジピースの 2 枚のシールは、同じ辺を共有する 2 つの面に 1 枚ずつある。
  edgesFit : all WellFormed.shareEdge config.edges = True

  ||| コーナーピースの 3 枚のシールは、同じ頂点を共有する 3 つの面に 1 枚ずつある。
  ||| コーナーピースの 3 色を黄か白から時計回りに読むと、完成形と同じ順番になる。
  cornersFit : all WellFormed.isClockwise config.corners = True

  ||| 12 個のエッジピースの場所に重複はない。
  noDuplicateEdgePlaces : hasNoDuplicates (map MkEdgePlace (toList config.edges)) = True

  ||| 8 個のコーナーピースの場所に重複はない。
  noDuplicateCornerPlaces : hasNoDuplicates (map MkCornerPlace (toList config.corners)) = True

  ||| エッジピースのシールの位置を 2 枚ずつ交換して完成形に戻すとき、交換の回数は偶数である。
  evenEdgeSwaps : needsOddEdgeSwaps config = False

  ||| 8 個のコーナーピースのひねりの数の合計は、3 の倍数である。
  twistsDivisible : sumTwists config = 0

  ||| ピースの位置を 2 個ずつ交換して、すべてのピースを完成形の場所に戻すとき、交換の回数は偶数である。
  evenPieceSwaps : needsOddPieceSwaps config = False

||| 完成形はすべての条件を満たす
export
solvedIsWellFormed : WellFormed Configuration.solved
solvedIsWellFormed = MkWellFormed Refl Refl Refl Refl Refl Refl Refl

