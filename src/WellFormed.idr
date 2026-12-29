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

||| 反対側の面
public export
getOpposite : Face -> Face
getOpposite U = D
getOpposite D = U
getOpposite R = L
getOpposite L = R
getOpposite F = B
getOpposite B = F

||| 2 つの面が 1 本の辺を共有する。同じ面どうしと、反対側の面どうしは辺を共有しない
public export
shareEdge : EdgeState -> Bool
shareEdge (a, b) = a /= b && a /= getOpposite b

||| キューブ全体を 1 つの立方体と見たときの、8 つの頂点。
||| 頂点ごとに、その頂点を共有する 3 つの面を、外から見て時計回りに並べる
public export
vertices : List (Face, Face, Face)
vertices =
  [ (U, R, F), (U, B, R), (U, L, B), (U, F, L)
  , (D, F, R), (D, R, B), (D, B, L), (D, L, F)
  ]

||| 3 つの面が 1 つの頂点を共有し、外から見て時計回りに並んでいる。どの面から読み始めてもよい
public export
isClockwise : CornerState -> Bool
isClockwise (a, b, c) = elem (a, b, c) vertices || elem (b, c, a) vertices || elem (c, a, b) vertices

------------------------------------------------------------
-- 2. ピースの場所に重複はない
------------------------------------------------------------

||| エッジピースのある場所。2 枚のシールのどちらがどちらの面を向いているかは区別しない
public export
data EdgePlace = MkEdgePlace EdgeState

||| 2 つの組が同じ場所を表す。シールを書く順だけが違う組は、同じ場所とみなす
public export
Eq EdgePlace where
  MkEdgePlace (a, b) == MkEdgePlace other = (a, b) == other || (b, a) == other

||| コーナーピースのある場所。3 枚のシールのどれがどの面を向いているかは区別しない
public export
data CornerPlace = MkCornerPlace CornerState

||| 2 つの組が同じ場所を表す。書き始めるシールだけが違う組は、同じ場所とみなす
public export
Eq CornerPlace where
  MkCornerPlace (a, b, c) == MkCornerPlace other =
    (a, b, c) == other || (b, c, a) == other || (c, a, b) == other

||| リストに、同じ要素が 2 回以上現れない
public export
hasNoDuplicates : Eq a => List a -> Bool
hasNoDuplicates []              = True
hasNoDuplicates (first :: rest) = not (elem first rest) && hasNoDuplicates rest

------------------------------------------------------------
-- 3. エッジピースのシールの位置の交換の回数が偶数
------------------------------------------------------------

||| 列の中に、x より小さい数が奇数個ある
public export
hasOddSmaller : Nat -> List Nat -> Bool
hasOddSmaller x []        = False
hasOddSmaller x (y :: ys) = xor (x > y) (hasOddSmaller x ys)

||| 番号の列を小さい順に並べ替えるのに、2 つの番号の位置の交換が奇数回必要である
public export
needsOddSwaps : List Nat -> Bool
needsOddSwaps []        = False
needsOddSwaps (x :: xs) = xor (hasOddSmaller x xs) (needsOddSwaps xs)

||| エッジピースの状態の列について、ピースごとに 2 枚のシールの場所を並べた列。
||| シールの場所は、そのシールが向いている面と、同じピースのもう 1 枚が向いている面の組で表す
public export
listStickerPlaces : List EdgeState -> List EdgeState
listStickerPlaces []        = []
listStickerPlaces (e :: es) = e :: swap e :: listStickerPlaces es

||| place が列の何番目に最初に現れるか。0 から数え、現れなければ列の長さになる
public export
findNumber : Eq a => a -> List a -> Nat
findNumber place []              = 0
findNumber place (first :: rest) = if place == first then 0 else S (findNumber place rest)

||| エッジピースのシールの場所の番号。solved での listStickerPlaces の列に並ぶ順に、0 から付ける
public export
numberPlace : EdgeState -> Nat
numberPlace place = findNumber place (listStickerPlaces (toList Configuration.solved.edges))

||| エッジピースの状態の列について、各シールの今の場所の番号を listStickerPlaces と同じ順に並べた列
public export
numberStickers : List EdgeState -> List Nat
numberStickers []        = []
numberStickers (e :: es) = numberPlace e :: numberPlace (swap e) :: numberStickers es

||| solved での numberStickers の値
public export
allNumbers : List Nat
allNumbers = numberStickers (toList Configuration.solved.edges)

||| エッジピースのシール 2 枚の位置の交換を繰り返して、どのエッジピースも aligned にするとき、交換が奇数回必要である
public export
needsOddEdgeSwaps : Configuration -> Bool
needsOddEdgeSwaps config = needsOddSwaps (numberStickers (toList config.edges))

------------------------------------------------------------
-- 4. コーナーピースのひねりの数の合計が 3 の倍数
------------------------------------------------------------

||| コーナーピースのひねりの数。黄か白のシールが U か D を向いていれば 0、
||| U か D を向くシールの時計回りに 1 つ先にあれば 1、2 つ先にあれば 2
public export
measureTwist : CornerState -> Fin 3
measureTwist (marked, next, last) =
  if isUpOrDown marked then 0 else if isUpOrDown last then 1 else 2
  where
    ||| 面が U か D である
    isUpOrDown : Face -> Bool
    isUpOrDown face = face == U || face == D

||| 3 で割った余りに 1 を足し、3 で割った余りにする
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

||| 8 個のコーナーピースのひねりの数の合計を、3 で割った余り
public export
sumTwists : Configuration -> Fin 3
sumTwists config = foldr addTwist 0 (map measureTwist (toList config.corners))

------------------------------------------------------------
-- 5. ピースの位置の交換の回数が偶数
------------------------------------------------------------

||| エッジピースのある場所の番号。solved.edges に並ぶ順に、0 から付ける
public export
numberEdgePlace : EdgeState -> Nat
numberEdgePlace edge = findNumber (MkEdgePlace edge) (map MkEdgePlace (toList Configuration.solved.edges))

||| コーナーピースのある場所の番号。solved.corners に並ぶ順に、0 から付ける
public export
numberCornerPlace : CornerState -> Nat
numberCornerPlace corner = findNumber (MkCornerPlace corner) (map MkCornerPlace (toList Configuration.solved.corners))

||| ピース 2 個の位置の交換を繰り返して、どのピースも solved での場所に戻すとき、交換が奇数回必要である。
||| エッジピースどうしの交換と、コーナーピースどうしの交換を合わせて数える
public export
needsOddPieceSwaps : Configuration -> Bool
needsOddPieceSwaps config = xor (needsOddSwaps (map numberEdgePlace (toList config.edges)))
                                (needsOddSwaps (map numberCornerPlace (toList config.corners)))

------------------------------------------------------------
-- まとめ
------------------------------------------------------------

||| config が下の 7 つの条件をどれも満たすという命題。
||| 各色のシールの枚数は条件にしない。どのピースが何色かは、edges と corners の並び順で決まっているからである
public export
record WellFormed (config : Configuration) where
  constructor MkWellFormed

  ||| どのエッジピースも、2 枚のシールが 1 本の辺を共有する 2 つの面を向いている
  edgesFit : all WellFormed.shareEdge config.edges = True

  ||| どのコーナーピースも、3 枚のシールが 1 つの頂点を共有する 3 つの面を向いている。
  ||| その 3 つの面は、シールを solved に書いた順に読むと、外から見て時計回りに並ぶ
  cornersFit : all WellFormed.isClockwise config.corners = True

  ||| 12 個のエッジピースのうち、同じ場所にある 2 個はない
  noDuplicateEdgePlaces : hasNoDuplicates (map MkEdgePlace (toList config.edges)) = True

  ||| 8 個のコーナーピースのうち、同じ場所にある 2 個はない
  noDuplicateCornerPlaces : hasNoDuplicates (map MkCornerPlace (toList config.corners)) = True

  ||| エッジピースのシール 2 枚の位置の交換を繰り返して、どのエッジピースも aligned にするとき、交換の回数は偶数である
  evenEdgeSwaps : needsOddEdgeSwaps config = False

  ||| 8 個のコーナーピースのひねりの数の合計は、3 の倍数である
  twistsDivisible : sumTwists config = 0

  ||| ピース 2 個の位置の交換を繰り返して、どのピースも solved での場所に戻すとき、交換の回数は偶数である
  evenPieceSwaps : needsOddPieceSwaps config = False

||| solved は WellFormed である
export
solvedIsWellFormed : WellFormed Configuration.solved
solvedIsWellFormed = MkWellFormed Refl Refl Refl Refl Refl Refl Refl

