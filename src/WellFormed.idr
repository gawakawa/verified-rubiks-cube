module WellFormed

import Configuration
import Data.Bool.Xor
import Data.Fin

%default total

------------------------------------------------------------
-- 1. ピースの位置に重複はない
------------------------------------------------------------

||| 同じ位置にある 2 個のピースがない
public export
hasNoDuplicates : Piece piece => List (Facing {piece}) -> Bool
hasNoDuplicates []              = True
hasNoDuplicates (first :: rest) = not (any (isSamePosition {piece} first) rest) && hasNoDuplicates {piece} rest

------------------------------------------------------------
-- 2. エッジピースのシールの位置の交換の回数が偶数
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

||| エッジピースの Facing の列について、ピースごとに 2 枚のシールの位置を並べた列。
||| シールの位置は、そのシールが向いている面と、同じピースのもう 1 枚が向いている面の組で表す
public export
listStickerPositions : List EdgeFacing -> List EdgeFacing
listStickerPositions []        = []
listStickerPositions (e :: es) = e :: swap e :: listStickerPositions es

||| 条件に合う要素が列の何番目に最初に現れるか。0 から数え、現れなければ列の長さになる
public export
findNumber : (a -> Bool) -> List a -> Nat
findNumber matches []              = 0
findNumber matches (first :: rest) = if matches first then 0 else S (findNumber matches rest)

||| エッジピースのシールの位置の番号。solved での listStickerPositions の列に並ぶ順に、0 から付ける
public export
numberSticker : EdgeFacing -> Nat
numberSticker sticker = findNumber (sticker ==) (listStickerPositions (facings {piece = EdgePiece} Configuration.solved))

||| エッジピースの Facing の列について、各シールの今の位置の番号を listStickerPositions と同じ順に並べた列
public export
numberStickers : List EdgeFacing -> List Nat
numberStickers []        = []
numberStickers (e :: es) = numberSticker e :: numberSticker (swap e) :: numberStickers es

||| solved での numberStickers の値
public export
allStickers : List Nat
allStickers = numberStickers (facings {piece = EdgePiece} Configuration.solved)

||| エッジピースのシール 2 枚の位置の交換を繰り返して、どのエッジピースも aligned にするとき、交換が奇数回必要である
public export
needsOddEdgeSwaps : Configuration -> Bool
needsOddEdgeSwaps config = needsOddSwaps (numberStickers (facings {piece = EdgePiece} config))

------------------------------------------------------------
-- 3. コーナーピースのひねりの数の合計が 3 の倍数
------------------------------------------------------------

||| コーナーピースのひねりの数。黄か白のシールが U か D を向いていれば 0、
||| U か D を向くシールの時計回りに 1 つ先にあれば 1、2 つ先にあれば 2
public export
measureTwist : CornerFacing -> Fin 3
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
sumTwists config = foldr addTwist 0 (map WellFormed.measureTwist (facings {piece = CornerPiece} config))

------------------------------------------------------------
-- 4. ピースの位置の交換の回数が偶数
------------------------------------------------------------

||| ピースの位置の番号。solved でのピースの並び順に、0 から付ける
public export
numberPiece : Piece piece => Facing {piece} -> Nat
numberPiece facing = findNumber (isSamePosition {piece} facing) (facings {piece} Configuration.solved)

||| ピースの Facing の列について、各ピースの今の位置の番号を並べた列
public export
numberPieces : Piece piece => List (Facing {piece}) -> List Nat
numberPieces = map (numberPiece {piece})

||| ピース 2 個の位置の交換を繰り返して、どのピースも solved での位置に戻すとき、交換が奇数回必要である。
||| エッジピースどうしの交換と、コーナーピースどうしの交換を合わせて数える
public export
needsOddPieceSwaps : Configuration -> Bool
needsOddPieceSwaps config = xor (needsOddSwaps (numberPieces {piece = EdgePiece} (facings {piece = EdgePiece} config)))
                                (needsOddSwaps (numberPieces {piece = CornerPiece} (facings {piece = CornerPiece} config)))

------------------------------------------------------------
-- まとめ
------------------------------------------------------------

||| config が下の 7 つの条件をどれも満たすという命題。
||| 各色のシールの枚数は条件にしない。どのピースが何色かは、edges と corners の並び順で決まっているからである
public export
record WellFormed (config : Configuration) where
  constructor MkWellFormed

  ||| どのエッジピースも、2 枚のシールが 1 本の辺を共有する 2 つの面を向いている
  edgesFit : all (isPlaceable {piece = EdgePiece}) (facings {piece = EdgePiece} config) = True

  ||| どのコーナーピースも、3 枚のシールが 1 つの頂点を共有する 3 つの面を向いている。
  ||| その 3 つの面は、シールを solved に書いた順に読むと、外から見て時計回りに並ぶ
  cornersFit : all (isPlaceable {piece = CornerPiece}) (facings {piece = CornerPiece} config) = True

  ||| 12 個のエッジピースのうち、同じ位置にある 2 個はない
  noDuplicateEdges : hasNoDuplicates {piece = EdgePiece} (facings {piece = EdgePiece} config) = True

  ||| 8 個のコーナーピースのうち、同じ位置にある 2 個はない
  noDuplicateCorners : hasNoDuplicates {piece = CornerPiece} (facings {piece = CornerPiece} config) = True

  ||| エッジピースのシール 2 枚の位置の交換を繰り返して、どのエッジピースも aligned にするとき、交換の回数は偶数である
  evenEdgeSwaps : needsOddEdgeSwaps config = False

  ||| 8 個のコーナーピースのひねりの数の合計は、3 の倍数である
  twistsDivisible : sumTwists config = 0

  ||| ピース 2 個の位置の交換を繰り返して、どのピースも solved での位置に戻すとき、交換の回数は偶数である
  evenPieceSwaps : needsOddPieceSwaps config = False

||| solved は WellFormed である
export
solvedIsWellFormed : WellFormed Configuration.solved
solvedIsWellFormed = MkWellFormed Refl Refl Refl Refl Refl Refl Refl

