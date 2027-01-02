module VerifiedRubiksCube.Cube.Geometry

import public VerifiedRubiksCube.Algebra.Action
import public VerifiedRubiksCube.Algebra.ZMod
import Data.Fin.Properties
import Data.Nat
import Data.Nat.Division

%default total

------------------------------------------------------------
-- 軸
------------------------------------------------------------

||| 座標の 3 つの軸。X は L の面から R の面の向きに、Y は D の面から U の面の向きに、Z は B の面から F の面の向きに大きくなる
public export
data Axis = X | Y | Z

||| 軸と、位数 3 の巡回群の元の同型。X を 0、Y を 1、Z を 2 に写す
public export
axisIso : Iso Axis (ZMod 3)
axisIso = MkIso toZMod fromZMod fromToAxis toFromAxis
  where
    ||| 軸を、位数 3 の巡回群の元に直したもの
    toZMod : Axis -> ZMod 3
    toZMod X = 0
    toZMod Y = 1
    toZMod Z = 2

    ||| 位数 3 の巡回群の元を、軸に直したもの
    fromZMod : ZMod 3 -> Axis
    fromZMod FZ           = X
    fromZMod (FS FZ)      = Y
    fromZMod (FS (FS FZ)) = Z

    ||| 軸を巡回群の元に直してから軸に戻すと、元の軸に戻る
    0 fromToAxis : (axis : Axis) -> fromZMod (toZMod axis) = axis
    fromToAxis X = Refl
    fromToAxis Y = Refl
    fromToAxis Z = Refl

    ||| 巡回群の元を軸に直してから巡回群の元に戻すと、元の元に戻る
    0 toFromAxis : (element : ZMod 3) -> toZMod (fromZMod element) = element
    toFromAxis FZ           = Refl
    toFromAxis (FS FZ)      = Refl
    toFromAxis (FS (FS FZ)) = Refl

||| 軸は X、Y、Z の順に巡回する。位数 3 の巡回群の構造を、軸と巡回群の元の同型に沿って移したものである
public export
%hint
cyclicAxis : Cyclic 3 Axis
cyclicAxis = transport axisIso

------------------------------------------------------------
-- 座標
------------------------------------------------------------

||| 3 つの軸 x、y、z の値の組。どの値も、キューブの 1 辺に並ぶピースの数より小さい
public export
record Coordinates (n : Nat) where
  constructor MkCoordinates
  x : Fin n
  y : Fin n
  z : Fin n

||| 座標の組の、指定した軸の成分
public export
projection : Axis -> Coordinates n -> Fin n
projection X coordinates = coordinates.x
projection Y coordinates = coordinates.y
projection Z coordinates = coordinates.z

------------------------------------------------------------
-- 面
------------------------------------------------------------

||| ルービックキューブの 6 つの面。
||| 中心のシールの色は、U 黄、D 白、F 緑、B 青、R 橙、L 赤である。中心のシールが同じ色の面の文字を、シールの文字と呼ぶ。
||| たとえば、白のシールの文字は D である。
|||
|||     +-----+
|||    /  U  /|
|||   +-----+R|
|||   |     | +
|||   |  F  |/
|||   +-----+
|||
||| D、L、B は、それぞれ U、R、F の反対側の面である。
public export
data Face = U | D | R | L | F | B

||| 面と、面に垂直な軸と面がある側の端の組の同型。
||| 端 0 は座標 0 の側で、端 1 は座標がいちばん大きい側である。たとえば、U の面は軸 Y の端 1 の側にある
public export
faceIso : Iso Face (Axis, ZMod 2)
faceIso = MkIso toAxisEnd fromAxisEnd fromToFace toFromFace
  where
    ||| 面を、面に垂直な軸と面がある側の端の組に直したもの
    toAxisEnd : Face -> (Axis, ZMod 2)
    toAxisEnd U = (Y, 1)
    toAxisEnd D = (Y, 0)
    toAxisEnd R = (X, 1)
    toAxisEnd L = (X, 0)
    toAxisEnd F = (Z, 1)
    toAxisEnd B = (Z, 0)

    ||| 軸と端の組を、その軸のその端の側にある面に直したもの
    fromAxisEnd : (Axis, ZMod 2) -> Face
    fromAxisEnd (Y, FS FZ) = U
    fromAxisEnd (Y, FZ)    = D
    fromAxisEnd (X, FS FZ) = R
    fromAxisEnd (X, FZ)    = L
    fromAxisEnd (Z, FS FZ) = F
    fromAxisEnd (Z, FZ)    = B

    ||| 面を軸と端の組に直してから面に戻すと、元の面に戻る
    0 fromToFace : (face : Face) -> fromAxisEnd (toAxisEnd face) = face
    fromToFace U = Refl
    fromToFace D = Refl
    fromToFace R = Refl
    fromToFace L = Refl
    fromToFace F = Refl
    fromToFace B = Refl

    ||| 軸と端の組を面に直してから軸と端の組に戻すと、元の組に戻る
    0 toFromFace : (axisEnd : (Axis, ZMod 2)) -> toAxisEnd (fromAxisEnd axisEnd) = axisEnd
    toFromFace (Y, FS FZ) = Refl
    toFromFace (Y, FZ)    = Refl
    toFromFace (X, FS FZ) = Refl
    toFromFace (X, FZ)    = Refl
    toFromFace (Z, FS FZ) = Refl
    toFromFace (Z, FZ)    = Refl

------------------------------------------------------------
-- 回転
------------------------------------------------------------

||| キューブの中心を通る軸のまわりに、90 度回せる型
public export
interface Rotatable t where
  ||| 指定した軸のまわりに、軸の正の側から見て時計回りに 90 度回したもの
  rotate : Axis -> t -> t

||| 座標の組は、キューブの中心を通る軸のまわりに回す。回す軸に垂直な 2 つの成分の一方は、キューブの中心で折り返す
public export
{n : Nat} -> Rotatable (Coordinates n) where
  rotate X (MkCoordinates x y z) = MkCoordinates x z (complement y)
  rotate Y (MkCoordinates x y z) = MkCoordinates (complement z) y x
  rotate Z (MkCoordinates x y z) = MkCoordinates y (complement x) z

||| 面に垂直な軸と面がある側の端の組を、指定した軸のまわりに回したもの。座標の組の回し方と同じ規則で回す
public export
rotateAxisEnd : Axis -> (Axis, ZMod 2) -> (Axis, ZMod 2)
rotateAxisEnd X (X, end) = (X, end)
rotateAxisEnd X (Y, end) = (Z, complement end)
rotateAxisEnd X (Z, end) = (Y, end)
rotateAxisEnd Y (X, end) = (Z, end)
rotateAxisEnd Y (Y, end) = (Y, end)
rotateAxisEnd Y (Z, end) = (X, complement end)
rotateAxisEnd Z (X, end) = (Y, complement end)
rotateAxisEnd Z (Y, end) = (X, end)
rotateAxisEnd Z (Z, end) = (Z, end)

||| 面は、面に垂直な軸と面がある側の端の組に直して回す
public export
Rotatable Face where
  rotate axis = over faceIso (rotateAxisEnd axis)

||| 組は、成分ごとに回す
public export
(Rotatable a, Rotatable b) => Rotatable (a, b) where
  rotate axis (first, second) = (rotate axis first, rotate axis second)

||| 軸を並べた列は、回せる型の値を、列の後ろの軸から順に回して動かす
public export
%hint
rotationAction : Rotatable t => LAct t (List Axis)
rotationAction = MkLAct (\axes, value => foldr rotate value axes) (\_ => Refl) rotateAppend
  where
    ||| 2 つの列をつないだ列で回すことは、後ろの列で回してから前の列で回すことである
    0 rotateAppend : (front, back : List Axis) -> (value : t) ->
                     foldr Geometry.rotate value (front ++ back) = foldr Geometry.rotate (foldr Geometry.rotate value back) front
    rotateAppend []              back value = Refl
    rotateAppend (axis :: front) back value = cong (rotate axis) (rotateAppend front back value)

||| 写像が、どの軸のまわりに 90 度回すときも同変なら、軸を並べた列のとおりに続けて回すときも同変である
export
0 equivariantOfRotate :
  (Rotatable a, Rotatable b) => (f : a -> b) ->
  ((axis : Axis) -> (value : a) ->                      -- どの軸のまわりに 90 度回すときも、
    f (rotate axis value) = rotate axis (f value)) ->   -- 回してから写した結果と、写した結果を回したものが等しいなら、
  Equivariant (List Axis) f                             -- 軸を並べた列のとおりに続けて回すときも等しい
equivariantOfRotate f single []              value = Refl
equivariantOfRotate f single (axis :: axes) value =
  trans (single axis (foldr rotate value axes)) (cong (rotate axis) (equivariantOfRotate f single axes value))

------------------------------------------------------------
-- シール
------------------------------------------------------------

||| 座標が、指定した端にあること。端 0 にあるとは座標が 0 であることで、
||| 端 1 にあるとは、座標をキューブの中心で折り返すと 0 になることである
public export
IsAtEnd : {n : Nat} -> ZMod 2 -> Fin n -> Type
IsAtEnd FZ      coordinate = finToNat coordinate = 0
IsAtEnd (FS FZ) coordinate = finToNat (complement coordinate) = 0

||| ピースの中心の座標の組と面の組が、キューブの表面の場所を表すこと。
||| 面に垂直な軸の成分が、面がある側の端にある
public export
OnSurface : {n : Nat} -> (Coordinates n, Face) -> Type
OnSurface (coordinates, face) =
  let (axis, end) = faceIso.to face in IsAtEnd end (projection axis coordinates)

||| 表面の場所は、回しても表面の場所である
export
rotateKeepsOnSurface : {n : Nat} -> (axis : Axis) -> (place : (Coordinates n, Face)) ->
                       OnSurface place ->                 -- 表面の場所を
                       OnSurface (rotate axis place)      -- 回しても、表面の場所である
rotateKeepsOnSurface X (MkCoordinates x y z, U) onSurface = onSurface
rotateKeepsOnSurface X (MkCoordinates x y z, D) onSurface = rewrite complementInvolutive y in onSurface
rotateKeepsOnSurface X (MkCoordinates x y z, R) onSurface = onSurface
rotateKeepsOnSurface X (MkCoordinates x y z, L) onSurface = onSurface
rotateKeepsOnSurface X (MkCoordinates x y z, F) onSurface = onSurface
rotateKeepsOnSurface X (MkCoordinates x y z, B) onSurface = onSurface
rotateKeepsOnSurface Y (MkCoordinates x y z, U) onSurface = onSurface
rotateKeepsOnSurface Y (MkCoordinates x y z, D) onSurface = onSurface
rotateKeepsOnSurface Y (MkCoordinates x y z, R) onSurface = onSurface
rotateKeepsOnSurface Y (MkCoordinates x y z, L) onSurface = onSurface
rotateKeepsOnSurface Y (MkCoordinates x y z, F) onSurface = onSurface
rotateKeepsOnSurface Y (MkCoordinates x y z, B) onSurface = rewrite complementInvolutive z in onSurface
rotateKeepsOnSurface Z (MkCoordinates x y z, U) onSurface = onSurface
rotateKeepsOnSurface Z (MkCoordinates x y z, D) onSurface = onSurface
rotateKeepsOnSurface Z (MkCoordinates x y z, R) onSurface = onSurface
rotateKeepsOnSurface Z (MkCoordinates x y z, L) onSurface = rewrite complementInvolutive x in onSurface
rotateKeepsOnSurface Z (MkCoordinates x y z, F) onSurface = onSurface
rotateKeepsOnSurface Z (MkCoordinates x y z, B) onSurface = onSurface

||| シール。キューブの表面の場所、つまり、シールが付いているピースの中心の座標の組と、シールが向いている面の組である
public export
Sticker : Nat -> Type
Sticker n = (place : (Coordinates n, Face) ** OnSurface place)

namespace Sticker
  ||| シールが付いているピースの中心の座標の組
  public export
  (.coordinates) : {n : Nat} -> Sticker n -> Coordinates n
  (.coordinates) sticker = fst sticker.fst

  ||| シールが向いている面
  public export
  (.face) : {n : Nat} -> Sticker n -> Face
  (.face) sticker = snd sticker.fst

||| シールは、表面の場所を回して回す
public export
{n : Nat} -> Rotatable (Sticker n) where
  rotate axis (place ** onSurface) = (rotate axis place ** rotateKeepsOnSurface axis place onSurface)

||| 2 つの値が等しいことの証明は、どれも等しい
0 equalityIsUnique : (first, second : left = right) -> first = second
equalityIsUnique Refl Refl = Refl

||| 表面の場所が等しい 2 枚のシールは等しい
export
0 sameSticker : {n : Nat} -> (first, second : Sticker n) -> first.fst = second.fst -> first = second
sameSticker ((coordinates, U) ** onSurface) ((coordinates, U) ** other) Refl = cong (MkDPair (coordinates, U)) (equalityIsUnique onSurface other)
sameSticker ((coordinates, D) ** onSurface) ((coordinates, D) ** other) Refl = cong (MkDPair (coordinates, D)) (equalityIsUnique onSurface other)
sameSticker ((coordinates, R) ** onSurface) ((coordinates, R) ** other) Refl = cong (MkDPair (coordinates, R)) (equalityIsUnique onSurface other)
sameSticker ((coordinates, L) ** onSurface) ((coordinates, L) ** other) Refl = cong (MkDPair (coordinates, L)) (equalityIsUnique onSurface other)
sameSticker ((coordinates, F) ** onSurface) ((coordinates, F) ** other) Refl = cong (MkDPair (coordinates, F)) (equalityIsUnique onSurface other)
sameSticker ((coordinates, B) ** onSurface) ((coordinates, B) ** other) Refl = cong (MkDPair (coordinates, B)) (equalityIsUnique onSurface other)

------------------------------------------------------------
-- 層の回転
------------------------------------------------------------

||| 層。面と、その面から数えた深さの組で表す。深さは、面から何枚目の層かを表し、面そのものの層の深さは 0 である。
||| 深さは、キューブの 1 辺に並ぶピースの数を 2 で割った数より小さい。そのため、1 辺に並ぶピースの数が奇数のキューブの真ん中の層は、層として表せない
public export
record Layer (n : Nat) where
  constructor MkLayer
  face  : Face
  depth : Fin (divNatNZ n 2 ItIsSucc)

||| 2 で割った商に、その商と余りの和を足すと、元の数に等しい
0 halfDecomposition : (n : Nat) ->
  divNatNZ n 2 ItIsSucc + (divNatNZ n 2 ItIsSucc + modNatNZ n 2 ItIsSucc) = n
halfDecomposition n =
  trans (plusAssociative (divNatNZ n 2 ItIsSucc) (divNatNZ n 2 ItIsSucc) (modNatNZ n 2 ItIsSucc))
    (trans (cong (+ modNatNZ n 2 ItIsSucc) (sym doubleIsSum))
      (trans (plusCommutative (divNatNZ n 2 ItIsSucc * 2) (modNatNZ n 2 ItIsSucc))
        (sym (DivisionTheorem n 2 ItIsSucc ItIsSucc))))
  where
    ||| 商の 2 倍は、商と商の和に等しい
    doubleIsSum : divNatNZ n 2 ItIsSucc * 2 = divNatNZ n 2 ItIsSucc + divNatNZ n 2 ItIsSucc
    doubleIsSum =
      trans (multRightSuccPlus (divNatNZ n 2 ItIsSucc) 1)
        (cong (divNatNZ n 2 ItIsSucc +) (multOneRightNeutral (divNatNZ n 2 ItIsSucc)))

namespace Layer
  ||| 層を回す軸。層の面に垂直な軸である
  public export
  (.axis) : Layer n -> Axis
  (.axis) layer = fst (faceIso.to layer.face)

  ||| 層にあるピースの中心の座標の組の、層を回す軸の成分。
  ||| L、D、B の面の層では深さに等しく、R、U、F の面の層では、深さをキューブの中心で折り返した値に等しい
  public export
  (.coordinate) : {n : Nat} -> Layer n -> Fin n
  (.coordinate) layer = case snd (faceIso.to layer.face) of
    FZ   => depthCoordinate
    FS _ => complement depthCoordinate
    where
      ||| 深さを、座標の値に直したもの
      depthCoordinate : Fin n
      depthCoordinate =
        coerce (halfDecomposition n) (weakenN (divNatNZ n 2 ItIsSucc + modNatNZ n 2 ItIsSucc) layer.depth)

||| 層の回転。層を、回す回数だけ 90 度ずつ回す
public export
record LayerTurn (n : Nat) where
  constructor MkLayerTurn
  layer    : Layer n
  ||| 回す層の面の正面から見て、時計回りに 90 度回す回数。SiGN 記法と同じ数え方
  quarters : ZMod 4

namespace LayerTurn
  ||| quarterTurn を続ける回数。quarterTurn は R、U、F の面の正面から見て時計回りに回すので、L、D、B の面の層では、回す回数を 1→3、2→2、3→1、0→0 に数え直す
  public export
  (.count) : LayerTurn n -> Nat
  (.count) layerTurn = finToNat (case snd (faceIso.to layerTurn.layer.face) of FZ => inverse layerTurn.quarters; FS _ => layerTurn.quarters)

||| 中心が指定した座標の組にあるピースが、層に入っているか
public export
isInLayer : {n : Nat} -> Layer n -> Coordinates n -> Bool
isInLayer layer coordinates = projection layer.axis coordinates == layer.coordinate

||| 座標の組を軸のまわりに回しても、その軸の成分は変わらない
export
rotateKeepsProjection : {n : Nat} -> (axis : Axis) -> (coordinates : Coordinates n) ->
                        projection axis (rotate axis coordinates) = projection axis coordinates
rotateKeepsProjection X (MkCoordinates x y z) = Refl
rotateKeepsProjection Y (MkCoordinates x y z) = Refl
rotateKeepsProjection Z (MkCoordinates x y z) = Refl

||| 座標の組を同じ軸のまわりに 4 回回すと、元の座標の組に戻る
export
0 rotateFourTimes : {n : Nat} -> (axis : Axis) -> (coordinates : Coordinates n) ->
                    iterate 4 (rotate axis) coordinates = coordinates
rotateFourTimes X (MkCoordinates x y z) = rewrite complementInvolutive y in rewrite complementInvolutive z in Refl
rotateFourTimes Y (MkCoordinates x y z) = rewrite complementInvolutive x in rewrite complementInvolutive z in Refl
rotateFourTimes Z (MkCoordinates x y z) = rewrite complementInvolutive x in rewrite complementInvolutive y in Refl
