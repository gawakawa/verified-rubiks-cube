module VerifiedRubiksCube.Cube.Orbit

import public VerifiedRubiksCube.Algebra.Permutation
import public VerifiedRubiksCube.Cube.Geometry

%default total

------------------------------------------------------------
-- 位置と向きの組
------------------------------------------------------------

||| 位置と向きの組。その位置にあるピースが、その向きで差し込まれていることを表す
public export
record OrientedPosition (orbit : Type) (count : Nat) where
  constructor MkOrientedPosition
  position : orbit
  orientation : ZMod count

------------------------------------------------------------
-- 軌道
------------------------------------------------------------

||| 軌道。面を回して互いに移り合える位置の集まりを型で表し、1 つ 1 つの位置を値で表す。
||| 型の 1 つ目の引数はキューブの 1 辺に並ぶピースの数で、2 つ目の引数はピースの向きの数である。
||| ピースの向きの数は、ピースのシールの枚数に等しい。
||| 位置と向きの組の回し方は、回したときの向きの変わり方が位置によるので、軌道ごとに決める
public export
interface (Rotatable orbit, Rotatable (OrientedPosition orbit count)) => Orbit (0 n : Nat) (0 count : Nat) orbit | orbit where
  ||| 向きの数は 0 でない
  0 orientationCountIsNonZero : NonZero count
  ||| 位置を、その位置にあるピースの中心の座標の組に直したもの
  toCoordinates : orbit -> Coordinates n
  ||| 異なる位置は、異なる座標の組に直る
  0 toCoordinatesInjective : Injective toCoordinates
  ||| 位置を回してから座標の組に直した結果は、座標の組に直してから回したものに等しい
  0 toCoordinatesEquivariant : Equivariant (List Axis) toCoordinates
  ||| 位置と向きの組を、その位置にその向きで差し込んだピースの基準のシールに直したもの
  toSticker : OrientedPosition orbit count -> Sticker n
  ||| 異なる位置と向きの組は、異なるシールに直る
  0 toStickerInjective : Injective toSticker
  ||| 位置と向きの組を回してからシールに直した結果は、シールに直してから回したものに等しい
  0 toStickerEquivariant : Equivariant (List Axis) toSticker
  ||| 位置と向きの組を回したときの位置は、位置を回したものに等しい
  0 rotatePosition : (axis : Axis) -> (oriented : OrientedPosition orbit count) ->
                     (rotate axis oriented).position = rotate axis oriented.position

------------------------------------------------------------
-- 層の回転
------------------------------------------------------------

||| 向きがそろっていることを表す向き。向きの巡回群の 0 である
public export
zeroOrientation : Orbit n orientationCount orbit => ZMod orientationCount
zeroOrientation = zeroOf orientationCount (orientationCountIsNonZero {n} {orbit})
  where
    ||| 0 でない数を位数とする巡回群の 0
    zeroOf : (0 count : Nat) -> (0 _ : NonZero count) -> ZMod count
    zeroOf (S _) ItIsSucc = FZ

||| 層を 90 度回したあとに、指定した位置にあったピースがある位置と、そのピースの向きに加わる値の組。
||| 回す層にあるピースについては、位置と向き 0 の組を回した組である。回す層にないピースについては、位置は変わらず、向きに加わる値は 0 である
public export
turnOrientedPosition : {n : Nat} -> Orbit n orientationCount orbit => Layer n -> orbit -> OrientedPosition orbit orientationCount
turnOrientedPosition layer position =
  let start = MkOrientedPosition position (zeroOrientation {n} {orbit}) in
  if isInLayer layer (toCoordinates position) then rotate layer.axis start else start

||| 層を 90 度回したあとに、指定した位置にあったピースがある位置
public export
turnPosition : {n : Nat} -> Orbit n orientationCount orbit => Layer n -> orbit -> orbit
turnPosition layer position = (turnOrientedPosition layer position).position

||| 層を 90 度回したときに、位置の番号を移す写像。番号を位置に直し、その位置にあったピースが移る位置を求めて、番号に戻す
public export
turnNumber : {n : Nat} -> Orbit n orientationCount orbit => {auto numbering : Iso orbit (Fin k)} -> Layer n -> Fin k -> Fin k
turnNumber layer = over (isoSym numbering) (turnPosition layer)

||| 写像で動かない値は、写像を何回続けて使っても動かない
0 iterateFixed : (f : a -> a) -> (value : a) -> f value = value -> (k : Nat) -> iterate k f value = value
iterateFixed f value fixed Z     = Refl
iterateFixed f value fixed (S k) = trans (cong f (iterateFixed f value fixed k)) fixed

||| 回す層にあるピースの位置を回しても、回す層にある
0 rotateStaysInLayer : Orbit n orientationCount orbit => (layer : Layer n) -> (position : orbit) ->
                       isInLayer layer (toCoordinates position) = True ->                       -- ピースが回す層にあるなら、
                       isInLayer layer (toCoordinates (rotate layer.axis position)) = True       -- 位置を回しても回す層にある
rotateStaysInLayer layer position inside =
  trans (cong (isInLayer layer) (toCoordinatesEquivariant {n} [layer.axis] position))
    (trans (cong (\coordinate => coordinate == layer.coordinate) (rotateKeepsProjection layer.axis (toCoordinates position))) inside)

||| 回す層にあるピースは、層を 90 度回すと、位置を回した位置に移る
0 turnPositionInside : Orbit n orientationCount orbit => (layer : Layer n) -> (position : orbit) ->
                       isInLayer layer (toCoordinates position) = True ->   -- ピースが回す層にあるなら、
                       turnPosition layer position = rotate layer.axis position -- 層を回すと、位置を回した位置に移る
turnPositionInside layer position inside =
  rewrite inside in rotatePosition {n} layer.axis (MkOrientedPosition position (zeroOrientation {n} {orbit}))

||| 回す層にないピースは、層を 90 度回しても動かない
0 turnPositionOutside : Orbit n orientationCount orbit => (layer : Layer n) -> (position : orbit) ->
                        isInLayer layer (toCoordinates position) = False ->  -- ピースが回す層にないなら、
                        turnPosition layer position = position               -- 層を回しても動かない
turnPositionOutside layer position outside = rewrite outside in Refl

||| 回す層にあるピースは、位置を回すことを何回続けても、回す層にある
0 iterateRotateStaysInLayer : Orbit n orientationCount orbit => (layer : Layer n) -> (position : orbit) ->
                              isInLayer layer (toCoordinates position) = True -> (k : Nat) ->          -- ピースが回す層にあるなら、
                              isInLayer layer (toCoordinates (iterate k (rotate layer.axis) position)) = True -- 位置を続けて回しても回す層にある
iterateRotateStaysInLayer layer position inside Z     = inside
iterateRotateStaysInLayer layer position inside (S k) = rotateStaysInLayer layer _ (iterateRotateStaysInLayer layer position inside k)

||| 回す層にあるピースについては、層を 90 度回すことを続けることは、位置を回すことを同じ回数だけ続けることである
0 iterateTurnPositionInside : Orbit n orientationCount orbit => (layer : Layer n) -> (position : orbit) ->
                              isInLayer layer (toCoordinates position) = True -> (k : Nat) ->          -- ピースが回す層にあるなら、
                              iterate k (turnPosition layer) position = iterate k (rotate layer.axis) position -- 層を回すことを続けることは位置を回すことを続けることである
iterateTurnPositionInside layer position inside Z     = Refl
iterateTurnPositionInside layer position inside (S k) =
  trans (cong (turnPosition layer) (iterateTurnPositionInside layer position inside k))
    (turnPositionInside layer _ (iterateRotateStaysInLayer layer position inside k))

||| 位置を同じ軸のまわりに 4 回回すと、元の位置に戻る
0 rotatePositionFourTimes : Orbit n orientationCount orbit => (axis : Axis) -> (position : orbit) ->
                            iterate 4 (rotate axis) position = position
rotatePositionFourTimes axis position =
  injective @{toCoordinatesInjective {n}}
    (trans (toCoordinatesEquivariant {n} [axis, axis, axis, axis] position) (rotateFourTimes axis (toCoordinates position)))

||| 層を 90 度回すことを 4 回続けると、どのピースも元の位置に戻る
0 turnPositionFourTimes : Orbit n orientationCount orbit => (layer : Layer n) -> (position : orbit) ->
                          iterate 4 (turnPosition layer) position = position
turnPositionFourTimes layer place = byLayer layer (isInLayer layer (toCoordinates place)) Refl
  where
    ||| ピースが回す層にあるかどうかで場合を分けて示す
    byLayer : (layer : Layer n) -> (inside : Bool) -> isInLayer layer (toCoordinates {n} place) = inside ->
              iterate 4 (turnPosition layer) place = place
    byLayer layer True  inLayer  = trans (iterateTurnPositionInside layer place inLayer 4) (rotatePositionFourTimes layer.axis place)
    byLayer layer False outLayer = iterateFixed (turnPosition layer) place (turnPositionOutside layer place outLayer) 4

||| 層を 90 度回したときに位置の番号を移す写像を 4 回続けると、元の番号に戻る
0 turnNumberFourTimes : Orbit n orientationCount orbit => {auto numbering : Iso orbit (Fin k)} -> (layer : Layer n) -> (number : Fin k) ->
                        iterate 4 (turnNumber {numbering} layer) number = number
turnNumberFourTimes layer number =
  trans (iterateOver (isoSym numbering) (turnPosition layer) 4 number)
    (trans (cong numbering.to (turnPositionFourTimes layer (numbering.from number))) (numbering.toFrom number))

||| 層を 90 度回したときに、位置の番号を移す写像は単射である。
||| 写像を 4 回続けると元の番号に戻るので、写像を 3 回続けた写像が、写像の左逆写像になる
0 turnNumberInjective : Orbit n orientationCount orbit => {auto numbering : Iso orbit (Fin k)} -> (layer : Layer n) -> Injective (turnNumber {numbering} layer)
turnNumberInjective layer =
  Retract.toInjective (MkRetract (turnNumber {numbering} layer) (iterate 3 (turnNumber {numbering} layer)) (turnNumberFourTimes layer))

||| solved から層を 90 度回したときの、ピースの位置の置換。番号順のそれぞれのピースが移る位置の番号を並べる
public export
turnPositions : {n : Nat} -> Orbit n orientationCount orbit => {k : Nat} -> {auto numbering : Iso orbit (Fin k)} -> Layer n -> Permutation k
turnPositions layer =
  MkPermutation (tabulate (turnNumber {numbering} layer))
    (imagesAreInjective (turnNumber {numbering} layer) (turnNumberInjective layer) (tabulate (turnNumber {numbering} layer)) (\i => indexTabulate (turnNumber {numbering} layer) i))

||| solved から層を 90 度回したときに、番号順のそれぞれの位置にあったピースの向きに加わる値
public export
turnOrientations : {n : Nat} -> Orbit n orientationCount orbit => {k : Nat} -> {auto numbering : Iso orbit (Fin k)} -> Layer n ->
                   Vect k (ZMod orientationCount)
turnOrientations layer = tabulate (\i => (turnOrientedPosition layer (numbering.from i)).orientation)

------------------------------------------------------------
-- 3×3×3 の座標
------------------------------------------------------------

||| キューブの 1 辺に並ぶピースの数
public export
pieceCountPerEdge : Nat
pieceCountPerEdge = 3

||| 端の座標。端 0 は座標 0 で、端 1 は座標 2 である
public export
endCoordinate : ZMod 2 -> Fin Orbit.pieceCountPerEdge
endCoordinate FZ      = 0
endCoordinate (FS FZ) = 2

||| 1 辺の真ん中の座標
public export
middleCoordinate : Fin Orbit.pieceCountPerEdge
middleCoordinate = 1

||| 反対の端の座標は、端の座標をキューブの中心で折り返したものである
0 endCoordinateComplement : (end : ZMod 2) -> endCoordinate (complement end) = complement (endCoordinate end)
endCoordinateComplement FZ      = Refl
endCoordinateComplement (FS FZ) = Refl

||| 異なる端は、異なる座標に直る
0 endCoordinateInjective : (first, second : ZMod 2) -> endCoordinate first = endCoordinate second -> first = second
endCoordinateInjective FZ      FZ      _    = Refl
endCoordinateInjective (FS FZ) (FS FZ) _    = Refl
endCoordinateInjective FZ      (FS FZ) same = absurd same
endCoordinateInjective (FS FZ) FZ      same = absurd same

||| 端の座標は、真ん中の座標でない
0 endDiffersFromMiddle : (end : ZMod 2) -> Not (endCoordinate end = Orbit.middleCoordinate)
endDiffersFromMiddle FZ      same = absurd same
endDiffersFromMiddle (FS FZ) same = absurd same

||| 2 つの面が等しければ、面に垂直な軸も等しい
0 sameFaceAxis : (first, second : (Axis, ZMod 2)) -> Geometry.faceIso.from first = Geometry.faceIso.from second -> fst first = fst second
sameFaceAxis first second same =
  cong fst (trans (sym (faceIso.toFrom first)) (trans (cong faceIso.to same) (faceIso.toFrom second)))

------------------------------------------------------------
-- コーナーピースの位置
------------------------------------------------------------

||| コーナーピースの位置。キューブの角を、軸 X、Y、Z の端の組で表す
public export
record CornerOrbit where
  constructor MkCornerOrbit
  ends : (ZMod 2, ZMod 2, ZMod 2)

||| DBL の位置
public export
DBL : CornerOrbit
DBL = MkCornerOrbit (0, 0, 0)

||| DLF の位置
public export
DLF : CornerOrbit
DLF = MkCornerOrbit (0, 0, 1)

||| ULB の位置
public export
ULB : CornerOrbit
ULB = MkCornerOrbit (0, 1, 0)

||| UFL の位置
public export
UFL : CornerOrbit
UFL = MkCornerOrbit (0, 1, 1)

||| DRB の位置
public export
DRB : CornerOrbit
DRB = MkCornerOrbit (1, 0, 0)

||| DFR の位置
public export
DFR : CornerOrbit
DFR = MkCornerOrbit (1, 0, 1)

||| UBR の位置
public export
UBR : CornerOrbit
UBR = MkCornerOrbit (1, 1, 0)

||| URF の位置
public export
URF : CornerOrbit
URF = MkCornerOrbit (1, 1, 1)

||| コーナーピースの位置は、端の組を座標の組と同じ規則で回す
public export
Rotatable CornerOrbit where
  rotate X (MkCornerOrbit (x, y, z)) = MkCornerOrbit (x, z, complement y)
  rotate Y (MkCornerOrbit (x, y, z)) = MkCornerOrbit (complement z, y, x)
  rotate Z (MkCornerOrbit (x, y, z)) = MkCornerOrbit (y, complement x, z)

||| コーナーピースの位置と番号の同型。番号は端の組を辞書式に並べた順で、軸 X の端 × 4 + 軸 Y の端 × 2 + 軸 Z の端である
public export
%hint
cornerOrbitIso : Iso CornerOrbit (Fin 8)
cornerOrbitIso = isoTrans endsIso (isoTrans (pairCong isoRefl finPairTimes) finPairTimes)
  where
    ||| コーナーピースの位置と、端の組の同型
    endsIso : Iso CornerOrbit (ZMod 2, ZMod 2, ZMod 2)
    endsIso = MkIso (.ends) MkCornerOrbit (\(MkCornerOrbit _) => Refl) (\_ => Refl)

||| 角の端の和。端の和が 0 の角と 1 の角では、頂点の外側から見て、3 つの面が逆の向きに並ぶ
public export
cornerEndSum : CornerOrbit -> ZMod 2
cornerEndSum (MkCornerOrbit (x, y, z)) = add x (add y z)

||| 角が、指定した軸のどちらの端の側にあるか
export
cornerEnd : CornerOrbit -> Axis -> ZMod 2
cornerEnd (MkCornerOrbit (x, _, _)) X = x
cornerEnd (MkCornerOrbit (_, y, _)) Y = y
cornerEnd (MkCornerOrbit (_, _, z)) Z = z

||| コーナーピースを軸のまわりに 90 度回したときに、向きに加わる値。回す軸と、回す前の位置の端の和で決まる
public export
cornerOrientationIncrement : Axis -> ZMod 2 -> ZMod 3
cornerOrientationIncrement X FZ      = 2
cornerOrientationIncrement X (FS FZ) = 1
cornerOrientationIncrement Y _       = 0
cornerOrientationIncrement Z FZ      = 1
cornerOrientationIncrement Z (FS FZ) = 2

||| コーナーピースの位置と向きの組は、位置を回し、回す軸と回す前の位置で決まる値を向きに足して回す
public export
Rotatable (OrientedPosition CornerOrbit 3) where
  rotate axis (MkOrientedPosition corner orientation) =
    MkOrientedPosition (rotate axis corner) (add orientation (cornerOrientationIncrement axis (cornerEndSum corner)))

||| 角の中心の座標の組
public export
cornerCoordinates : CornerOrbit -> Coordinates Orbit.pieceCountPerEdge
cornerCoordinates (MkCornerOrbit (x, y, z)) = MkCoordinates (endCoordinate x) (endCoordinate y) (endCoordinate z)

||| コーナーピースの基準のシールが向いている面の軸。基準のシールは、文字が U か D のシールである。
||| 向き 0 では軸 Y で、向きが 1 増えるごとに、頂点の外側から見て時計回りに 120 度回した面の軸に移る。
||| 端の和が 1 の角（URF など）では Y、X、Z の順に、端の和が 0 の角（DFR など）では Y、Z、X の順に移る
export
cornerStickerAxis : ZMod 2 -> ZMod 3 -> Axis
cornerStickerAxis FZ      FZ           = Y
cornerStickerAxis FZ      (FS FZ)      = Z
cornerStickerAxis FZ      (FS (FS FZ)) = X
cornerStickerAxis (FS FZ) FZ           = Y
cornerStickerAxis (FS FZ) (FS FZ)      = X
cornerStickerAxis (FS FZ) (FS (FS FZ)) = Z

||| 指定した位置に指定した向きで差し込んだコーナーピースの、基準のシールが向いている面
export
cornerFace : CornerOrbit -> ZMod 3 -> Face
cornerFace corner orientation =
  let axis = cornerStickerAxis (cornerEndSum corner) orientation in faceIso.from (axis, cornerEnd corner axis)

||| コーナーピースの基準のシールは、キューブの表面にある
export
cornerOnSurface : (corner : CornerOrbit) -> (orientation : ZMod 3) -> OnSurface (cornerCoordinates corner, cornerFace corner orientation)
cornerOnSurface (MkCornerOrbit (FZ, FZ, FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FZ, FZ, FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FZ, FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FZ, FS FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FZ, FZ, FS FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FZ, FS FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FS FZ, FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FZ, FS FZ, FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FS FZ, FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FS FZ, FS FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FZ, FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FZ, FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FZ, FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FZ, FS FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FS FZ, FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS (FS FZ)) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) FZ = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS FZ) = Refl
cornerOnSurface (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS (FS FZ)) = Refl

||| 位置と向きの組を、その位置にその向きで差し込んだコーナーピースの基準のシールに直したもの
export
cornerSticker : OrientedPosition CornerOrbit 3 -> Sticker Orbit.pieceCountPerEdge
cornerSticker (MkOrientedPosition corner orientation) =
  ((cornerCoordinates corner, cornerFace corner orientation) ** cornerOnSurface corner orientation)

||| 異なる角は、異なる座標の組に直る
0 cornerCoordinatesInjective : (first, second : CornerOrbit) -> cornerCoordinates first = cornerCoordinates second -> first = second
cornerCoordinatesInjective (MkCornerOrbit (x, y, z)) (MkCornerOrbit (x', y', z')) same =
  cong MkCornerOrbit
    (cong2 MkPair (endCoordinateInjective x x' (cong (.x) same))
      (cong2 MkPair (endCoordinateInjective y y' (cong (.y) same)) (endCoordinateInjective z z' (cong (.z) same))))

||| 角を回してから座標の組に直した結果は、座標の組に直してから回したものに等しい
0 cornerCoordinatesRotate : (axis : Axis) -> (corner : CornerOrbit) -> cornerCoordinates (rotate axis corner) = rotate axis (cornerCoordinates corner)
cornerCoordinatesRotate X (MkCornerOrbit (x, y, z)) = cong (MkCoordinates (endCoordinate x) (endCoordinate z)) (endCoordinateComplement y)
cornerCoordinatesRotate Y (MkCornerOrbit (x, y, z)) = cong (\first => MkCoordinates first (endCoordinate y) (endCoordinate x)) (endCoordinateComplement z)
cornerCoordinatesRotate Z (MkCornerOrbit (x, y, z)) = cong (\second => MkCoordinates (endCoordinate y) second (endCoordinate z)) (endCoordinateComplement x)

||| 同じ角で、基準のシールが向いている面の軸が等しければ、向きも等しい
0 cornerStickerAxisInjective : (sum : ZMod 2) -> (first, second : ZMod 3) -> cornerStickerAxis sum first = cornerStickerAxis sum second -> first = second
cornerStickerAxisInjective FZ      FZ           FZ           _    = Refl
cornerStickerAxisInjective FZ      FZ           (FS FZ)      same = absurd (cong axisIso.to same)
cornerStickerAxisInjective FZ      FZ           (FS (FS FZ)) same = absurd (cong axisIso.to same)
cornerStickerAxisInjective FZ      (FS FZ)      FZ           same = absurd (cong axisIso.to same)
cornerStickerAxisInjective FZ      (FS FZ)      (FS FZ)      _    = Refl
cornerStickerAxisInjective FZ      (FS FZ)      (FS (FS FZ)) same = absurd (cong axisIso.to same)
cornerStickerAxisInjective FZ      (FS (FS FZ)) FZ           same = absurd (cong axisIso.to same)
cornerStickerAxisInjective FZ      (FS (FS FZ)) (FS FZ)      same = absurd (cong axisIso.to same)
cornerStickerAxisInjective FZ      (FS (FS FZ)) (FS (FS FZ)) _    = Refl
cornerStickerAxisInjective (FS FZ) FZ           FZ           _    = Refl
cornerStickerAxisInjective (FS FZ) FZ           (FS FZ)      same = absurd (cong axisIso.to same)
cornerStickerAxisInjective (FS FZ) FZ           (FS (FS FZ)) same = absurd (cong axisIso.to same)
cornerStickerAxisInjective (FS FZ) (FS FZ)      FZ           same = absurd (cong axisIso.to same)
cornerStickerAxisInjective (FS FZ) (FS FZ)      (FS FZ)      _    = Refl
cornerStickerAxisInjective (FS FZ) (FS FZ)      (FS (FS FZ)) same = absurd (cong axisIso.to same)
cornerStickerAxisInjective (FS FZ) (FS (FS FZ)) FZ           same = absurd (cong axisIso.to same)
cornerStickerAxisInjective (FS FZ) (FS (FS FZ)) (FS FZ)      same = absurd (cong axisIso.to same)
cornerStickerAxisInjective (FS FZ) (FS (FS FZ)) (FS (FS FZ)) _    = Refl

||| 異なる位置と向きの組は、異なるシールに直る
0 cornerStickerInjective : (first, second : OrientedPosition CornerOrbit 3) -> cornerSticker first = cornerSticker second -> first = second
cornerStickerInjective (MkOrientedPosition corner orientation) (MkOrientedPosition corner' orientation') same
  with (cornerCoordinatesInjective corner corner' (cong (.coordinates) same))
  cornerStickerInjective (MkOrientedPosition corner orientation) (MkOrientedPosition corner orientation') same | Refl =
    cong (MkOrientedPosition corner)
      (cornerStickerAxisInjective (cornerEndSum corner) orientation orientation'
        (sameFaceAxis (cornerStickerAxis (cornerEndSum corner) orientation, cornerEnd corner (cornerStickerAxis (cornerEndSum corner) orientation))
                      (cornerStickerAxis (cornerEndSum corner) orientation', cornerEnd corner (cornerStickerAxis (cornerEndSum corner) orientation'))
                      (cong (.face) same)))

||| 位置と向きの組を回してからシールに直した結果は、シールに直してから回したものに等しい
0 cornerStickerRotates : (axis : Axis) -> (oriented : OrientedPosition CornerOrbit 3) -> cornerSticker (rotate axis oriented) = rotate axis (cornerSticker oriented)
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates X (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Y (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FZ, FS FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FZ)) (FS (FS FZ))) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
cornerStickerRotates Z (MkOrientedPosition (MkCornerOrbit (FS FZ, FS FZ, FS FZ)) (FS (FS FZ))) = sameSticker _ _ Refl

||| コーナーピースの位置の軌道
public export
Orbit Orbit.pieceCountPerEdge 3 CornerOrbit where
  orientationCountIsNonZero = ItIsSucc
  toCoordinates = cornerCoordinates
  toCoordinatesInjective = MkInjective (cornerCoordinatesInjective _ _)
  toCoordinatesEquivariant = equivariantOfRotate cornerCoordinates cornerCoordinatesRotate
  toSticker = cornerSticker
  toStickerInjective = MkInjective (cornerStickerInjective _ _)
  toStickerEquivariant = equivariantOfRotate cornerSticker cornerStickerRotates
  rotatePosition axis (MkOrientedPosition corner orientation) = Refl

------------------------------------------------------------
-- エッジピースの位置
------------------------------------------------------------

||| エッジピースの位置。キューブの辺を、辺に平行な軸と、ほかの 2 つの軸の端の組で表す。
||| 端の組の 1 つ目は、辺に平行な軸から巡回の順で 1 つ先の軸の端で、2 つ目は 2 つ先の軸の端である
public export
record EdgeOrbit where
  constructor MkEdgeOrbit
  axis : Axis
  ends : (ZMod 2, ZMod 2)

||| DB の位置
public export
DB : EdgeOrbit
DB = MkEdgeOrbit X (0, 0)

||| DF の位置
public export
DF : EdgeOrbit
DF = MkEdgeOrbit X (0, 1)

||| UB の位置
public export
UB : EdgeOrbit
UB = MkEdgeOrbit X (1, 0)

||| UF の位置
public export
UF : EdgeOrbit
UF = MkEdgeOrbit X (1, 1)

||| BL の位置
public export
BL : EdgeOrbit
BL = MkEdgeOrbit Y (0, 0)

||| BR の位置
public export
BR : EdgeOrbit
BR = MkEdgeOrbit Y (0, 1)

||| FL の位置
public export
FL : EdgeOrbit
FL = MkEdgeOrbit Y (1, 0)

||| FR の位置
public export
FR : EdgeOrbit
FR = MkEdgeOrbit Y (1, 1)

||| DL の位置
public export
DL : EdgeOrbit
DL = MkEdgeOrbit Z (0, 0)

||| UL の位置
public export
UL : EdgeOrbit
UL = MkEdgeOrbit Z (0, 1)

||| DR の位置
public export
DR : EdgeOrbit
DR = MkEdgeOrbit Z (1, 0)

||| UR の位置
public export
UR : EdgeOrbit
UR = MkEdgeOrbit Z (1, 1)

||| エッジピースの位置は、辺の中点の座標の組と同じ規則で回す
public export
Rotatable EdgeOrbit where
  rotate X (MkEdgeOrbit X (first, second)) = MkEdgeOrbit X (second, complement first)
  rotate X (MkEdgeOrbit Y (first, second)) = MkEdgeOrbit Z (second, first)
  rotate X (MkEdgeOrbit Z (first, second)) = MkEdgeOrbit Y (complement second, first)
  rotate Y (MkEdgeOrbit X (first, second)) = MkEdgeOrbit Z (complement second, first)
  rotate Y (MkEdgeOrbit Y (first, second)) = MkEdgeOrbit Y (second, complement first)
  rotate Y (MkEdgeOrbit Z (first, second)) = MkEdgeOrbit X (second, first)
  rotate Z (MkEdgeOrbit X (first, second)) = MkEdgeOrbit Y (second, first)
  rotate Z (MkEdgeOrbit Y (first, second)) = MkEdgeOrbit X (complement second, first)
  rotate Z (MkEdgeOrbit Z (first, second)) = MkEdgeOrbit Z (second, complement first)

||| エッジピースの位置と番号の同型。番号は軸と端の組を辞書式に並べた順で、軸の番号 × 4 + 1 つ目の端 × 2 + 2 つ目の端である
public export
%hint
edgeOrbitIso : Iso EdgeOrbit (Fin 12)
edgeOrbitIso = isoTrans axisEndsIso (isoTrans (pairCong axisIso finPairTimes) finPairTimes)
  where
    ||| エッジピースの位置と、軸と端の組の組の同型
    axisEndsIso : Iso EdgeOrbit (Axis, ZMod 2, ZMod 2)
    axisEndsIso = MkIso (\(MkEdgeOrbit axis ends) => (axis, ends)) (uncurry MkEdgeOrbit) (\(MkEdgeOrbit _ _) => Refl) (\(_, _) => Refl)

||| エッジピースを軸のまわりに 90 度回したときに、向きに加わる値。
||| 軸 Z のまわりに回すときはどの辺でも 1 で、軸 X か軸 Y のまわりに回すときは、回す軸に平行な辺だけが 1 である
public export
edgeOrientationIncrement : Axis -> EdgeOrbit -> ZMod 2
edgeOrientationIncrement X (MkEdgeOrbit X _) = 1
edgeOrientationIncrement X (MkEdgeOrbit Y _) = 0
edgeOrientationIncrement X (MkEdgeOrbit Z _) = 0
edgeOrientationIncrement Y (MkEdgeOrbit X _) = 0
edgeOrientationIncrement Y (MkEdgeOrbit Y _) = 1
edgeOrientationIncrement Y (MkEdgeOrbit Z _) = 0
edgeOrientationIncrement Z _                 = 1

||| エッジピースの位置と向きの組は、位置を回し、回す軸と回す前の位置で決まる値を向きに足して回す
public export
Rotatable (OrientedPosition EdgeOrbit 2) where
  rotate axis (MkOrientedPosition edge orientation) =
    MkOrientedPosition (rotate axis edge) (add orientation (edgeOrientationIncrement axis edge))

||| 辺の中点の座標の組。辺に平行な軸の成分は真ん中の座標で、ほかの 2 つの軸の成分は端の座標である
public export
edgeCoordinates : EdgeOrbit -> Coordinates Orbit.pieceCountPerEdge
edgeCoordinates (MkEdgeOrbit X (first, second)) = MkCoordinates middleCoordinate (endCoordinate first) (endCoordinate second)
edgeCoordinates (MkEdgeOrbit Y (first, second)) = MkCoordinates (endCoordinate second) middleCoordinate (endCoordinate first)
edgeCoordinates (MkEdgeOrbit Z (first, second)) = MkCoordinates (endCoordinate first) (endCoordinate second) middleCoordinate

||| 指定した位置に指定した向きで差し込んだエッジピースの、基準のシールが向いている面。
||| 基準のシールは、文字が U か D のシールで、そのようなシールがなければ文字が F か B のシールである。
||| 向き 0 では、その位置にある U か D の面を、そのような面がなければ F か B の面を向き、向き 1 では、その位置にあるもう 1 つの面を向く
export
edgeFace : EdgeOrbit -> ZMod 2 -> Face
edgeFace (MkEdgeOrbit X (first, second)) FZ      = faceIso.from (Y, first)
edgeFace (MkEdgeOrbit X (first, second)) (FS FZ) = faceIso.from (Z, second)
edgeFace (MkEdgeOrbit Y (first, second)) FZ      = faceIso.from (Z, first)
edgeFace (MkEdgeOrbit Y (first, second)) (FS FZ) = faceIso.from (X, second)
edgeFace (MkEdgeOrbit Z (first, second)) FZ      = faceIso.from (Y, second)
edgeFace (MkEdgeOrbit Z (first, second)) (FS FZ) = faceIso.from (X, first)

||| エッジピースの基準のシールは、キューブの表面にある
export
edgeOnSurface : (edge : EdgeOrbit) -> (orientation : ZMod 2) -> OnSurface (edgeCoordinates edge, edgeFace edge orientation)
edgeOnSurface (MkEdgeOrbit X (FZ, FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit X (FZ, FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit X (FZ, FS FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit X (FZ, FS FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit X (FS FZ, FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit X (FS FZ, FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit X (FS FZ, FS FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit X (FS FZ, FS FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Y (FZ, FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Y (FZ, FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Y (FZ, FS FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Y (FZ, FS FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Y (FS FZ, FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Y (FS FZ, FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Y (FS FZ, FS FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Y (FS FZ, FS FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Z (FZ, FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Z (FZ, FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Z (FZ, FS FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Z (FZ, FS FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Z (FS FZ, FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Z (FS FZ, FZ)) (FS FZ) = Refl
edgeOnSurface (MkEdgeOrbit Z (FS FZ, FS FZ)) FZ = Refl
edgeOnSurface (MkEdgeOrbit Z (FS FZ, FS FZ)) (FS FZ) = Refl

||| 位置と向きの組を、その位置にその向きで差し込んだエッジピースの基準のシールに直したもの
export
edgeSticker : OrientedPosition EdgeOrbit 2 -> Sticker Orbit.pieceCountPerEdge
edgeSticker (MkOrientedPosition edge orientation) =
  ((edgeCoordinates edge, edgeFace edge orientation) ** edgeOnSurface edge orientation)

||| 異なる辺は、異なる座標の組に直る
0 edgeCoordinatesInjective : (first, second : EdgeOrbit) -> edgeCoordinates first = edgeCoordinates second -> first = second
edgeCoordinatesInjective (MkEdgeOrbit X (a, b)) (MkEdgeOrbit X (c, d)) same =
  cong (MkEdgeOrbit X) (cong2 MkPair (endCoordinateInjective a c (cong (.y) same)) (endCoordinateInjective b d (cong (.z) same)))
edgeCoordinatesInjective (MkEdgeOrbit Y (a, b)) (MkEdgeOrbit Y (c, d)) same =
  cong (MkEdgeOrbit Y) (cong2 MkPair (endCoordinateInjective a c (cong (.z) same)) (endCoordinateInjective b d (cong (.x) same)))
edgeCoordinatesInjective (MkEdgeOrbit Z (a, b)) (MkEdgeOrbit Z (c, d)) same =
  cong (MkEdgeOrbit Z) (cong2 MkPair (endCoordinateInjective a c (cong (.x) same)) (endCoordinateInjective b d (cong (.y) same)))
edgeCoordinatesInjective (MkEdgeOrbit X (a, b)) (MkEdgeOrbit Y (c, d)) same = void (endDiffersFromMiddle d (sym (cong (.x) same)))
edgeCoordinatesInjective (MkEdgeOrbit X (a, b)) (MkEdgeOrbit Z (c, d)) same = void (endDiffersFromMiddle c (sym (cong (.x) same)))
edgeCoordinatesInjective (MkEdgeOrbit Y (a, b)) (MkEdgeOrbit X (c, d)) same = void (endDiffersFromMiddle b (cong (.x) same))
edgeCoordinatesInjective (MkEdgeOrbit Y (a, b)) (MkEdgeOrbit Z (c, d)) same = void (endDiffersFromMiddle d (sym (cong (.y) same)))
edgeCoordinatesInjective (MkEdgeOrbit Z (a, b)) (MkEdgeOrbit X (c, d)) same = void (endDiffersFromMiddle a (cong (.x) same))
edgeCoordinatesInjective (MkEdgeOrbit Z (a, b)) (MkEdgeOrbit Y (c, d)) same = void (endDiffersFromMiddle b (cong (.y) same))

||| 辺を回してから座標の組に直した結果は、座標の組に直してから回したものに等しい
0 edgeCoordinatesRotate : (axis : Axis) -> (edge : EdgeOrbit) -> edgeCoordinates (rotate axis edge) = rotate axis (edgeCoordinates edge)
edgeCoordinatesRotate X (MkEdgeOrbit X (a, b)) = cong (MkCoordinates middleCoordinate (endCoordinate b)) (endCoordinateComplement a)
edgeCoordinatesRotate X (MkEdgeOrbit Y (a, b)) = Refl
edgeCoordinatesRotate X (MkEdgeOrbit Z (a, b)) = cong (MkCoordinates (endCoordinate a) middleCoordinate) (endCoordinateComplement b)
edgeCoordinatesRotate Y (MkEdgeOrbit X (a, b)) = cong (\first => MkCoordinates first (endCoordinate a) middleCoordinate) (endCoordinateComplement b)
edgeCoordinatesRotate Y (MkEdgeOrbit Y (a, b)) = cong (\first => MkCoordinates first middleCoordinate (endCoordinate b)) (endCoordinateComplement a)
edgeCoordinatesRotate Y (MkEdgeOrbit Z (a, b)) = Refl
edgeCoordinatesRotate Z (MkEdgeOrbit X (a, b)) = Refl
edgeCoordinatesRotate Z (MkEdgeOrbit Y (a, b)) = cong (\second => MkCoordinates middleCoordinate second (endCoordinate a)) (endCoordinateComplement b)
edgeCoordinatesRotate Z (MkEdgeOrbit Z (a, b)) = cong (\second => MkCoordinates (endCoordinate b) second middleCoordinate) (endCoordinateComplement a)

||| 同じ辺で、基準のシールが向いている面が等しければ、向きも等しい
0 edgeFaceInjective : (edge : EdgeOrbit) -> (first, second : ZMod 2) -> edgeFace edge first = edgeFace edge second -> first = second
edgeFaceInjective (MkEdgeOrbit X (a, b)) FZ      FZ      _    = Refl
edgeFaceInjective (MkEdgeOrbit X (a, b)) FZ      (FS FZ) same = absurd (cong axisIso.to (sameFaceAxis (Y, a) (Z, b) same))
edgeFaceInjective (MkEdgeOrbit X (a, b)) (FS FZ) FZ      same = absurd (cong axisIso.to (sameFaceAxis (Z, b) (Y, a) same))
edgeFaceInjective (MkEdgeOrbit X (a, b)) (FS FZ) (FS FZ) _    = Refl
edgeFaceInjective (MkEdgeOrbit Y (a, b)) FZ      FZ      _    = Refl
edgeFaceInjective (MkEdgeOrbit Y (a, b)) FZ      (FS FZ) same = absurd (cong axisIso.to (sameFaceAxis (Z, a) (X, b) same))
edgeFaceInjective (MkEdgeOrbit Y (a, b)) (FS FZ) FZ      same = absurd (cong axisIso.to (sameFaceAxis (X, b) (Z, a) same))
edgeFaceInjective (MkEdgeOrbit Y (a, b)) (FS FZ) (FS FZ) _    = Refl
edgeFaceInjective (MkEdgeOrbit Z (a, b)) FZ      FZ      _    = Refl
edgeFaceInjective (MkEdgeOrbit Z (a, b)) FZ      (FS FZ) same = absurd (cong axisIso.to (sameFaceAxis (Y, b) (X, a) same))
edgeFaceInjective (MkEdgeOrbit Z (a, b)) (FS FZ) FZ      same = absurd (cong axisIso.to (sameFaceAxis (X, a) (Y, b) same))
edgeFaceInjective (MkEdgeOrbit Z (a, b)) (FS FZ) (FS FZ) _    = Refl

||| 異なる位置と向きの組は、異なるシールに直る
0 edgeStickerInjective : (first, second : OrientedPosition EdgeOrbit 2) -> edgeSticker first = edgeSticker second -> first = second
edgeStickerInjective (MkOrientedPosition edge orientation) (MkOrientedPosition edge' orientation') same
  with (edgeCoordinatesInjective edge edge' (cong (.coordinates) same))
  edgeStickerInjective (MkOrientedPosition edge orientation) (MkOrientedPosition edge orientation') same | Refl =
    cong (MkOrientedPosition edge) (edgeFaceInjective edge orientation orientation' (cong (.face) same))

||| 位置と向きの組を回してからシールに直した結果は、シールに直してから回したものに等しい
0 edgeStickerRotates : (axis : Axis) -> (oriented : OrientedPosition EdgeOrbit 2) -> edgeSticker (rotate axis oriented) = rotate axis (edgeSticker oriented)
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates X (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Y (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit X (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Y (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FZ)) (FS FZ)) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FS FZ)) FZ) = sameSticker _ _ Refl
edgeStickerRotates Z (MkOrientedPosition (MkEdgeOrbit Z (FS FZ, FS FZ)) (FS FZ)) = sameSticker _ _ Refl

||| エッジピースの位置の軌道
public export
Orbit Orbit.pieceCountPerEdge 2 EdgeOrbit where
  orientationCountIsNonZero = ItIsSucc
  toCoordinates = edgeCoordinates
  toCoordinatesInjective = MkInjective (edgeCoordinatesInjective _ _)
  toCoordinatesEquivariant = equivariantOfRotate edgeCoordinates edgeCoordinatesRotate
  toSticker = edgeSticker
  toStickerInjective = MkInjective (edgeStickerInjective _ _)
  toStickerEquivariant = equivariantOfRotate edgeSticker edgeStickerRotates
  rotatePosition axis (MkOrientedPosition edge orientation) = Refl
