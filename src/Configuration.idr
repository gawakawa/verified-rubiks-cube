||| ルービックキューブのピースの配置と、面を回す操作。
|||
||| 色は、完成形でその色がある面の名前で表す。実物では次の色に当たる。
|||   U 黄、D 白、F 緑、B 青、R 橙、L 赤
module Configuration

import public Data.Vect

%default total

||| 6 つの面
public export
data Face = U | D | R | L | F | B

public export
Eq Face where
  U    == U    = True
  D  == D  = True
  R == R = True
  L  == L  = True
  F == F = True
  B  == B  = True
  _     == _     = False

||| 1 つ目の面を時計回りに 90 度回したとき、2 つ目の面にあるシールが移る先の面。
||| 時計回りは、回す面を外から見た向き
public export
rotate : Face -> Face -> Face
rotate R F = U
rotate R U    = B
rotate R B  = D
rotate R D  = F
rotate L  F = D
rotate L  D  = B
rotate L  B  = U
rotate L  U    = F
rotate U    F = L
rotate U    L  = B
rotate U    B  = R
rotate U    R = F
rotate D  F = R
rotate D  R = B
rotate D  B  = L
rotate D  L  = F
rotate F U    = R
rotate F R = D
rotate F D  = L
rotate F L  = U
rotate B  U    = L
rotate B  L  = D
rotate B  D  = R
rotate B  R = U
rotate _     face  = face

||| 回す量。時計回りに 90 度、180 度、反時計回りに 90 度
public export
data Amount = Clockwise | HalfTurn | Counterclockwise

||| 1 回の操作。どの面をどれだけ回すか
public export
Move : Type
Move = (Face, Amount)

||| エッジピースの状態。2 枚のシールが今ある面を、決まった順に並べて表す
public export
EdgeState : Type
EdgeState = (Face, Face)

||| コーナーピースの状態。3 枚のシールが今ある面を、決まった順に並べて表す
public export
CornerState : Type
CornerState = (Face, Face, Face)

||| face を時計回りに 90 度回した後の、エッジピースの状態。face にないピースは動かない
public export
rotateEdge : (face : Face) -> EdgeState -> EdgeState
rotateEdge face (a, b) =
  if face == a || face == b then (rotate face a, rotate face b) else (a, b)

||| face を時計回りに 90 度回した後の、コーナーピースの状態。face にないピースは動かない
public export
rotateCorner : (face : Face) -> CornerState -> CornerState
rotateCorner face (a, b, c) =
  if face == a || face == b || face == c then (rotate face a, rotate face b, rotate face c) else (a, b, c)

||| 時計回りに 90 度回す関数 quarter を、180 度なら 2 回、反時計回りに 90 度なら 3 回使う
public export
turnBy : (quarter : Face -> state -> state) -> Move -> state -> state
turnBy quarter (face, Clockwise)        state = quarter face state
turnBy quarter (face, HalfTurn)         state = quarter face (quarter face state)
turnBy quarter (face, Counterclockwise) state = quarter face (quarter face (quarter face state))

||| 手順のとおりに回した後の、エッジピースの状態
public export
runEdge : List Move -> EdgeState -> EdgeState
runEdge []              state = state
runEdge (move :: moves) state = runEdge moves (turnBy rotateEdge move state)

||| 手順のとおりに回した後の、コーナーピースの状態
public export
runCorner : List Move -> CornerState -> CornerState
runCorner []              state = state
runCorner (move :: moves) state = runCorner moves (turnBy rotateCorner move state)

||| 20 個のピースの配置。どの番号がどの色のピースかは、solved の並び順で決まる
public export
record Configuration where
  constructor MkConfiguration
  edges   : Vect 12 EdgeState
  corners : Vect 8 CornerState

||| 完成形。どのシールも、その色の面にある。
||| シールを並べる順は、エッジピースでは黄か白が先で、どちらもなければ緑か青が先。
||| コーナーピースでは、黄か白から始めて時計回り
public export
solved : Configuration
solved = MkConfiguration
  [ (D, F), (D, R), (D, B), (D, L)
  , (F, R), (B, R), (B, L), (F, L)
  , (U, F), (U, R), (U, B), (U, L)
  ]
  [ (D, F, R), (D, R, B), (D, B, L), (D, L, F)
  , (U, R, F), (U, B, R), (U, L, B), (U, F, L)
  ]

||| 1 回の操作を、すべてのピースに行う
public export
turn : Move -> Configuration -> Configuration
turn move config =
  MkConfiguration (map (turnBy rotateEdge move) config.edges) (map (turnBy rotateCorner move) config.corners)

||| 手順のとおりに、すべてのピースを回す
public export
turnAll : List Move -> Configuration -> Configuration
turnAll []              config = config
turnAll (move :: moves) config = turnAll moves (turn move config)
