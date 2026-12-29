module MoveTable

import public Configuration
import Data.List

%default total

||| 20 個のピース。番号は Configuration での順番
public export
data Piece = Edge (Fin 12) | Corner (Fin 8)

||| そろえる順番。下のエッジ、下のコーナー、中段のエッジ、上のエッジ、上のコーナー
public export
solvingOrder : List Piece
solvingOrder =
  [ Edge 0,   Edge 1,   Edge 2,   Edge 3
  , Corner 0, Corner 1, Corner 2, Corner 3
  , Edge 4,   Edge 5,   Edge 6,   Edge 7
  , Edge 8,   Edge 9,   Edge 10,  Edge 11
  , Corner 4, Corner 5, Corner 6, Corner 7
  ]

||| そろっているピースが、moves で回した後もそろっている
public export
keepsSolved : (moves : List Move) -> Piece -> Bool
keepsSolved moves (Edge i)   = runEdge moves (index i solved.edges) == index i solved.edges
keepsSolved moves (Corner i) = runCorner moves (index i solved.corners) == index i solved.corners

||| 先頭から n 個のピースがそろっているとき、次のエッジピースを state から goal へ移す手順
public export
record EdgeRow (n : Nat) (goal : EdgeState) where
  constructor MkEdgeRow
  state : EdgeState
  moves : List Move
  ||| moves で回すと、state のピースが goal になる
  0 solves : runEdge moves state = goal
  ||| moves で回しても、先にそろえた n 個はそろったままである
  0 keeps : all (keepsSolved moves) (take n MoveTable.solvingOrder) = True

||| 先頭から n 個のピースがそろっているとき、次のコーナーピースを state から goal へ移す手順
public export
record CornerRow (n : Nat) (goal : CornerState) where
  constructor MkCornerRow
  state : CornerState
  moves : List Move
  ||| moves で回すと、state のピースが goal になる
  0 solves : runCorner moves state = goal
  ||| moves で回しても、先にそろえた n 個はそろったままである
  0 keeps : all (keepsSolved moves) (take n MoveTable.solvingOrder) = True

||| 白と緑のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downFrontEdge : List (EdgeRow 0 (Down, Front))
downFrontEdge =
  [ MkEdgeRow (Down, Front) [] Refl Refl
  , MkEdgeRow (Down, Left) [(Down, Clockwise)] Refl Refl
  , MkEdgeRow (Down, Right) [(Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Down, Back) [(Down, HalfTurn)] Refl Refl
  , MkEdgeRow (Right, Front) [(Front, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Front) [(Front, Counterclockwise)] Refl Refl
  , MkEdgeRow (Up, Front) [(Front, HalfTurn)] Refl Refl
  , MkEdgeRow (Front, Left) [(Left, Clockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Left) [(Left, Counterclockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Up, Left) [(Left, HalfTurn), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Right) [(Right, Clockwise), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Front, Right) [(Right, Counterclockwise), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Up, Right) [(Right, HalfTurn), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Left, Back) [(Back, Clockwise), (Down, HalfTurn)] Refl Refl
  , MkEdgeRow (Right, Back) [(Back, Counterclockwise), (Down, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Back) [(Back, HalfTurn), (Down, HalfTurn)] Refl Refl
  , MkEdgeRow (Right, Down) [(Right, Clockwise), (Front, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Up) [(Right, Counterclockwise), (Front, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Up) [(Left, Clockwise), (Front, Counterclockwise)] Refl Refl
  , MkEdgeRow (Left, Down) [(Left, Counterclockwise), (Front, Counterclockwise)] Refl Refl
  , MkEdgeRow (Front, Down) [(Front, Clockwise), (Left, Clockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Front, Up) [(Front, Counterclockwise), (Left, Clockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Up) [(Back, Clockwise), (Left, Counterclockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Down) [(Back, Counterclockwise), (Left, Counterclockwise), (Down, Clockwise)] Refl Refl
  ]

||| 白と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downRightEdge : List (EdgeRow 1 (Down, Right))
downRightEdge =
  [ MkEdgeRow (Down, Right) [] Refl Refl
  , MkEdgeRow (Back, Right) [(Right, Clockwise)] Refl Refl
  , MkEdgeRow (Front, Right) [(Right, Counterclockwise)] Refl Refl
  , MkEdgeRow (Up, Right) [(Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Back, Down) [(Back, Clockwise), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Up) [(Back, Counterclockwise), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Left) [(Back, HalfTurn), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Up, Back) [(Up, Clockwise), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Front) [(Up, Counterclockwise), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Left) [(Up, HalfTurn), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Left, Up) [(Up, Clockwise), (Back, Counterclockwise), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Up) [(Up, Counterclockwise), (Back, Counterclockwise), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Front, Up) [(Up, HalfTurn), (Back, Counterclockwise), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Down, Left) [(Left, Clockwise), (Back, HalfTurn), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Front, Left) [(Left, HalfTurn), (Back, HalfTurn), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Back) [(Back, Clockwise), (Up, Clockwise), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Left, Back) [(Back, Counterclockwise), (Up, Clockwise), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Down, Back) [(Back, HalfTurn), (Up, Clockwise), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Right, Front) [(Down, Counterclockwise), (Front, Clockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Front) [(Down, Counterclockwise), (Front, Counterclockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Down) [(Down, Counterclockwise), (Back, Clockwise), (Down, Clockwise), (Right, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Down) [(Down, Clockwise), (Back, Clockwise), (Down, Counterclockwise), (Right, Clockwise)] Refl Refl
  ]

||| 白と青のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downBackEdge : List (EdgeRow 2 (Down, Back))
downBackEdge =
  [ MkEdgeRow (Down, Back) [] Refl Refl
  , MkEdgeRow (Left, Back) [(Back, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Back) [(Back, Counterclockwise)] Refl Refl
  , MkEdgeRow (Up, Back) [(Back, HalfTurn)] Refl Refl
  , MkEdgeRow (Left, Down) [(Left, Clockwise), (Back, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Up) [(Left, Counterclockwise), (Back, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Front) [(Left, HalfTurn), (Back, Clockwise)] Refl Refl
  , MkEdgeRow (Up, Left) [(Up, Clockwise), (Back, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Right) [(Up, Counterclockwise), (Back, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Front) [(Up, HalfTurn), (Back, HalfTurn)] Refl Refl
  , MkEdgeRow (Right, Up) [(Right, Clockwise), (Back, Counterclockwise), (Right, Counterclockwise)] Refl Refl
  , MkEdgeRow (Right, Front) [(Right, HalfTurn), (Back, Counterclockwise), (Right, HalfTurn)] Refl Refl
  , MkEdgeRow (Back, Right) [(Down, Counterclockwise), (Right, Clockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Front, Right) [(Down, Counterclockwise), (Right, Counterclockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Front, Left) [(Down, Clockwise), (Left, Clockwise), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Back, Left) [(Down, Clockwise), (Left, Counterclockwise), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Front, Up) [(Up, Clockwise), (Left, Counterclockwise), (Back, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Up) [(Up, Counterclockwise), (Left, Counterclockwise), (Back, Clockwise)] Refl Refl
  , MkEdgeRow (Down, Left) [(Left, HalfTurn), (Up, Clockwise), (Back, HalfTurn)] Refl Refl
  , MkEdgeRow (Back, Down) [(Back, Clockwise), (Down, Counterclockwise), (Right, Clockwise), (Down, Clockwise)] Refl Refl
  ]

||| 白と赤のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downLeftEdge : List (EdgeRow 3 (Down, Left))
downLeftEdge =
  [ MkEdgeRow (Down, Left) [] Refl Refl
  , MkEdgeRow (Front, Left) [(Left, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Left) [(Left, Counterclockwise)] Refl Refl
  , MkEdgeRow (Up, Left) [(Left, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Front) [(Up, Clockwise), (Left, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Back) [(Up, Counterclockwise), (Left, HalfTurn)] Refl Refl
  , MkEdgeRow (Up, Right) [(Up, HalfTurn), (Left, HalfTurn)] Refl Refl
  , MkEdgeRow (Left, Back) [(Down, Counterclockwise), (Back, Clockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Back) [(Down, Counterclockwise), (Back, Counterclockwise), (Down, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Front) [(Down, Clockwise), (Front, Clockwise), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Left, Front) [(Down, Clockwise), (Front, Counterclockwise), (Down, Counterclockwise)] Refl Refl
  , MkEdgeRow (Back, Right) [(Down, HalfTurn), (Right, Clockwise), (Down, HalfTurn)] Refl Refl
  , MkEdgeRow (Front, Right) [(Down, HalfTurn), (Right, Counterclockwise), (Down, HalfTurn)] Refl Refl
  , MkEdgeRow (Front, Up) [(Front, Counterclockwise), (Left, Clockwise), (Front, Clockwise)] Refl Refl
  , MkEdgeRow (Back, Up) [(Back, Clockwise), (Left, Counterclockwise), (Back, Counterclockwise)] Refl Refl
  , MkEdgeRow (Left, Down) [(Down, Clockwise), (Front, Clockwise), (Down, Counterclockwise), (Left, Clockwise)] Refl Refl
  , MkEdgeRow (Right, Up) [(Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Left, Clockwise)] Refl Refl
  , MkEdgeRow (Left, Up) [(Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Left, Clockwise)] Refl Refl
  ]

||| 白と緑と橙のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downFrontRightCorner : List (CornerRow 4 (Down, Front, Right))
downFrontRightCorner =
  [ MkCornerRow (Down, Front, Right) [] Refl Refl
  , MkCornerRow (Right, Front, Up) [(Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)] Refl Refl
  , MkCornerRow (Left, Up, Front) [(Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)] Refl Refl
  , MkCornerRow (Back, Right, Up) [(Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)] Refl Refl
  , MkCornerRow (Front, Up, Right) [(Front, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)] Refl Refl
  , MkCornerRow (Front, Left, Up) [(Up, Counterclockwise), (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)] Refl Refl
  , MkCornerRow (Left, Back, Up) [(Up, HalfTurn), (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)] Refl Refl
  , MkCornerRow (Back, Up, Left)
      [ (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Back, Down, Right)
      [ (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Left, Back)
      [ (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Right, Down, Front)
      [ (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Down, Left, Front)
      [ (Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Right, Up, Back) [(Up, HalfTurn), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)] Refl Refl
  , MkCornerRow (Up, Back, Right)
      [ (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Right, Clockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Front, Down)
      [ (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Right, Clockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Back, Left, Down)
      [ (Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise), (Right, Clockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Down, Back)
      [ (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Down, Right, Back)
      [ (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Front, Left)
      [ (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Front, Right, Down)
      [ (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Front, Down, Left)
      [ (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Down, Back, Left)
      [ (Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Right, Front)
      [ (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, HalfTurn)
      , (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Right, Back, Down)
      [ (Right, Counterclockwise), (Up, Counterclockwise), (Right, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise), (Right, Clockwise), (Up, Clockwise)
      , (Right, Counterclockwise)
      ] Refl Refl
  ]

||| 白と橙と青のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downRightBackCorner : List (CornerRow 5 (Down, Right, Back))
downRightBackCorner =
  [ MkCornerRow (Down, Right, Back) [] Refl Refl
  , MkCornerRow (Back, Right, Up) [(Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)] Refl Refl
  , MkCornerRow (Front, Up, Right) [(Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)] Refl Refl
  , MkCornerRow (Left, Back, Up) [(Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)] Refl Refl
  , MkCornerRow (Right, Up, Back) [(Right, Counterclockwise), (Up, Counterclockwise), (Right, Clockwise)] Refl Refl
  , MkCornerRow (Right, Front, Up) [(Up, Counterclockwise), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)] Refl Refl
  , MkCornerRow (Front, Left, Up) [(Up, HalfTurn), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)] Refl Refl
  , MkCornerRow (Left, Up, Front)
      [ (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Down, Back)
      [ (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Front, Left)
      [ (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Back, Down, Right)
      [ (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Back, Up, Left) [(Up, HalfTurn), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)] Refl Refl
  , MkCornerRow (Up, Left, Back)
      [ (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Back, Clockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Front, Down)
      [ (Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise), (Back, Clockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Front, Down, Left)
      [ (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Right, Counterclockwise)
      , (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkCornerRow (Down, Back, Left)
      [ (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Right, Counterclockwise)
      , (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Right, Front)
      [ (Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise), (Right, Counterclockwise)
      , (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkCornerRow (Right, Back, Down)
      [ (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Right, Clockwise)
      ] Refl Refl
  , MkCornerRow (Down, Left, Front)
      [ (Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Back, Right)
      [ (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, HalfTurn)
      , (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Back, Left, Down)
      [ (Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Back, Clockwise), (Up, Clockwise)
      , (Back, Counterclockwise)
      ] Refl Refl
  ]

||| 白と青と赤のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downBackLeftCorner : List (CornerRow 6 (Down, Back, Left))
downBackLeftCorner =
  [ MkCornerRow (Down, Back, Left) [] Refl Refl
  , MkCornerRow (Left, Back, Up) [(Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise)] Refl Refl
  , MkCornerRow (Right, Up, Back) [(Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)] Refl Refl
  , MkCornerRow (Front, Left, Up) [(Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)] Refl Refl
  , MkCornerRow (Back, Up, Left) [(Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)] Refl Refl
  , MkCornerRow (Back, Right, Up) [(Up, Counterclockwise), (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise)] Refl Refl
  , MkCornerRow (Right, Front, Up) [(Up, HalfTurn), (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise)] Refl Refl
  , MkCornerRow (Front, Up, Right)
      [ (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Left, Clockwise)
      , (Up, Clockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Front, Down, Left)
      [ (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Left, Clockwise)
      , (Up, Clockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Down, Back)
      [ (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Right, Front)
      [ (Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Up, Front) [(Up, HalfTurn), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)] Refl Refl
  , MkCornerRow (Up, Front, Left)
      [ (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Left, Clockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Down, Left, Front)
      [ (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Back, Right)
      [ (Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise)
      ] Refl Refl
  , MkCornerRow (Back, Left, Down)
      [ (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Back, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Left, Back)
      [ (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, HalfTurn)
      , (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Left, Front, Down)
      [ (Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Left, Counterclockwise), (Left, Clockwise), (Up, Clockwise)
      , (Left, Counterclockwise)
      ] Refl Refl
  ]

||| 白と赤と緑のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downLeftFrontCorner : List (CornerRow 7 (Down, Left, Front))
downLeftFrontCorner =
  [ MkCornerRow (Down, Left, Front) [] Refl Refl
  , MkCornerRow (Front, Left, Up) [(Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)] Refl Refl
  , MkCornerRow (Back, Up, Left) [(Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)] Refl Refl
  , MkCornerRow (Right, Front, Up) [(Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)] Refl Refl
  , MkCornerRow (Left, Up, Front) [(Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise)] Refl Refl
  , MkCornerRow (Left, Back, Up) [(Up, Counterclockwise), (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)] Refl Refl
  , MkCornerRow (Back, Right, Up) [(Up, HalfTurn), (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)] Refl Refl
  , MkCornerRow (Right, Up, Back)
      [ (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Front, Clockwise)
      , (Up, Clockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Front, Down, Left)
      [ (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Front, Clockwise)
      , (Up, Clockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Back, Right)
      [ (Left, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise), (Front, Clockwise)
      , (Up, Clockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Front, Up, Right) [(Up, HalfTurn), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)] Refl Refl
  , MkCornerRow (Left, Front, Down)
      [ (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Left, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Left, Back)
      [ (Front, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Left, Clockwise), (Right, Clockwise), (Up, Clockwise)
      , (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Front, Left)
      [ (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, HalfTurn)
      , (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Right, Front)
      [ (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Left, Clockwise), (Front, Clockwise), (Up, Clockwise)
      , (Front, Counterclockwise)
      ] Refl Refl
  ]

||| 緑と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
frontRightEdge : List (EdgeRow 8 (Front, Right))
frontRightEdge =
  [ MkEdgeRow (Front, Right) [] Refl Refl
  , MkEdgeRow (Front, Up)
      [ (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Right)
      [ (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Up)
      [ (Up, Clockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Up, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Up, HalfTurn), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Back)
      [ (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Back)
      [ (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Back)
      [ (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Front)
      [ (Up, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Left)
      [ (Up, HalfTurn), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Front)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Left)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Left)
      [ (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Right)
      [ (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      , (Up, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Front)
      [ (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise), (Front, Clockwise)
      , (Up, HalfTurn), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise)
      ] Refl Refl
  ]

||| 青と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
backRightEdge : List (EdgeRow 9 (Back, Right))
backRightEdge =
  [ MkEdgeRow (Back, Right) [] Refl Refl
  , MkEdgeRow (Up, Right)
      [ (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Back)
      [ (Up, Clockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Front)
      [ (Up, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Left)
      [ (Up, HalfTurn), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Front)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Back)
      [ (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Up)
      [ (Up, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Up)
      [ (Up, HalfTurn), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Left)
      [ (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Left)
      [ (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Back)
      [ (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      , (Up, HalfTurn), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise)
      ] Refl Refl
  ]

||| 青と赤のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
backLeftEdge : List (EdgeRow 10 (Back, Left))
backLeftEdge =
  [ MkEdgeRow (Back, Left) [] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Left)
      [ (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Up, Clockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Up)
      [ (Up, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Up)
      [ (Up, HalfTurn), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Front)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Front)
      [ (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Back)
      [ (Up, Counterclockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Right)
      [ (Up, HalfTurn), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Left)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Back)
      [ (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, HalfTurn), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise), (Up, Counterclockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise)
      ] Refl Refl
  ]

||| 緑と赤のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
frontLeftEdge : List (EdgeRow 11 (Front, Left))
frontLeftEdge =
  [ MkEdgeRow (Front, Left) [] Refl Refl
  , MkEdgeRow (Up, Left)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Up)
      [ (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Front)
      [ (Up, Clockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Back)
      [ (Up, Counterclockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Right)
      [ (Up, HalfTurn), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Up)
      [ (Up, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Up, Counterclockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Up, HalfTurn), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Front)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise), (Left, Clockwise)
      , (Up, HalfTurn), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise), (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise)
      ] Refl Refl
  ]

||| 黄と緑のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upFrontEdge : List (EdgeRow 12 (Up, Front))
upFrontEdge =
  [ MkEdgeRow (Up, Front) [] Refl Refl
  , MkEdgeRow (Up, Right) [(Up, Clockwise)] Refl Refl
  , MkEdgeRow (Up, Left) [(Up, Counterclockwise)] Refl Refl
  , MkEdgeRow (Up, Back) [(Up, HalfTurn)] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Front, Clockwise), (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Left, Clockwise), (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Front, Up)
      [ (Front, Clockwise), (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Up, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Up)
      [ (Left, Clockwise), (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Counterclockwise)
      ] Refl Refl
  ]

||| 黄と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upRightEdge : List (EdgeRow 13 (Up, Right))
upRightEdge =
  [ MkEdgeRow (Up, Right) [] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Right, Clockwise), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Left)
      [ (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise), (Up, HalfTurn), (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Up, Back)
      [ (Left, Clockwise), (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise)
      , (Up, Counterclockwise), (Left, Counterclockwise), (Up, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Right, Clockwise), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Right, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (Right, Up)
      [ (Right, Clockwise), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Left, Clockwise), (Front, Clockwise)
      , (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Clockwise)
      ] Refl Refl
  ]

||| 黄と青のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upBackEdge : List (EdgeRow 14 (Up, Back))
upBackEdge =
  [ MkEdgeRow (Up, Back) [] Refl Refl
  , MkEdgeRow (Up, Left)
      [ (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Up, Clockwise)
      , (Front, Clockwise), (Up, HalfTurn), (Front, Counterclockwise), (Up, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Left, Up)
      [ (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise), (Up, HalfTurn), (Right, Counterclockwise), (Left, Clockwise)
      , (Front, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise)
      , (Left, Counterclockwise), (Up, Clockwise)
      ] Refl Refl
  , MkEdgeRow (Back, Up)
      [ (Left, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Up, Clockwise)
      , (Left, Clockwise), (Up, HalfTurn), (Left, Counterclockwise), (Front, Clockwise)
      , (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise), (Up, HalfTurn)
      ] Refl Refl
  ]

||| 裏返った状態は WellFormed の evenEdgeSwaps により起きないので、載せない
public export
upLeftEdge : List (EdgeRow 15 (Up, Left))
upLeftEdge =
  [ MkEdgeRow (Up, Left) [] Refl Refl
  ]

||| 黄と橙と緑のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upRightFrontCorner : List (CornerRow 16 (Up, Right, Front))
upRightFrontCorner =
  [ MkCornerRow (Up, Right, Front) [] Refl Refl
  , MkCornerRow (Left, Up, Front)
      [ (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Back, Up, Left)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)
      ] Refl Refl
  , MkCornerRow (Left, Back, Up)
      [ (Front, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Front, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Back, Right, Up)
      [ (Right, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Back, Right)
      [ (Left, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Left, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Right, Front, Up)
      [ (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)
      , (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Front, Left)
      [ (Left, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Left, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)
      ] Refl Refl
  , MkCornerRow (Front, Up, Right)
      [ (Back, Counterclockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Back, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise)
      , (Front, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Front, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Front, Left, Up)
      [ (Front, Clockwise), (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise), (Front, Clockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Front, Clockwise), (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise)
      , (Up, Counterclockwise), (Front, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Right, Up, Back)
      [ (Right, Clockwise), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise), (Right, Clockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Right, Clockwise), (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise)
      , (Up, Counterclockwise), (Right, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Up, Left, Back)
      [ (Right, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Clockwise)
      , (Right, Clockwise), (Up, HalfTurn), (Right, Counterclockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise)
      , (Up, HalfTurn), (Right, Counterclockwise), (Right, Clockwise), (Up, Clockwise)
      , (Right, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, HalfTurn)
      , (Right, Counterclockwise)
      ] Refl Refl
  ]

||| 黄と青と橙のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upBackRightCorner : List (CornerRow 17 (Up, Back, Right))
upBackRightCorner =
  [ MkCornerRow (Up, Back, Right) [] Refl Refl
  , MkCornerRow (Left, Up, Front)
      [ (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise)
      ] Refl Refl
  , MkCornerRow (Left, Back, Up)
      [ (Left, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Left, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (Front, Left, Up)
      [ (Right, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Left, Back)
      [ (Front, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Front, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise), (Right, Clockwise)
      ] Refl Refl
  , MkCornerRow (Back, Right, Up)
      [ (Front, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Front, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise), (Right, Clockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise)
      ] Refl Refl
  , MkCornerRow (Back, Up, Left)
      [ (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)
      , (Right, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise), (Left, Counterclockwise)
      , (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise), (Left, Clockwise)
      ] Refl Refl
  , MkCornerRow (Right, Up, Back)
      [ (Left, Counterclockwise), (Up, Clockwise), (Right, Clockwise), (Up, Counterclockwise)
      , (Left, Clockwise), (Up, Clockwise), (Right, Counterclockwise), (Up, Counterclockwise)
      , (Right, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Up, Front, Left)
      [ (Back, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Up, Clockwise)
      , (Back, Clockwise), (Up, HalfTurn), (Back, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise)
      , (Up, HalfTurn), (Back, Counterclockwise), (Back, Clockwise), (Up, Clockwise)
      , (Back, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, HalfTurn)
      , (Back, Counterclockwise)
      ] Refl Refl
  ]

||| 最後の 1 個と場所だけが入れ替わった状態は WellFormed の evenPieceSwaps により起きないので、載せない
public export
upLeftBackCorner : List (CornerRow 18 (Up, Left, Back))
upLeftBackCorner =
  [ MkCornerRow (Up, Left, Back) [] Refl Refl
  , MkCornerRow (Left, Back, Up)
      [ (Right, Counterclockwise), (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise)
      , (Right, Clockwise), (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise), (Back, Counterclockwise)
      , (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise), (Back, Clockwise)
      , (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise), (Front, Counterclockwise)
      , (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise), (Front, Clockwise)
      ] Refl Refl
  , MkCornerRow (Back, Up, Left)
      [ (Front, Counterclockwise), (Up, Clockwise), (Back, Clockwise), (Up, Counterclockwise)
      , (Front, Clockwise), (Up, Clockwise), (Back, Counterclockwise), (Up, Counterclockwise)
      , (Back, Counterclockwise), (Up, Clockwise), (Front, Clockwise), (Up, Counterclockwise)
      , (Back, Clockwise), (Up, Clockwise), (Front, Counterclockwise), (Up, Counterclockwise)
      , (Up, Clockwise), (Left, Clockwise), (Up, Counterclockwise), (Right, Counterclockwise)
      , (Up, Clockwise), (Left, Counterclockwise), (Up, Counterclockwise), (Right, Clockwise)
      ] Refl Refl
  ]

||| ひねられた状態は WellFormed の twistsDivisible により起きないので、載せない
public export
upFrontLeftCorner : List (CornerRow 19 (Up, Front, Left))
upFrontLeftCorner =
  [ MkCornerRow (Up, Front, Left) [] Refl Refl
  ]
