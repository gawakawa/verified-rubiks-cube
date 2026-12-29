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
downFrontEdge : List (EdgeRow 0 (D, F))
downFrontEdge =
  [ MkEdgeRow (D, F) [] Refl Refl
  , MkEdgeRow (D, L) [(D, Clockwise)] Refl Refl
  , MkEdgeRow (D, R) [(D, Counterclockwise)] Refl Refl
  , MkEdgeRow (D, B) [(D, HalfTurn)] Refl Refl
  , MkEdgeRow (R, F) [(F, Clockwise)] Refl Refl
  , MkEdgeRow (L, F) [(F, Counterclockwise)] Refl Refl
  , MkEdgeRow (U, F) [(F, HalfTurn)] Refl Refl
  , MkEdgeRow (F, L) [(L, Clockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (B, L) [(L, Counterclockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (U, L) [(L, HalfTurn), (D, Clockwise)] Refl Refl
  , MkEdgeRow (B, R) [(R, Clockwise), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (F, R) [(R, Counterclockwise), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (U, R) [(R, HalfTurn), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (L, B) [(B, Clockwise), (D, HalfTurn)] Refl Refl
  , MkEdgeRow (R, B) [(B, Counterclockwise), (D, HalfTurn)] Refl Refl
  , MkEdgeRow (U, B) [(B, HalfTurn), (D, HalfTurn)] Refl Refl
  , MkEdgeRow (R, D) [(R, Clockwise), (F, Clockwise)] Refl Refl
  , MkEdgeRow (R, U) [(R, Counterclockwise), (F, Clockwise)] Refl Refl
  , MkEdgeRow (L, U) [(L, Clockwise), (F, Counterclockwise)] Refl Refl
  , MkEdgeRow (L, D) [(L, Counterclockwise), (F, Counterclockwise)] Refl Refl
  , MkEdgeRow (F, D) [(F, Clockwise), (L, Clockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (F, U) [(F, Counterclockwise), (L, Clockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (B, U) [(B, Clockwise), (L, Counterclockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (B, D) [(B, Counterclockwise), (L, Counterclockwise), (D, Clockwise)] Refl Refl
  ]

||| 白と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downRightEdge : List (EdgeRow 1 (D, R))
downRightEdge =
  [ MkEdgeRow (D, R) [] Refl Refl
  , MkEdgeRow (B, R) [(R, Clockwise)] Refl Refl
  , MkEdgeRow (F, R) [(R, Counterclockwise)] Refl Refl
  , MkEdgeRow (U, R) [(R, HalfTurn)] Refl Refl
  , MkEdgeRow (B, D) [(B, Clockwise), (R, Clockwise)] Refl Refl
  , MkEdgeRow (B, U) [(B, Counterclockwise), (R, Clockwise)] Refl Refl
  , MkEdgeRow (B, L) [(B, HalfTurn), (R, Clockwise)] Refl Refl
  , MkEdgeRow (U, B) [(U, Clockwise), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (U, F) [(U, Counterclockwise), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (U, L) [(U, HalfTurn), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (L, U) [(U, Clockwise), (B, Counterclockwise), (R, Clockwise)] Refl Refl
  , MkEdgeRow (R, U) [(U, Counterclockwise), (B, Counterclockwise), (R, Clockwise)] Refl Refl
  , MkEdgeRow (F, U) [(U, HalfTurn), (B, Counterclockwise), (R, Clockwise)] Refl Refl
  , MkEdgeRow (D, L) [(L, Clockwise), (B, HalfTurn), (R, Clockwise)] Refl Refl
  , MkEdgeRow (F, L) [(L, HalfTurn), (B, HalfTurn), (R, Clockwise)] Refl Refl
  , MkEdgeRow (R, B) [(B, Clockwise), (U, Clockwise), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (L, B) [(B, Counterclockwise), (U, Clockwise), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (D, B) [(B, HalfTurn), (U, Clockwise), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (R, F) [(D, Counterclockwise), (F, Clockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (L, F) [(D, Counterclockwise), (F, Counterclockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (L, D) [(D, Counterclockwise), (B, Clockwise), (D, Clockwise), (R, Clockwise)] Refl Refl
  , MkEdgeRow (R, D) [(D, Clockwise), (B, Clockwise), (D, Counterclockwise), (R, Clockwise)] Refl Refl
  ]

||| 白と青のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downBackEdge : List (EdgeRow 2 (D, B))
downBackEdge =
  [ MkEdgeRow (D, B) [] Refl Refl
  , MkEdgeRow (L, B) [(B, Clockwise)] Refl Refl
  , MkEdgeRow (R, B) [(B, Counterclockwise)] Refl Refl
  , MkEdgeRow (U, B) [(B, HalfTurn)] Refl Refl
  , MkEdgeRow (L, D) [(L, Clockwise), (B, Clockwise)] Refl Refl
  , MkEdgeRow (L, U) [(L, Counterclockwise), (B, Clockwise)] Refl Refl
  , MkEdgeRow (L, F) [(L, HalfTurn), (B, Clockwise)] Refl Refl
  , MkEdgeRow (U, L) [(U, Clockwise), (B, HalfTurn)] Refl Refl
  , MkEdgeRow (U, R) [(U, Counterclockwise), (B, HalfTurn)] Refl Refl
  , MkEdgeRow (U, F) [(U, HalfTurn), (B, HalfTurn)] Refl Refl
  , MkEdgeRow (R, U) [(R, Clockwise), (B, Counterclockwise), (R, Counterclockwise)] Refl Refl
  , MkEdgeRow (R, F) [(R, HalfTurn), (B, Counterclockwise), (R, HalfTurn)] Refl Refl
  , MkEdgeRow (B, R) [(D, Counterclockwise), (R, Clockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (F, R) [(D, Counterclockwise), (R, Counterclockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (F, L) [(D, Clockwise), (L, Clockwise), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (B, L) [(D, Clockwise), (L, Counterclockwise), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (F, U) [(U, Clockwise), (L, Counterclockwise), (B, Clockwise)] Refl Refl
  , MkEdgeRow (B, U) [(U, Counterclockwise), (L, Counterclockwise), (B, Clockwise)] Refl Refl
  , MkEdgeRow (D, L) [(L, HalfTurn), (U, Clockwise), (B, HalfTurn)] Refl Refl
  , MkEdgeRow (B, D) [(B, Clockwise), (D, Counterclockwise), (R, Clockwise), (D, Clockwise)] Refl Refl
  ]

||| 白と赤のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downLeftEdge : List (EdgeRow 3 (D, L))
downLeftEdge =
  [ MkEdgeRow (D, L) [] Refl Refl
  , MkEdgeRow (F, L) [(L, Clockwise)] Refl Refl
  , MkEdgeRow (B, L) [(L, Counterclockwise)] Refl Refl
  , MkEdgeRow (U, L) [(L, HalfTurn)] Refl Refl
  , MkEdgeRow (U, F) [(U, Clockwise), (L, HalfTurn)] Refl Refl
  , MkEdgeRow (U, B) [(U, Counterclockwise), (L, HalfTurn)] Refl Refl
  , MkEdgeRow (U, R) [(U, HalfTurn), (L, HalfTurn)] Refl Refl
  , MkEdgeRow (L, B) [(D, Counterclockwise), (B, Clockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (R, B) [(D, Counterclockwise), (B, Counterclockwise), (D, Clockwise)] Refl Refl
  , MkEdgeRow (R, F) [(D, Clockwise), (F, Clockwise), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (L, F) [(D, Clockwise), (F, Counterclockwise), (D, Counterclockwise)] Refl Refl
  , MkEdgeRow (B, R) [(D, HalfTurn), (R, Clockwise), (D, HalfTurn)] Refl Refl
  , MkEdgeRow (F, R) [(D, HalfTurn), (R, Counterclockwise), (D, HalfTurn)] Refl Refl
  , MkEdgeRow (F, U) [(F, Counterclockwise), (L, Clockwise), (F, Clockwise)] Refl Refl
  , MkEdgeRow (B, U) [(B, Clockwise), (L, Counterclockwise), (B, Counterclockwise)] Refl Refl
  , MkEdgeRow (L, D) [(D, Clockwise), (F, Clockwise), (D, Counterclockwise), (L, Clockwise)] Refl Refl
  , MkEdgeRow (R, U) [(F, Clockwise), (U, Clockwise), (F, Counterclockwise), (L, Clockwise)] Refl Refl
  , MkEdgeRow (L, U) [(F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (L, Clockwise)] Refl Refl
  ]

||| 白と緑と橙のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downFrontRightCorner : List (CornerRow 4 (D, F, R))
downFrontRightCorner =
  [ MkCornerRow (D, F, R) [] Refl Refl
  , MkCornerRow (R, F, U) [(R, Clockwise), (U, Clockwise), (R, Counterclockwise)] Refl Refl
  , MkCornerRow (L, U, F) [(R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)] Refl Refl
  , MkCornerRow (B, R, U) [(F, Counterclockwise), (U, Clockwise), (F, Clockwise)] Refl Refl
  , MkCornerRow (F, U, R) [(F, Counterclockwise), (U, Counterclockwise), (F, Clockwise)] Refl Refl
  , MkCornerRow (F, L, U) [(U, Counterclockwise), (R, Clockwise), (U, Clockwise), (R, Counterclockwise)] Refl Refl
  , MkCornerRow (L, B, U) [(U, HalfTurn), (R, Clockwise), (U, Clockwise), (R, Counterclockwise)] Refl Refl
  , MkCornerRow (B, U, L)
      [ (R, Clockwise), (U, Clockwise), (R, Counterclockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (B, D, R)
      [ (B, Clockwise), (U, Clockwise), (B, Counterclockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (R, D, F)
      [ (F, Counterclockwise), (U, Clockwise), (F, Clockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ (L, Counterclockwise), (U, Counterclockwise), (L, Clockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (R, U, B) [(U, HalfTurn), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)] Refl Refl
  , MkCornerRow (U, B, R)
      [ (F, Clockwise), (U, Clockwise), (F, Counterclockwise), (R, Clockwise)
      , (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (R, Clockwise)
      , (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ (B, Counterclockwise), (U, Counterclockwise), (B, Clockwise), (R, Clockwise)
      , (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ (L, Clockwise), (U, Clockwise), (L, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (D, R, B)
      [ (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (F, R, D)
      [ (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (L, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (D, B, L)
      [ (B, Counterclockwise), (U, Counterclockwise), (B, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise), (U, HalfTurn)
      , (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (R, B, D)
      [ (R, Counterclockwise), (U, Counterclockwise), (R, Clockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise), (R, Clockwise), (U, Clockwise)
      , (R, Counterclockwise)
      ] Refl Refl
  ]

||| 白と橙と青のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downRightBackCorner : List (CornerRow 5 (D, R, B))
downRightBackCorner =
  [ MkCornerRow (D, R, B) [] Refl Refl
  , MkCornerRow (B, R, U) [(B, Clockwise), (U, Clockwise), (B, Counterclockwise)] Refl Refl
  , MkCornerRow (F, U, R) [(B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)] Refl Refl
  , MkCornerRow (L, B, U) [(R, Counterclockwise), (U, Clockwise), (R, Clockwise)] Refl Refl
  , MkCornerRow (R, U, B) [(R, Counterclockwise), (U, Counterclockwise), (R, Clockwise)] Refl Refl
  , MkCornerRow (R, F, U) [(U, Counterclockwise), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)] Refl Refl
  , MkCornerRow (F, L, U) [(U, HalfTurn), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)] Refl Refl
  , MkCornerRow (L, U, F)
      [ (B, Clockwise), (U, Clockwise), (B, Counterclockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ (L, Clockwise), (U, Clockwise), (L, Counterclockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (B, D, R)
      [ (R, Counterclockwise), (U, Clockwise), (R, Clockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (B, U, L) [(U, HalfTurn), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)] Refl Refl
  , MkCornerRow (U, L, B)
      [ (B, Counterclockwise), (U, Clockwise), (B, Clockwise), (B, Clockwise)
      , (U, Counterclockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ (L, Counterclockwise), (U, Counterclockwise), (L, Clockwise), (B, Clockwise)
      , (U, Counterclockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (F, Clockwise), (U, Clockwise), (F, Counterclockwise), (R, Counterclockwise)
      , (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkCornerRow (D, B, L)
      [ (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise), (R, Counterclockwise)
      , (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (B, Counterclockwise), (U, Counterclockwise), (B, Clockwise), (R, Counterclockwise)
      , (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkCornerRow (R, B, D)
      [ (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (R, Clockwise)
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ (L, Counterclockwise), (U, Counterclockwise), (L, Clockwise), (U, Counterclockwise)
      , (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise), (U, HalfTurn)
      , (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ (B, Counterclockwise), (U, Counterclockwise), (B, Clockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise), (B, Clockwise), (U, Clockwise)
      , (B, Counterclockwise)
      ] Refl Refl
  ]

||| 白と青と赤のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downBackLeftCorner : List (CornerRow 6 (D, B, L))
downBackLeftCorner =
  [ MkCornerRow (D, B, L) [] Refl Refl
  , MkCornerRow (L, B, U) [(L, Clockwise), (U, Clockwise), (L, Counterclockwise)] Refl Refl
  , MkCornerRow (R, U, B) [(L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)] Refl Refl
  , MkCornerRow (F, L, U) [(B, Counterclockwise), (U, Clockwise), (B, Clockwise)] Refl Refl
  , MkCornerRow (B, U, L) [(B, Counterclockwise), (U, Counterclockwise), (B, Clockwise)] Refl Refl
  , MkCornerRow (B, R, U) [(U, Counterclockwise), (L, Clockwise), (U, Clockwise), (L, Counterclockwise)] Refl Refl
  , MkCornerRow (R, F, U) [(U, HalfTurn), (L, Clockwise), (U, Clockwise), (L, Counterclockwise)] Refl Refl
  , MkCornerRow (F, U, R)
      [ (L, Clockwise), (U, Clockwise), (L, Counterclockwise), (L, Clockwise)
      , (U, Clockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (F, Clockwise), (U, Clockwise), (F, Counterclockwise), (L, Clockwise)
      , (U, Clockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ (B, Counterclockwise), (U, Clockwise), (B, Clockwise), (L, Clockwise)
      , (U, Clockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (B, Counterclockwise), (U, Counterclockwise), (B, Clockwise), (L, Clockwise)
      , (U, Clockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, U, F) [(U, HalfTurn), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)] Refl Refl
  , MkCornerRow (U, F, L)
      [ (L, Counterclockwise), (U, Clockwise), (L, Clockwise), (L, Clockwise)
      , (U, Counterclockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (B, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (L, Counterclockwise), (U, Counterclockwise), (L, Clockwise), (B, Counterclockwise)
      , (U, Clockwise), (B, Clockwise)
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (B, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise), (U, HalfTurn)
      , (L, Clockwise), (U, Clockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ (L, Counterclockwise), (U, Counterclockwise), (L, Clockwise), (L, Clockwise)
      , (U, Clockwise), (L, Counterclockwise), (L, Clockwise), (U, Clockwise)
      , (L, Counterclockwise)
      ] Refl Refl
  ]

||| 白と赤と緑のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
downLeftFrontCorner : List (CornerRow 7 (D, L, F))
downLeftFrontCorner =
  [ MkCornerRow (D, L, F) [] Refl Refl
  , MkCornerRow (F, L, U) [(F, Clockwise), (U, Clockwise), (F, Counterclockwise)] Refl Refl
  , MkCornerRow (B, U, L) [(F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)] Refl Refl
  , MkCornerRow (R, F, U) [(L, Counterclockwise), (U, Clockwise), (L, Clockwise)] Refl Refl
  , MkCornerRow (L, U, F) [(L, Counterclockwise), (U, Counterclockwise), (L, Clockwise)] Refl Refl
  , MkCornerRow (L, B, U) [(U, Counterclockwise), (F, Clockwise), (U, Clockwise), (F, Counterclockwise)] Refl Refl
  , MkCornerRow (B, R, U) [(U, HalfTurn), (F, Clockwise), (U, Clockwise), (F, Counterclockwise)] Refl Refl
  , MkCornerRow (R, U, B)
      [ (F, Clockwise), (U, Clockwise), (F, Counterclockwise), (F, Clockwise)
      , (U, Clockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (L, Counterclockwise), (U, Clockwise), (L, Clockwise), (F, Clockwise)
      , (U, Clockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (L, Counterclockwise), (U, Counterclockwise), (L, Clockwise), (F, Clockwise)
      , (U, Clockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (F, U, R) [(U, HalfTurn), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)] Refl Refl
  , MkCornerRow (L, F, D)
      [ (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (L, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (F, Counterclockwise), (U, Counterclockwise), (F, Clockwise), (L, Counterclockwise)
      , (U, Clockwise), (L, Clockwise), (R, Clockwise), (U, Clockwise)
      , (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise), (U, HalfTurn)
      , (F, Clockwise), (U, Clockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (L, Counterclockwise), (U, Clockwise), (L, Clockwise), (L, Counterclockwise)
      , (U, Clockwise), (L, Clockwise), (F, Clockwise), (U, Clockwise)
      , (F, Counterclockwise)
      ] Refl Refl
  ]

||| 緑と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
frontRightEdge : List (EdgeRow 8 (F, R))
frontRightEdge =
  [ MkEdgeRow (F, R) [] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, Clockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, HalfTurn), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, B)
      [ (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, HalfTurn), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Clockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, L)
      [ (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Clockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, R)
      [ (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      , (U, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, F)
      [ (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise), (F, Clockwise)
      , (U, HalfTurn), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise)
      ] Refl Refl
  ]

||| 青と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
backRightEdge : List (EdgeRow 9 (B, R))
backRightEdge =
  [ MkEdgeRow (B, R) [] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, Clockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, HalfTurn), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, HalfTurn), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, L)
      [ (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, B)
      [ (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      , (U, HalfTurn), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise)
      ] Refl Refl
  ]

||| 青と赤のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
backLeftEdge : List (EdgeRow 10 (B, L))
backLeftEdge =
  [ MkEdgeRow (B, L) [] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, Clockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, HalfTurn), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, Counterclockwise), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, HalfTurn), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, HalfTurn), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (L, Counterclockwise), (U, Counterclockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise)
      ] Refl Refl
  ]

||| 緑と赤のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
frontLeftEdge : List (EdgeRow 11 (F, L))
frontLeftEdge =
  [ MkEdgeRow (F, L) [] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, Clockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, Counterclockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise)
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, HalfTurn), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, Clockwise), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, Counterclockwise), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, HalfTurn), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise), (L, Clockwise)
      , (U, HalfTurn), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (F, Counterclockwise), (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise)
      ] Refl Refl
  ]

||| 黄と緑のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upFrontEdge : List (EdgeRow 12 (U, F))
upFrontEdge =
  [ MkEdgeRow (U, F) [] Refl Refl
  , MkEdgeRow (U, R) [(U, Clockwise)] Refl Refl
  , MkEdgeRow (U, L) [(U, Counterclockwise)] Refl Refl
  , MkEdgeRow (U, B) [(U, HalfTurn)] Refl Refl
  , MkEdgeRow (B, U)
      [ (F, Clockwise), (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (L, Clockwise), (F, Clockwise), (U, Clockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (F, Clockwise), (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (U, Clockwise)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (L, Clockwise), (F, Clockwise), (U, Clockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Counterclockwise)
      ] Refl Refl
  ]

||| 黄と橙のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upRightEdge : List (EdgeRow 13 (U, R))
upRightEdge =
  [ MkEdgeRow (U, R) [] Refl Refl
  , MkEdgeRow (L, U)
      [ (R, Clockwise), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (R, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise), (U, HalfTurn), (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (L, Clockwise), (F, Clockwise), (U, Clockwise), (F, Counterclockwise)
      , (U, Counterclockwise), (L, Counterclockwise), (U, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (R, Clockwise), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (R, Clockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (R, Clockwise), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (L, Clockwise), (F, Clockwise)
      , (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Clockwise)
      ] Refl Refl
  ]

||| 黄と青のエッジピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upBackEdge : List (EdgeRow 14 (U, B))
upBackEdge =
  [ MkEdgeRow (U, B) [] Refl Refl
  , MkEdgeRow (U, L)
      [ (F, Clockwise), (U, Clockwise), (F, Counterclockwise), (U, Clockwise)
      , (F, Clockwise), (U, HalfTurn), (F, Counterclockwise), (U, Clockwise)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (R, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise), (U, HalfTurn), (R, Counterclockwise), (L, Clockwise)
      , (F, Clockwise), (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise)
      , (L, Counterclockwise), (U, Clockwise)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (L, Clockwise), (U, Clockwise), (L, Counterclockwise), (U, Clockwise)
      , (L, Clockwise), (U, HalfTurn), (L, Counterclockwise), (F, Clockwise)
      , (R, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise)
      , (F, Counterclockwise), (U, HalfTurn)
      ] Refl Refl
  ]

||| 裏返った状態は WellFormed の evenEdgeSwaps により起きないので、載せない
public export
upLeftEdge : List (EdgeRow 15 (U, L))
upLeftEdge =
  [ MkEdgeRow (U, L) [] Refl Refl
  ]

||| 黄と橙と緑のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upRightFrontCorner : List (CornerRow 16 (U, R, F))
upRightFrontCorner =
  [ MkCornerRow (U, R, F) [] Refl Refl
  , MkCornerRow (L, U, F)
      [ (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise), (B, Clockwise)
      ] Refl Refl
  , MkCornerRow (L, B, U)
      [ (F, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (F, Clockwise), (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (B, R, U)
      [ (R, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (L, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (L, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (R, F, U)
      [ (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (F, Clockwise)
      , (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise), (B, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (L, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (L, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise), (B, Clockwise)
      ] Refl Refl
  , MkCornerRow (F, U, R)
      [ (B, Counterclockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (B, Clockwise), (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise)
      , (F, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (F, Clockwise), (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (F, L, U)
      [ (F, Clockwise), (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise), (F, Clockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (F, Clockwise), (R, Clockwise), (U, Clockwise), (R, Counterclockwise)
      , (U, Counterclockwise), (F, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (R, U, B)
      [ (R, Clockwise), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise), (R, Clockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (R, Clockwise), (B, Clockwise), (U, Clockwise), (B, Counterclockwise)
      , (U, Counterclockwise), (R, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (R, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Clockwise)
      , (R, Clockwise), (U, HalfTurn), (R, Counterclockwise), (R, Clockwise)
      , (U, Clockwise), (R, Counterclockwise), (U, Clockwise), (R, Clockwise)
      , (U, HalfTurn), (R, Counterclockwise), (R, Clockwise), (U, Clockwise)
      , (R, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, HalfTurn)
      , (R, Counterclockwise)
      ] Refl Refl
  ]

||| 黄と青と橙のコーナーピースを完成形の状態へ移す手順を、取りうる状態ごとに並べた表
public export
upBackRightCorner : List (CornerRow 17 (U, B, R))
upBackRightCorner =
  [ MkCornerRow (U, B, R) [] Refl Refl
  , MkCornerRow (L, U, F)
      [ (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise), (L, Clockwise)
      ] Refl Refl
  , MkCornerRow (L, B, U)
      [ (L, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (L, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise)
      ] Refl Refl
  , MkCornerRow (F, L, U)
      [ (R, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (F, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (F, Clockwise), (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise), (R, Clockwise)
      ] Refl Refl
  , MkCornerRow (B, R, U)
      [ (F, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (F, Clockwise), (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise), (R, Clockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise), (L, Clockwise)
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise), (B, Clockwise)
      , (R, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (R, Clockwise), (U, Counterclockwise), (L, Counterclockwise)
      , (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise), (L, Clockwise)
      ] Refl Refl
  , MkCornerRow (R, U, B)
      [ (L, Counterclockwise), (U, Clockwise), (R, Clockwise), (U, Counterclockwise)
      , (L, Clockwise), (U, Clockwise), (R, Counterclockwise), (U, Counterclockwise)
      , (R, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (B, Clockwise), (U, Clockwise), (B, Counterclockwise), (U, Clockwise)
      , (B, Clockwise), (U, HalfTurn), (B, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Clockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (B, Clockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Clockwise), (B, Clockwise)
      , (U, HalfTurn), (B, Counterclockwise), (B, Clockwise), (U, Clockwise)
      , (B, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, HalfTurn)
      , (B, Counterclockwise)
      ] Refl Refl
  ]

||| 最後の 1 個と場所だけが入れ替わった状態は WellFormed の evenPieceSwaps により起きないので、載せない
public export
upLeftBackCorner : List (CornerRow 18 (U, L, B))
upLeftBackCorner =
  [ MkCornerRow (U, L, B) [] Refl Refl
  , MkCornerRow (L, B, U)
      [ (R, Counterclockwise), (U, Clockwise), (L, Clockwise), (U, Counterclockwise)
      , (R, Clockwise), (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (F, Clockwise), (U, Counterclockwise), (B, Counterclockwise)
      , (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise), (B, Clockwise)
      , (U, Clockwise), (B, Clockwise), (U, Counterclockwise), (F, Counterclockwise)
      , (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise), (F, Clockwise)
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ (F, Counterclockwise), (U, Clockwise), (B, Clockwise), (U, Counterclockwise)
      , (F, Clockwise), (U, Clockwise), (B, Counterclockwise), (U, Counterclockwise)
      , (B, Counterclockwise), (U, Clockwise), (F, Clockwise), (U, Counterclockwise)
      , (B, Clockwise), (U, Clockwise), (F, Counterclockwise), (U, Counterclockwise)
      , (U, Clockwise), (L, Clockwise), (U, Counterclockwise), (R, Counterclockwise)
      , (U, Clockwise), (L, Counterclockwise), (U, Counterclockwise), (R, Clockwise)
      ] Refl Refl
  ]

||| ひねられた状態は WellFormed の twistsDivisible により起きないので、載せない
public export
upFrontLeftCorner : List (CornerRow 19 (U, F, L))
upFrontLeftCorner =
  [ MkCornerRow (U, F, L) [] Refl Refl
  ]
