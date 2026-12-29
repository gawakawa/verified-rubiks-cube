module MoveTable

import public Configuration
import Data.List

%default total

||| 12 個のエッジピースの名前。文字は U が上、D が下、R が右、L が左、F が前、B が後ろの面を表す。
||| 名前は、solved でそのピースがある場所を表す。面を回してピースの場所が変わっても、名前は変わらない
public export
data EdgePiece = DF | DR | DB | DL | FR | BR | BL | FL | UF | UR | UB | UL

||| 8 個のコーナーピースの名前。文字の意味は EdgePiece と同じで、名前は solved でそのピースがある場所を表す
public export
data CornerPiece = DFR | DRB | DBL | DLF | URF | UBR | ULB | UFL

||| エッジピースが Configuration の edges の何番目にあるか
public export
edgeIndex : EdgePiece -> Fin 12
edgeIndex DF = 0
edgeIndex DR = 1
edgeIndex DB = 2
edgeIndex DL = 3
edgeIndex FR = 4
edgeIndex BR = 5
edgeIndex BL = 6
edgeIndex FL = 7
edgeIndex UF = 8
edgeIndex UR = 9
edgeIndex UB = 10
edgeIndex UL = 11

||| コーナーピースが Configuration の corners の何番目にあるか
public export
cornerIndex : CornerPiece -> Fin 8
cornerIndex DFR = 0
cornerIndex DRB = 1
cornerIndex DBL = 2
cornerIndex DLF = 3
cornerIndex URF = 4
cornerIndex UBR = 5
cornerIndex ULB = 6
cornerIndex UFL = 7

||| aligned にする対象のピース。エッジピースが 12 個、コーナーピースが 8 個ある。
public export
data Piece = Edge EdgePiece | Corner CornerPiece

||| ピースを aligned にしていく順番。Progress は、この順に先頭から 1 個ずつ aligned にできることを示す。
||| ピースは、下段のエッジピース、下段のコーナーピース、中段のエッジピース、上段のエッジピース、上段のコーナーピースの順に並ぶ。
public export
solvingOrder : List Piece
solvingOrder =
  [ Edge DF,    Edge DR,    Edge DB,    Edge DL
  , Corner DFR, Corner DRB, Corner DBL, Corner DLF
  , Edge FR,    Edge BR,    Edge BL,    Edge FL
  , Edge UF,    Edge UR,    Edge UB,    Edge UL
  , Corner URF, Corner UBR, Corner ULB, Corner UFL
  ]

||| aligned な piece が、moves の手を先頭から順に回したあとも aligned のままかどうか
public export
keepsAligned : (moves : List Move) -> Piece -> Bool
keepsAligned moves (Edge edge)     = run moves (index (edgeIndex edge) solved.edges) == index (edgeIndex edge) solved.edges
keepsAligned moves (Corner corner) = run moves (index (cornerIndex corner) solved.corners) == index (cornerIndex corner) solved.corners

||| エッジピースの表の 1 行。solvingOrder の先頭から n 個のピースが aligned で、次のエッジピースの状態が
||| state のときに使う。moves の手を先頭から順に回すと、そのピースも aligned になり、先頭の n 個は aligned のままである。
public export
record EdgeRow (n : Nat) (goal : EdgeState) where
  constructor MkEdgeRow
  state : EdgeState
  moves : List Move
  ||| 状態が state のピースは、moves の手を先頭から順に回すと goal になる
  0 solves : run moves state = goal
  ||| moves の手を先頭から順に回しても、solvingOrder の先頭から n 個のピースは aligned のままである
  0 keeps : all (keepsAligned moves) (take n MoveTable.solvingOrder) = True

||| コーナーピースの表の 1 行。solvingOrder の先頭から n 個のピースが aligned で、次のコーナーピースの状態が
||| state のときに使う。moves の手を先頭から順に回すと、そのピースも aligned になり、先頭の n 個は aligned のままである。
public export
record CornerRow (n : Nat) (goal : CornerState) where
  constructor MkCornerRow
  state : CornerState
  moves : List Move
  ||| 状態が state のピースは、moves の手を先頭から順に回すと goal になる
  0 solves : run moves state = goal
  ||| moves の手を先頭から順に回しても、solvingOrder の先頭から n 個のピースは aligned のままである
  0 keeps : all (keepsAligned moves) (take n MoveTable.solvingOrder) = True

||| 白と緑のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downFrontEdge : List (EdgeRow 0 (D, F))
downFrontEdge =
  [ MkEdgeRow (D, F) [] Refl Refl
  , MkEdgeRow (D, L) [(D, 270)] Refl Refl
  , MkEdgeRow (D, R) [(D, 90)] Refl Refl
  , MkEdgeRow (D, B) [(D, 180)] Refl Refl
  , MkEdgeRow (R, F) [(F, 270)] Refl Refl
  , MkEdgeRow (L, F) [(F, 90)] Refl Refl
  , MkEdgeRow (U, F) [(F, 180)] Refl Refl
  , MkEdgeRow (F, L) [(L, 270), (D, 270)] Refl Refl
  , MkEdgeRow (B, L) [(L, 90), (D, 270)] Refl Refl
  , MkEdgeRow (U, L) [(L, 180), (D, 270)] Refl Refl
  , MkEdgeRow (B, R) [(R, 270), (D, 90)] Refl Refl
  , MkEdgeRow (F, R) [(R, 90), (D, 90)] Refl Refl
  , MkEdgeRow (U, R) [(R, 180), (D, 90)] Refl Refl
  , MkEdgeRow (L, B) [(B, 270), (D, 180)] Refl Refl
  , MkEdgeRow (R, B) [(B, 90), (D, 180)] Refl Refl
  , MkEdgeRow (U, B) [(B, 180), (D, 180)] Refl Refl
  , MkEdgeRow (R, D) [(R, 270), (F, 270)] Refl Refl
  , MkEdgeRow (R, U) [(R, 90), (F, 270)] Refl Refl
  , MkEdgeRow (L, U) [(L, 270), (F, 90)] Refl Refl
  , MkEdgeRow (L, D) [(L, 90), (F, 90)] Refl Refl
  , MkEdgeRow (F, D) [(F, 270), (L, 270), (D, 270)] Refl Refl
  , MkEdgeRow (F, U) [(F, 90), (L, 270), (D, 270)] Refl Refl
  , MkEdgeRow (B, U) [(B, 270), (L, 90), (D, 270)] Refl Refl
  , MkEdgeRow (B, D) [(B, 90), (L, 90), (D, 270)] Refl Refl
  ]

||| 白と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downRightEdge : List (EdgeRow 1 (D, R))
downRightEdge =
  [ MkEdgeRow (D, R) [] Refl Refl
  , MkEdgeRow (B, R) [(R, 270)] Refl Refl
  , MkEdgeRow (F, R) [(R, 90)] Refl Refl
  , MkEdgeRow (U, R) [(R, 180)] Refl Refl
  , MkEdgeRow (B, D) [(B, 270), (R, 270)] Refl Refl
  , MkEdgeRow (B, U) [(B, 90), (R, 270)] Refl Refl
  , MkEdgeRow (B, L) [(B, 180), (R, 270)] Refl Refl
  , MkEdgeRow (U, B) [(U, 270), (R, 180)] Refl Refl
  , MkEdgeRow (U, F) [(U, 90), (R, 180)] Refl Refl
  , MkEdgeRow (U, L) [(U, 180), (R, 180)] Refl Refl
  , MkEdgeRow (L, U) [(U, 270), (B, 90), (R, 270)] Refl Refl
  , MkEdgeRow (R, U) [(U, 90), (B, 90), (R, 270)] Refl Refl
  , MkEdgeRow (F, U) [(U, 180), (B, 90), (R, 270)] Refl Refl
  , MkEdgeRow (D, L) [(L, 270), (B, 180), (R, 270)] Refl Refl
  , MkEdgeRow (F, L) [(L, 180), (B, 180), (R, 270)] Refl Refl
  , MkEdgeRow (R, B) [(B, 270), (U, 270), (R, 180)] Refl Refl
  , MkEdgeRow (L, B) [(B, 90), (U, 270), (R, 180)] Refl Refl
  , MkEdgeRow (D, B) [(B, 180), (U, 270), (R, 180)] Refl Refl
  , MkEdgeRow (R, F) [(D, 90), (F, 270), (D, 270)] Refl Refl
  , MkEdgeRow (L, F) [(D, 90), (F, 90), (D, 270)] Refl Refl
  , MkEdgeRow (L, D) [(D, 90), (B, 270), (D, 270), (R, 270)] Refl Refl
  , MkEdgeRow (R, D) [(D, 270), (B, 270), (D, 90), (R, 270)] Refl Refl
  ]

||| 白と青のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downBackEdge : List (EdgeRow 2 (D, B))
downBackEdge =
  [ MkEdgeRow (D, B) [] Refl Refl
  , MkEdgeRow (L, B) [(B, 270)] Refl Refl
  , MkEdgeRow (R, B) [(B, 90)] Refl Refl
  , MkEdgeRow (U, B) [(B, 180)] Refl Refl
  , MkEdgeRow (L, D) [(L, 270), (B, 270)] Refl Refl
  , MkEdgeRow (L, U) [(L, 90), (B, 270)] Refl Refl
  , MkEdgeRow (L, F) [(L, 180), (B, 270)] Refl Refl
  , MkEdgeRow (U, L) [(U, 270), (B, 180)] Refl Refl
  , MkEdgeRow (U, R) [(U, 90), (B, 180)] Refl Refl
  , MkEdgeRow (U, F) [(U, 180), (B, 180)] Refl Refl
  , MkEdgeRow (R, U) [(R, 270), (B, 90), (R, 90)] Refl Refl
  , MkEdgeRow (R, F) [(R, 180), (B, 90), (R, 180)] Refl Refl
  , MkEdgeRow (B, R) [(D, 90), (R, 270), (D, 270)] Refl Refl
  , MkEdgeRow (F, R) [(D, 90), (R, 90), (D, 270)] Refl Refl
  , MkEdgeRow (F, L) [(D, 270), (L, 270), (D, 90)] Refl Refl
  , MkEdgeRow (B, L) [(D, 270), (L, 90), (D, 90)] Refl Refl
  , MkEdgeRow (F, U) [(U, 270), (L, 90), (B, 270)] Refl Refl
  , MkEdgeRow (B, U) [(U, 90), (L, 90), (B, 270)] Refl Refl
  , MkEdgeRow (D, L) [(L, 180), (U, 270), (B, 180)] Refl Refl
  , MkEdgeRow (B, D) [(B, 270), (D, 90), (R, 270), (D, 270)] Refl Refl
  ]

||| 白と赤のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downLeftEdge : List (EdgeRow 3 (D, L))
downLeftEdge =
  [ MkEdgeRow (D, L) [] Refl Refl
  , MkEdgeRow (F, L) [(L, 270)] Refl Refl
  , MkEdgeRow (B, L) [(L, 90)] Refl Refl
  , MkEdgeRow (U, L) [(L, 180)] Refl Refl
  , MkEdgeRow (U, F) [(U, 270), (L, 180)] Refl Refl
  , MkEdgeRow (U, B) [(U, 90), (L, 180)] Refl Refl
  , MkEdgeRow (U, R) [(U, 180), (L, 180)] Refl Refl
  , MkEdgeRow (L, B) [(D, 90), (B, 270), (D, 270)] Refl Refl
  , MkEdgeRow (R, B) [(D, 90), (B, 90), (D, 270)] Refl Refl
  , MkEdgeRow (R, F) [(D, 270), (F, 270), (D, 90)] Refl Refl
  , MkEdgeRow (L, F) [(D, 270), (F, 90), (D, 90)] Refl Refl
  , MkEdgeRow (B, R) [(D, 180), (R, 270), (D, 180)] Refl Refl
  , MkEdgeRow (F, R) [(D, 180), (R, 90), (D, 180)] Refl Refl
  , MkEdgeRow (F, U) [(F, 90), (L, 270), (F, 270)] Refl Refl
  , MkEdgeRow (B, U) [(B, 270), (L, 90), (B, 90)] Refl Refl
  , MkEdgeRow (L, D) [(D, 270), (F, 270), (D, 90), (L, 270)] Refl Refl
  , MkEdgeRow (R, U) [(F, 270), (U, 270), (F, 90), (L, 270)] Refl Refl
  , MkEdgeRow (L, U) [(F, 270), (U, 90), (F, 90), (L, 270)] Refl Refl
  ]

||| 白と緑と橙のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downFrontRightCorner : List (CornerRow 4 (D, F, R))
downFrontRightCorner =
  [ MkCornerRow (D, F, R) [] Refl Refl
  , MkCornerRow (R, F, U) [(R, 270), (U, 270), (R, 90)] Refl Refl
  , MkCornerRow (L, U, F) [(R, 270), (U, 90), (R, 90)] Refl Refl
  , MkCornerRow (B, R, U) [(F, 90), (U, 270), (F, 270)] Refl Refl
  , MkCornerRow (F, U, R) [(F, 90), (U, 90), (F, 270)] Refl Refl
  , MkCornerRow (F, L, U) [(U, 90), (R, 270), (U, 270), (R, 90)] Refl Refl
  , MkCornerRow (L, B, U) [(U, 180), (R, 270), (U, 270), (R, 90)] Refl Refl
  , MkCornerRow (B, U, L)
      [ (R, 270), (U, 270), (R, 90), (R, 270)
      , (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (B, D, R)
      [ (B, 270), (U, 270), (B, 90), (R, 270)
      , (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (L, 270), (U, 90), (L, 90), (R, 270)
      , (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (R, D, F)
      [ (F, 90), (U, 270), (F, 270), (R, 270)
      , (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ (L, 90), (U, 90), (L, 270), (R, 270)
      , (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (R, U, B) [(U, 180), (R, 270), (U, 90), (R, 90)] Refl Refl
  , MkCornerRow (U, B, R)
      [ (F, 270), (U, 270), (F, 90), (R, 270)
      , (U, 90), (R, 90)
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ (F, 270), (U, 90), (F, 90), (R, 270)
      , (U, 90), (R, 90)
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ (B, 90), (U, 90), (B, 270), (R, 270)
      , (U, 90), (R, 90)
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ (L, 270), (U, 270), (L, 90), (F, 90)
      , (U, 270), (F, 270)
      ] Refl Refl
  , MkCornerRow (D, R, B)
      [ (B, 270), (U, 90), (B, 90), (F, 90)
      , (U, 270), (F, 270)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (F, 270), (U, 90), (F, 90), (F, 90)
      , (U, 270), (F, 270)
      ] Refl Refl
  , MkCornerRow (F, R, D)
      [ (R, 270), (U, 90), (R, 90), (F, 90)
      , (U, 90), (F, 270)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (L, 90), (U, 270), (L, 270), (U, 90)
      , (R, 270), (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (D, B, L)
      [ (B, 90), (U, 90), (B, 270), (U, 90)
      , (R, 270), (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (R, 270), (U, 90), (R, 90), (U, 180)
      , (R, 270), (U, 270), (R, 90)
      ] Refl Refl
  , MkCornerRow (R, B, D)
      [ (R, 90), (U, 90), (R, 270), (R, 270)
      , (U, 270), (R, 90), (R, 270), (U, 270)
      , (R, 90)
      ] Refl Refl
  ]

||| 白と橙と青のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downRightBackCorner : List (CornerRow 5 (D, R, B))
downRightBackCorner =
  [ MkCornerRow (D, R, B) [] Refl Refl
  , MkCornerRow (B, R, U) [(B, 270), (U, 270), (B, 90)] Refl Refl
  , MkCornerRow (F, U, R) [(B, 270), (U, 90), (B, 90)] Refl Refl
  , MkCornerRow (L, B, U) [(R, 90), (U, 270), (R, 270)] Refl Refl
  , MkCornerRow (R, U, B) [(R, 90), (U, 90), (R, 270)] Refl Refl
  , MkCornerRow (R, F, U) [(U, 90), (B, 270), (U, 270), (B, 90)] Refl Refl
  , MkCornerRow (F, L, U) [(U, 180), (B, 270), (U, 270), (B, 90)] Refl Refl
  , MkCornerRow (L, U, F)
      [ (B, 270), (U, 270), (B, 90), (B, 270)
      , (U, 270), (B, 90)
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ (L, 270), (U, 270), (L, 90), (B, 270)
      , (U, 270), (B, 90)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (F, 270), (U, 90), (F, 90), (B, 270)
      , (U, 270), (B, 90)
      ] Refl Refl
  , MkCornerRow (B, D, R)
      [ (R, 90), (U, 270), (R, 270), (B, 270)
      , (U, 270), (B, 90)
      ] Refl Refl
  , MkCornerRow (B, U, L) [(U, 180), (B, 270), (U, 90), (B, 90)] Refl Refl
  , MkCornerRow (U, L, B)
      [ (B, 90), (U, 270), (B, 270), (B, 270)
      , (U, 90), (B, 90)
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ (L, 90), (U, 90), (L, 270), (B, 270)
      , (U, 90), (B, 90)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (F, 270), (U, 270), (F, 90), (R, 90)
      , (U, 270), (R, 270)
      ] Refl Refl
  , MkCornerRow (D, B, L)
      [ (L, 270), (U, 90), (L, 90), (R, 90)
      , (U, 270), (R, 270)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (B, 90), (U, 90), (B, 270), (R, 90)
      , (U, 270), (R, 270)
      ] Refl Refl
  , MkCornerRow (R, B, D)
      [ (B, 270), (U, 90), (B, 90), (R, 90)
      , (U, 90), (R, 270)
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ (L, 90), (U, 90), (L, 270), (U, 90)
      , (B, 270), (U, 270), (B, 90)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (B, 270), (U, 90), (B, 90), (U, 180)
      , (B, 270), (U, 270), (B, 90)
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ (B, 90), (U, 90), (B, 270), (B, 270)
      , (U, 270), (B, 90), (B, 270), (U, 270)
      , (B, 90)
      ] Refl Refl
  ]

||| 白と青と赤のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downBackLeftCorner : List (CornerRow 6 (D, B, L))
downBackLeftCorner =
  [ MkCornerRow (D, B, L) [] Refl Refl
  , MkCornerRow (L, B, U) [(L, 270), (U, 270), (L, 90)] Refl Refl
  , MkCornerRow (R, U, B) [(L, 270), (U, 90), (L, 90)] Refl Refl
  , MkCornerRow (F, L, U) [(B, 90), (U, 270), (B, 270)] Refl Refl
  , MkCornerRow (B, U, L) [(B, 90), (U, 90), (B, 270)] Refl Refl
  , MkCornerRow (B, R, U) [(U, 90), (L, 270), (U, 270), (L, 90)] Refl Refl
  , MkCornerRow (R, F, U) [(U, 180), (L, 270), (U, 270), (L, 90)] Refl Refl
  , MkCornerRow (F, U, R)
      [ (L, 270), (U, 270), (L, 90), (L, 270)
      , (U, 270), (L, 90)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (F, 270), (U, 270), (F, 90), (L, 270)
      , (U, 270), (L, 90)
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ (B, 90), (U, 270), (B, 270), (L, 270)
      , (U, 270), (L, 90)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (B, 90), (U, 90), (B, 270), (L, 270)
      , (U, 270), (L, 90)
      ] Refl Refl
  , MkCornerRow (L, U, F) [(U, 180), (L, 270), (U, 90), (L, 90)] Refl Refl
  , MkCornerRow (U, F, L)
      [ (L, 90), (U, 270), (L, 270), (L, 270)
      , (U, 90), (L, 90)
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ (F, 270), (U, 90), (F, 90), (B, 90)
      , (U, 270), (B, 270)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (L, 90), (U, 90), (L, 270), (B, 90)
      , (U, 270), (B, 270)
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ (L, 270), (U, 90), (L, 90), (B, 90)
      , (U, 90), (B, 270)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (L, 270), (U, 90), (L, 90), (U, 180)
      , (L, 270), (U, 270), (L, 90)
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ (L, 90), (U, 90), (L, 270), (L, 270)
      , (U, 270), (L, 90), (L, 270), (U, 270)
      , (L, 90)
      ] Refl Refl
  ]

||| 白と赤と緑のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
downLeftFrontCorner : List (CornerRow 7 (D, L, F))
downLeftFrontCorner =
  [ MkCornerRow (D, L, F) [] Refl Refl
  , MkCornerRow (F, L, U) [(F, 270), (U, 270), (F, 90)] Refl Refl
  , MkCornerRow (B, U, L) [(F, 270), (U, 90), (F, 90)] Refl Refl
  , MkCornerRow (R, F, U) [(L, 90), (U, 270), (L, 270)] Refl Refl
  , MkCornerRow (L, U, F) [(L, 90), (U, 90), (L, 270)] Refl Refl
  , MkCornerRow (L, B, U) [(U, 90), (F, 270), (U, 270), (F, 90)] Refl Refl
  , MkCornerRow (B, R, U) [(U, 180), (F, 270), (U, 270), (F, 90)] Refl Refl
  , MkCornerRow (R, U, B)
      [ (F, 270), (U, 270), (F, 90), (F, 270)
      , (U, 270), (F, 90)
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ (L, 90), (U, 270), (L, 270), (F, 270)
      , (U, 270), (F, 90)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (L, 90), (U, 90), (L, 270), (F, 270)
      , (U, 270), (F, 90)
      ] Refl Refl
  , MkCornerRow (F, U, R) [(U, 180), (F, 270), (U, 90), (F, 90)] Refl Refl
  , MkCornerRow (L, F, D)
      [ (F, 270), (U, 90), (F, 90), (L, 90)
      , (U, 90), (L, 270)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (F, 90), (U, 90), (F, 270), (L, 90)
      , (U, 270), (L, 270), (R, 270), (U, 270)
      , (R, 90)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (F, 270), (U, 90), (F, 90), (U, 180)
      , (F, 270), (U, 270), (F, 90)
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ (L, 90), (U, 270), (L, 270), (L, 90)
      , (U, 270), (L, 270), (F, 270), (U, 270)
      , (F, 90)
      ] Refl Refl
  ]

||| 緑と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
frontRightEdge : List (EdgeRow 8 (F, R))
frontRightEdge =
  [ MkEdgeRow (F, R) [] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, 270), (R, 270), (U, 90), (R, 90)
      , (U, 90), (F, 90), (U, 270), (F, 270)
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, 90), (F, 90), (U, 270), (F, 270)
      , (U, 270), (R, 270), (U, 90), (R, 90)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, 270), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, 90), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, 180), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      , (U, 270), (R, 270), (U, 90), (R, 90)
      , (U, 90), (F, 90), (U, 270), (F, 270)
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 270), (R, 270), (U, 90), (R, 90)
      , (U, 90), (F, 90), (U, 270), (F, 270)
      ] Refl Refl
  , MkEdgeRow (R, B)
      [ (U, 90), (R, 90), (U, 270), (R, 270)
      , (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 270), (R, 270), (U, 90), (R, 90)
      , (U, 90), (F, 90), (U, 270), (F, 270)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270), (U, 270), (R, 270), (U, 90)
      , (R, 90)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, 180), (U, 90), (F, 90), (U, 270)
      , (F, 270), (U, 270), (R, 270), (U, 90)
      , (R, 90)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 90), (F, 90), (U, 270), (F, 270)
      , (U, 270), (R, 270), (U, 90), (R, 90)
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 270), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  , MkEdgeRow (B, L)
      [ (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 270), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  , MkEdgeRow (B, R)
      [ (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      , (U, 90), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  , MkEdgeRow (R, F)
      [ (U, 270), (R, 270), (U, 90), (R, 90)
      , (U, 90), (F, 90), (U, 270), (F, 270)
      , (U, 180), (U, 270), (R, 270), (U, 90)
      , (R, 90), (U, 90), (F, 90), (U, 270)
      , (F, 270)
      ] Refl Refl
  ]

||| 青と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
backRightEdge : List (EdgeRow 9 (B, R))
backRightEdge =
  [ MkEdgeRow (B, R) [] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, 90), (R, 90), (U, 270), (R, 270)
      , (U, 270), (B, 270), (U, 90), (B, 90)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, 270), (U, 270), (B, 270), (U, 90)
      , (B, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, 90), (U, 270), (B, 270), (U, 90)
      , (B, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, 180), (U, 270), (B, 270), (U, 90)
      , (B, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270), (U, 270), (B, 270), (U, 90)
      , (B, 90)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, 180), (U, 90), (R, 90), (U, 270)
      , (R, 270), (U, 270), (B, 270), (U, 90)
      , (B, 90)
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 270), (U, 270), (B, 270), (U, 90)
      , (B, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270)
      ] Refl Refl
  , MkEdgeRow (B, L)
      [ (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 90), (U, 270), (B, 270), (U, 90)
      , (B, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270)
      ] Refl Refl
  , MkEdgeRow (R, B)
      [ (U, 270), (B, 270), (U, 90), (B, 90)
      , (U, 90), (R, 90), (U, 270), (R, 270)
      , (U, 180), (U, 270), (B, 270), (U, 90)
      , (B, 90), (U, 90), (R, 90), (U, 270)
      , (R, 270)
      ] Refl Refl
  ]

||| 青と赤のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
backLeftEdge : List (EdgeRow 10 (B, L))
backLeftEdge =
  [ MkEdgeRow (B, L) [] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 270), (L, 270), (U, 90), (L, 90)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, 270), (U, 270), (L, 270), (U, 90)
      , (L, 90), (U, 90), (B, 90), (U, 270)
      , (B, 270)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, 90), (U, 270), (L, 270), (U, 90)
      , (L, 90), (U, 90), (B, 90), (U, 270)
      , (B, 270)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, 180), (U, 270), (L, 270), (U, 90)
      , (L, 90), (U, 90), (B, 90), (U, 270)
      , (B, 270)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, 90), (U, 90), (B, 90), (U, 270)
      , (B, 270), (U, 270), (L, 270), (U, 90)
      , (L, 90)
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, 180), (U, 90), (B, 90), (U, 270)
      , (B, 270), (U, 270), (L, 270), (U, 90)
      , (L, 90)
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 90), (U, 270), (L, 270), (U, 90)
      , (L, 90), (U, 90), (B, 90), (U, 270)
      , (B, 270)
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ (U, 270), (L, 270), (U, 90), (L, 90)
      , (U, 90), (B, 90), (U, 270), (B, 270)
      , (U, 180), (U, 270), (L, 270), (U, 90)
      , (L, 90), (U, 90), (B, 90), (U, 270)
      , (B, 270)
      ] Refl Refl
  ]

||| 緑と赤のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
frontLeftEdge : List (EdgeRow 11 (F, L))
frontLeftEdge =
  [ MkEdgeRow (F, L) [] Refl Refl
  , MkEdgeRow (U, L)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 270), (F, 270), (U, 90), (F, 90)
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ (U, 270), (U, 270), (F, 270), (U, 90)
      , (F, 90), (U, 90), (L, 90), (U, 270)
      , (L, 270)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (U, 90), (U, 270), (F, 270), (U, 90)
      , (F, 90), (U, 90), (L, 90), (U, 270)
      , (L, 270)
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ (U, 180), (U, 270), (F, 270), (U, 90)
      , (F, 90), (U, 90), (L, 90), (U, 270)
      , (L, 270)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (U, 270), (U, 90), (L, 90), (U, 270)
      , (L, 270), (U, 270), (F, 270), (U, 90)
      , (F, 90)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (U, 90), (U, 90), (L, 90), (U, 270)
      , (L, 270), (U, 270), (F, 270), (U, 90)
      , (F, 90)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (U, 180), (U, 90), (L, 90), (U, 270)
      , (L, 270), (U, 270), (F, 270), (U, 90)
      , (F, 90)
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ (U, 270), (F, 270), (U, 90), (F, 90)
      , (U, 90), (L, 90), (U, 270), (L, 270)
      , (U, 180), (U, 270), (F, 270), (U, 90)
      , (F, 90), (U, 90), (L, 90), (U, 270)
      , (L, 270)
      ] Refl Refl
  ]

||| 黄と緑のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
upFrontEdge : List (EdgeRow 12 (U, F))
upFrontEdge =
  [ MkEdgeRow (U, F) [] Refl Refl
  , MkEdgeRow (U, R) [(U, 270)] Refl Refl
  , MkEdgeRow (U, L) [(U, 90)] Refl Refl
  , MkEdgeRow (U, B) [(U, 180)] Refl Refl
  , MkEdgeRow (B, U)
      [ (F, 270), (R, 270), (U, 270), (R, 90)
      , (U, 90), (F, 90)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (L, 270), (F, 270), (U, 270), (F, 90)
      , (U, 90), (L, 90)
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ (F, 270), (R, 270), (U, 270), (R, 90)
      , (U, 90), (F, 90), (U, 270)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (L, 270), (F, 270), (U, 270), (F, 90)
      , (U, 90), (L, 90), (U, 90)
      ] Refl Refl
  ]

||| 黄と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
upRightEdge : List (EdgeRow 13 (U, R))
upRightEdge =
  [ MkEdgeRow (U, R) [] Refl Refl
  , MkEdgeRow (L, U)
      [ (R, 270), (B, 270), (U, 270), (B, 90)
      , (U, 90), (R, 90)
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ (R, 270), (U, 270), (R, 90), (U, 270)
      , (R, 270), (U, 180), (R, 90)
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ (L, 270), (F, 270), (U, 270), (F, 90)
      , (U, 90), (L, 90), (U, 270)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (R, 270), (B, 270), (U, 270), (B, 90)
      , (U, 90), (R, 90), (R, 270), (B, 270)
      , (U, 270), (B, 90), (U, 90), (R, 90)
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ (R, 270), (B, 270), (U, 270), (B, 90)
      , (U, 90), (R, 90), (L, 270), (F, 270)
      , (U, 270), (F, 90), (U, 90), (L, 90)
      , (U, 270)
      ] Refl Refl
  ]

||| 黄と青のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
upBackEdge : List (EdgeRow 14 (U, B))
upBackEdge =
  [ MkEdgeRow (U, B) [] Refl Refl
  , MkEdgeRow (U, L)
      [ (F, 270), (U, 270), (F, 90), (U, 270)
      , (F, 270), (U, 180), (F, 90), (U, 270)
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ (R, 270), (U, 270), (R, 90), (U, 270)
      , (R, 270), (U, 180), (R, 90), (L, 270)
      , (F, 270), (U, 270), (F, 90), (U, 90)
      , (L, 90), (U, 270)
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ (L, 270), (U, 270), (L, 90), (U, 270)
      , (L, 270), (U, 180), (L, 90), (F, 270)
      , (R, 270), (U, 270), (R, 90), (U, 90)
      , (F, 90), (U, 180)
      ] Refl Refl
  ]

||| 黄と赤のエッジピースの表。(L, U) の状態は WellFormed の evenEdgeSwaps により起きないので、
||| aligned の状態の 1 行だけを載せる
public export
upLeftEdge : List (EdgeRow 15 (U, L))
upLeftEdge =
  [ MkEdgeRow (U, L) [] Refl Refl
  ]

||| 黄と橙と緑のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
upRightFrontCorner : List (CornerRow 16 (U, R, F))
upRightFrontCorner =
  [ MkCornerRow (U, R, F) [] Refl Refl
  , MkCornerRow (L, U, F)
      [ (U, 270), (B, 270), (U, 90), (F, 90)
      , (U, 270), (B, 90), (U, 90), (F, 270)
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ (U, 270), (F, 270), (U, 90), (B, 90)
      , (U, 270), (F, 90), (U, 90), (B, 270)
      ] Refl Refl
  , MkCornerRow (L, B, U)
      [ (F, 90), (U, 270), (B, 270), (U, 90)
      , (F, 270), (U, 270), (B, 90), (U, 90)
      ] Refl Refl
  , MkCornerRow (B, R, U)
      [ (R, 90), (U, 270), (L, 270), (U, 90)
      , (R, 270), (U, 270), (L, 90), (U, 90)
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ (L, 90), (U, 270), (R, 270), (U, 90)
      , (L, 270), (U, 270), (R, 90), (U, 90)
      , (U, 270), (B, 270), (U, 90), (F, 90)
      , (U, 270), (B, 90), (U, 90), (F, 270)
      ] Refl Refl
  , MkCornerRow (R, F, U)
      [ (U, 270), (B, 270), (U, 90), (F, 90)
      , (U, 270), (B, 90), (U, 90), (F, 270)
      , (U, 270), (F, 270), (U, 90), (B, 90)
      , (U, 270), (F, 90), (U, 90), (B, 270)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (L, 90), (U, 270), (R, 270), (U, 90)
      , (L, 270), (U, 270), (R, 90), (U, 90)
      , (U, 270), (F, 270), (U, 90), (B, 90)
      , (U, 270), (F, 90), (U, 90), (B, 270)
      ] Refl Refl
  , MkCornerRow (F, U, R)
      [ (B, 90), (U, 270), (F, 270), (U, 90)
      , (B, 270), (U, 270), (F, 90), (U, 90)
      , (F, 90), (U, 270), (B, 270), (U, 90)
      , (F, 270), (U, 270), (B, 90), (U, 90)
      ] Refl Refl
  , MkCornerRow (F, L, U)
      [ (F, 270), (R, 270), (U, 270), (R, 90)
      , (U, 90), (F, 90), (F, 270), (R, 270)
      , (U, 270), (R, 90), (U, 90), (F, 90)
      , (F, 270), (R, 270), (U, 270), (R, 90)
      , (U, 90), (F, 90)
      ] Refl Refl
  , MkCornerRow (R, U, B)
      [ (R, 270), (B, 270), (U, 270), (B, 90)
      , (U, 90), (R, 90), (R, 270), (B, 270)
      , (U, 270), (B, 90), (U, 90), (R, 90)
      , (R, 270), (B, 270), (U, 270), (B, 90)
      , (U, 90), (R, 90)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (R, 270), (U, 270), (R, 90), (U, 270)
      , (R, 270), (U, 180), (R, 90), (R, 270)
      , (U, 270), (R, 90), (U, 270), (R, 270)
      , (U, 180), (R, 90), (R, 270), (U, 270)
      , (R, 90), (U, 270), (R, 270), (U, 180)
      , (R, 90)
      ] Refl Refl
  ]

||| 黄と青と橙のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる
public export
upBackRightCorner : List (CornerRow 17 (U, B, R))
upBackRightCorner =
  [ MkCornerRow (U, B, R) [] Refl Refl
  , MkCornerRow (L, U, F)
      [ (U, 270), (R, 270), (U, 90), (L, 90)
      , (U, 270), (R, 90), (U, 90), (L, 270)
      ] Refl Refl
  , MkCornerRow (L, B, U)
      [ (L, 90), (U, 270), (R, 270), (U, 90)
      , (L, 270), (U, 270), (R, 90), (U, 90)
      ] Refl Refl
  , MkCornerRow (F, L, U)
      [ (R, 90), (U, 270), (L, 270), (U, 90)
      , (R, 270), (U, 270), (L, 90), (U, 90)
      , (U, 270), (B, 270), (U, 90), (F, 90)
      , (U, 270), (B, 90), (U, 90), (F, 270)
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ (F, 90), (U, 270), (B, 270), (U, 90)
      , (F, 270), (U, 270), (B, 90), (U, 90)
      , (U, 270), (L, 270), (U, 90), (R, 90)
      , (U, 270), (L, 90), (U, 90), (R, 270)
      ] Refl Refl
  , MkCornerRow (B, R, U)
      [ (F, 90), (U, 270), (B, 270), (U, 90)
      , (F, 270), (U, 270), (B, 90), (U, 90)
      , (U, 270), (L, 270), (U, 90), (R, 90)
      , (U, 270), (L, 90), (U, 90), (R, 270)
      , (U, 270), (R, 270), (U, 90), (L, 90)
      , (U, 270), (R, 90), (U, 90), (L, 270)
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ (U, 270), (F, 270), (U, 90), (B, 90)
      , (U, 270), (F, 90), (U, 90), (B, 270)
      , (R, 90), (U, 270), (L, 270), (U, 90)
      , (R, 270), (U, 270), (L, 90), (U, 90)
      , (U, 270), (R, 270), (U, 90), (L, 90)
      , (U, 270), (R, 90), (U, 90), (L, 270)
      ] Refl Refl
  , MkCornerRow (R, U, B)
      [ (L, 90), (U, 270), (R, 270), (U, 90)
      , (L, 270), (U, 270), (R, 90), (U, 90)
      , (R, 90), (U, 270), (L, 270), (U, 90)
      , (R, 270), (U, 270), (L, 90), (U, 90)
      , (U, 270), (B, 270), (U, 90), (F, 90)
      , (U, 270), (B, 90), (U, 90), (F, 270)
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ (B, 270), (U, 270), (B, 90), (U, 270)
      , (B, 270), (U, 180), (B, 90), (F, 90)
      , (U, 270), (B, 270), (U, 90), (F, 270)
      , (U, 270), (B, 90), (U, 90), (B, 270)
      , (U, 270), (B, 90), (U, 270), (B, 270)
      , (U, 180), (B, 90), (B, 270), (U, 270)
      , (B, 90), (U, 270), (B, 270), (U, 180)
      , (B, 90)
      ] Refl Refl
  ]

||| 黄と赤と青のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする手を 1 行ずつ載せる。
||| このピースが黄と緑と赤のコーナーピースの場所にある状態は、WellFormed の evenPieceSwaps により起きないので載せない
public export
upLeftBackCorner : List (CornerRow 18 (U, L, B))
upLeftBackCorner =
  [ MkCornerRow (U, L, B) [] Refl Refl
  , MkCornerRow (L, B, U)
      [ (R, 90), (U, 270), (L, 270), (U, 90)
      , (R, 270), (U, 270), (L, 90), (U, 90)
      , (U, 270), (F, 270), (U, 90), (B, 90)
      , (U, 270), (F, 90), (U, 90), (B, 270)
      , (U, 270), (B, 270), (U, 90), (F, 90)
      , (U, 270), (B, 90), (U, 90), (F, 270)
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ (F, 90), (U, 270), (B, 270), (U, 90)
      , (F, 270), (U, 270), (B, 90), (U, 90)
      , (B, 90), (U, 270), (F, 270), (U, 90)
      , (B, 270), (U, 270), (F, 90), (U, 90)
      , (U, 270), (L, 270), (U, 90), (R, 90)
      , (U, 270), (L, 90), (U, 90), (R, 270)
      ] Refl Refl
  ]

||| 黄と緑と赤のコーナーピースの表。(F, L, U) と (L, U, F) の状態は WellFormed の twistsDivisible により起きないので、
||| aligned の状態の 1 行だけを載せる
public export
upFrontLeftCorner : List (CornerRow 19 (U, F, L))
upFrontLeftCorner =
  [ MkCornerRow (U, F, L) [] Refl Refl
  ]
