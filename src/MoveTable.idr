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

||| aligned な piece が、moves の回転を先頭から順に行ったあとも aligned のままかどうか
public export
keepsAligned : (moves : List Move) -> Piece -> Bool
keepsAligned moves (Edge edge)     = run moves (index (edgeIndex edge) solved.edges) == index (edgeIndex edge) solved.edges
keepsAligned moves (Corner corner) = run moves (index (cornerIndex corner) solved.corners) == index (cornerIndex corner) solved.corners

||| エッジピースの表の 1 行。solvingOrder の先頭から n 個のピースが aligned で、次のエッジピースの状態が
||| state のときに使う。moves の回転を先頭から順に行うと、そのピースも aligned になり、先頭の n 個は aligned のままである。
public export
record EdgeRow (n : Nat) (goal : EdgeState) where
  constructor MkEdgeRow
  state : EdgeState
  moves : List Move
  ||| 状態が state のピースは、moves の回転を先頭から順に行うと goal になる
  0 solves : run moves state = goal
  ||| moves の回転を先頭から順に行っても、solvingOrder の先頭から n 個のピースは aligned のままである
  0 keeps : all (keepsAligned moves) (take n MoveTable.solvingOrder) = True

||| コーナーピースの表の 1 行。solvingOrder の先頭から n 個のピースが aligned で、次のコーナーピースの状態が
||| state のときに使う。moves の回転を先頭から順に行うと、そのピースも aligned になり、先頭の n 個は aligned のままである。
public export
record CornerRow (n : Nat) (goal : CornerState) where
  constructor MkCornerRow
  state : CornerState
  moves : List Move
  ||| 状態が state のピースは、moves の回転を先頭から順に行うと goal になる
  0 solves : run moves state = goal
  ||| moves の回転を先頭から順に行っても、solvingOrder の先頭から n 個のピースは aligned のままである
  0 keeps : all (keepsAligned moves) (take n MoveTable.solvingOrder) = True

||| 白と緑のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontEdge : List (EdgeRow 0 (D, F))
downFrontEdge =
  [ MkEdgeRow (D, F) [] Refl Refl
  , MkEdgeRow (D, L) [D] Refl Refl
  , MkEdgeRow (D, R) [D'] Refl Refl
  , MkEdgeRow (D, B) [D2] Refl Refl
  , MkEdgeRow (R, F) [F] Refl Refl
  , MkEdgeRow (L, F) [F'] Refl Refl
  , MkEdgeRow (U, F) [F2] Refl Refl
  , MkEdgeRow (F, L) [L, D] Refl Refl
  , MkEdgeRow (B, L) [L', D] Refl Refl
  , MkEdgeRow (U, L) [L2, D] Refl Refl
  , MkEdgeRow (B, R) [R, D'] Refl Refl
  , MkEdgeRow (F, R) [R', D'] Refl Refl
  , MkEdgeRow (U, R) [R2, D'] Refl Refl
  , MkEdgeRow (L, B) [B, D2] Refl Refl
  , MkEdgeRow (R, B) [B', D2] Refl Refl
  , MkEdgeRow (U, B) [B2, D2] Refl Refl
  , MkEdgeRow (R, D) [R, F] Refl Refl
  , MkEdgeRow (R, U) [R', F] Refl Refl
  , MkEdgeRow (L, U) [L, F'] Refl Refl
  , MkEdgeRow (L, D) [L', F'] Refl Refl
  , MkEdgeRow (F, D) [F, L, D] Refl Refl
  , MkEdgeRow (F, U) [F', L, D] Refl Refl
  , MkEdgeRow (B, U) [B, L', D] Refl Refl
  , MkEdgeRow (B, D) [B', L', D] Refl Refl
  ]

||| 白と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightEdge : List (EdgeRow 1 (D, R))
downRightEdge =
  [ MkEdgeRow (D, R) [] Refl Refl
  , MkEdgeRow (B, R) [R] Refl Refl
  , MkEdgeRow (F, R) [R'] Refl Refl
  , MkEdgeRow (U, R) [R2] Refl Refl
  , MkEdgeRow (B, D) [B, R] Refl Refl
  , MkEdgeRow (B, U) [B', R] Refl Refl
  , MkEdgeRow (B, L) [B2, R] Refl Refl
  , MkEdgeRow (U, B) [U, R2] Refl Refl
  , MkEdgeRow (U, F) [U', R2] Refl Refl
  , MkEdgeRow (U, L) [U2, R2] Refl Refl
  , MkEdgeRow (L, U) [U, B', R] Refl Refl
  , MkEdgeRow (R, U) [U', B', R] Refl Refl
  , MkEdgeRow (F, U) [U2, B', R] Refl Refl
  , MkEdgeRow (D, L) [L, B2, R] Refl Refl
  , MkEdgeRow (F, L) [L2, B2, R] Refl Refl
  , MkEdgeRow (R, B) [B, U, R2] Refl Refl
  , MkEdgeRow (L, B) [B', U, R2] Refl Refl
  , MkEdgeRow (D, B) [B2, U, R2] Refl Refl
  , MkEdgeRow (R, F) [D', F, D] Refl Refl
  , MkEdgeRow (L, F) [D', F', D] Refl Refl
  , MkEdgeRow (L, D) [D', B, D, R] Refl Refl
  , MkEdgeRow (R, D) [D, B, D', R] Refl Refl
  ]

||| 白と青のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackEdge : List (EdgeRow 2 (D, B))
downBackEdge =
  [ MkEdgeRow (D, B) [] Refl Refl
  , MkEdgeRow (L, B) [B] Refl Refl
  , MkEdgeRow (R, B) [B'] Refl Refl
  , MkEdgeRow (U, B) [B2] Refl Refl
  , MkEdgeRow (L, D) [L, B] Refl Refl
  , MkEdgeRow (L, U) [L', B] Refl Refl
  , MkEdgeRow (L, F) [L2, B] Refl Refl
  , MkEdgeRow (U, L) [U, B2] Refl Refl
  , MkEdgeRow (U, R) [U', B2] Refl Refl
  , MkEdgeRow (U, F) [U2, B2] Refl Refl
  , MkEdgeRow (R, U) [R, B', R'] Refl Refl
  , MkEdgeRow (R, F) [R2, B', R2] Refl Refl
  , MkEdgeRow (B, R) [D', R, D] Refl Refl
  , MkEdgeRow (F, R) [D', R', D] Refl Refl
  , MkEdgeRow (F, L) [D, L, D'] Refl Refl
  , MkEdgeRow (B, L) [D, L', D'] Refl Refl
  , MkEdgeRow (F, U) [U, L', B] Refl Refl
  , MkEdgeRow (B, U) [U', L', B] Refl Refl
  , MkEdgeRow (D, L) [L2, U, B2] Refl Refl
  , MkEdgeRow (B, D) [B, D', R, D] Refl Refl
  ]

||| 白と赤のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftEdge : List (EdgeRow 3 (D, L))
downLeftEdge =
  [ MkEdgeRow (D, L) [] Refl Refl
  , MkEdgeRow (F, L) [L] Refl Refl
  , MkEdgeRow (B, L) [L'] Refl Refl
  , MkEdgeRow (U, L) [L2] Refl Refl
  , MkEdgeRow (U, F) [U, L2] Refl Refl
  , MkEdgeRow (U, B) [U', L2] Refl Refl
  , MkEdgeRow (U, R) [U2, L2] Refl Refl
  , MkEdgeRow (L, B) [D', B, D] Refl Refl
  , MkEdgeRow (R, B) [D', B', D] Refl Refl
  , MkEdgeRow (R, F) [D, F, D'] Refl Refl
  , MkEdgeRow (L, F) [D, F', D'] Refl Refl
  , MkEdgeRow (B, R) [D2, R, D2] Refl Refl
  , MkEdgeRow (F, R) [D2, R', D2] Refl Refl
  , MkEdgeRow (F, U) [F', L, F] Refl Refl
  , MkEdgeRow (B, U) [B, L', B'] Refl Refl
  , MkEdgeRow (L, D) [D, F, D', L] Refl Refl
  , MkEdgeRow (R, U) [F, U, F', L] Refl Refl
  , MkEdgeRow (L, U) [F, U', F', L] Refl Refl
  ]

||| 白と緑と橙のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontRightCorner : List (CornerRow 4 (D, F, R))
downFrontRightCorner =
  [ MkCornerRow (D, F, R) [] Refl Refl
  , MkCornerRow (R, F, U) [R, U, R'] Refl Refl
  , MkCornerRow (L, U, F) [R, U', R'] Refl Refl
  , MkCornerRow (B, R, U) [F', U, F] Refl Refl
  , MkCornerRow (F, U, R) [F', U', F] Refl Refl
  , MkCornerRow (F, L, U) [U', R, U, R'] Refl Refl
  , MkCornerRow (L, B, U) [U2, R, U, R'] Refl Refl
  , MkCornerRow (B, U, L)
      [ R, U, R', R, U, R'
      ] Refl Refl
  , MkCornerRow (B, D, R)
      [ B, U, B', R, U, R'
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ L, U', L', R, U, R'
      ] Refl Refl
  , MkCornerRow (R, D, F)
      [ F', U, F, R, U, R'
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ L', U', L, R, U, R'
      ] Refl Refl
  , MkCornerRow (R, U, B) [U2, R, U', R'] Refl Refl
  , MkCornerRow (U, B, R)
      [ F, U, F', R, U', R'
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ F, U', F', R, U', R'
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ B', U', B, R, U', R'
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ L, U, L', F', U, F
      ] Refl Refl
  , MkCornerRow (D, R, B)
      [ B, U', B', F', U, F
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ F, U', F', F', U, F
      ] Refl Refl
  , MkCornerRow (F, R, D)
      [ R, U', R', F', U', F
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ L', U, L, U', R, U, R'
      ] Refl Refl
  , MkCornerRow (D, B, L)
      [ B', U', B, U', R, U, R'
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ R, U', R', U2, R, U, R'
      ] Refl Refl
  , MkCornerRow (R, B, D)
      [ R', U', R, R, U, R', R, U
      , R'
      ] Refl Refl
  ]

||| 白と橙と青のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightBackCorner : List (CornerRow 5 (D, R, B))
downRightBackCorner =
  [ MkCornerRow (D, R, B) [] Refl Refl
  , MkCornerRow (B, R, U) [B, U, B'] Refl Refl
  , MkCornerRow (F, U, R) [B, U', B'] Refl Refl
  , MkCornerRow (L, B, U) [R', U, R] Refl Refl
  , MkCornerRow (R, U, B) [R', U', R] Refl Refl
  , MkCornerRow (R, F, U) [U', B, U, B'] Refl Refl
  , MkCornerRow (F, L, U) [U2, B, U, B'] Refl Refl
  , MkCornerRow (L, U, F)
      [ B, U, B', B, U, B'
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ L, U, L', B, U, B'
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ F, U', F', B, U, B'
      ] Refl Refl
  , MkCornerRow (B, D, R)
      [ R', U, R, B, U, B'
      ] Refl Refl
  , MkCornerRow (B, U, L) [U2, B, U', B'] Refl Refl
  , MkCornerRow (U, L, B)
      [ B', U, B, B, U', B'
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ L', U', L, B, U', B'
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ F, U, F', R', U, R
      ] Refl Refl
  , MkCornerRow (D, B, L)
      [ L, U', L', R', U, R
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ B', U', B, R', U, R
      ] Refl Refl
  , MkCornerRow (R, B, D)
      [ B, U', B', R', U', R
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ L', U', L, U', B, U, B'
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ B, U', B', U2, B, U, B'
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ B', U', B, B, U, B', B, U
      , B'
      ] Refl Refl
  ]

||| 白と青と赤のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackLeftCorner : List (CornerRow 6 (D, B, L))
downBackLeftCorner =
  [ MkCornerRow (D, B, L) [] Refl Refl
  , MkCornerRow (L, B, U) [L, U, L'] Refl Refl
  , MkCornerRow (R, U, B) [L, U', L'] Refl Refl
  , MkCornerRow (F, L, U) [B', U, B] Refl Refl
  , MkCornerRow (B, U, L) [B', U', B] Refl Refl
  , MkCornerRow (B, R, U) [U', L, U, L'] Refl Refl
  , MkCornerRow (R, F, U) [U2, L, U, L'] Refl Refl
  , MkCornerRow (F, U, R)
      [ L, U, L', L, U, L'
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ F, U, F', L, U, L'
      ] Refl Refl
  , MkCornerRow (L, D, B)
      [ B', U, B, L, U, L'
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ B', U', B, L, U, L'
      ] Refl Refl
  , MkCornerRow (L, U, F) [U2, L, U', L'] Refl Refl
  , MkCornerRow (U, F, L)
      [ L', U, L, L, U', L'
      ] Refl Refl
  , MkCornerRow (D, L, F)
      [ F, U', F', B', U, B
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ L', U', L, B', U, B
      ] Refl Refl
  , MkCornerRow (B, L, D)
      [ L, U', L', B', U', B
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ L, U', L', U2, L, U, L'
      ] Refl Refl
  , MkCornerRow (L, F, D)
      [ L', U', L, L, U, L', L, U
      , L'
      ] Refl Refl
  ]

||| 白と赤と緑のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftFrontCorner : List (CornerRow 7 (D, L, F))
downLeftFrontCorner =
  [ MkCornerRow (D, L, F) [] Refl Refl
  , MkCornerRow (F, L, U) [F, U, F'] Refl Refl
  , MkCornerRow (B, U, L) [F, U', F'] Refl Refl
  , MkCornerRow (R, F, U) [L', U, L] Refl Refl
  , MkCornerRow (L, U, F) [L', U', L] Refl Refl
  , MkCornerRow (L, B, U) [U', F, U, F'] Refl Refl
  , MkCornerRow (B, R, U) [U2, F, U, F'] Refl Refl
  , MkCornerRow (R, U, B)
      [ F, U, F', F, U, F'
      ] Refl Refl
  , MkCornerRow (F, D, L)
      [ L', U, L, F, U, F'
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ L', U', L, F, U, F'
      ] Refl Refl
  , MkCornerRow (F, U, R) [U2, F, U', F'] Refl Refl
  , MkCornerRow (L, F, D)
      [ F, U', F', L', U', L
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ F', U', F, L', U, L, R, U
      , R'
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ F, U', F', U2, F, U, F'
      ] Refl Refl
  , MkCornerRow (U, R, F)
      [ L', U, L, L', U, L, F, U
      , F'
      ] Refl Refl
  ]

||| 緑と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontRightEdge : List (EdgeRow 8 (F, R))
frontRightEdge =
  [ MkEdgeRow (F, R) [] Refl Refl
  , MkEdgeRow (F, U)
      [ U, R, U', R', U', F', U, F
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ U', F', U, F, U, R, U', R'
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ U, U, R, U', R', U', F', U
      , F
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ U', U, R, U', R', U', F', U
      , F
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ U2, U, R, U', R', U', F', U
      , F
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ U, B, U', B', U', R', U, R
      , U, R, U', R', U', F', U, F
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ U, L, U', L', U', B', U, B
      , U, R, U', R', U', F', U, F
      ] Refl Refl
  , MkEdgeRow (R, B)
      [ U', R', U, R, U, B, U', B'
      , U, R, U', R', U', F', U, F
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ U', U', F', U, F, U, R, U'
      , R'
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ U2, U', F', U, F, U, R, U'
      , R'
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ U, F, U', F', U', L', U, L
      , U', F', U, F, U, R, U', R'
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ U, F, U', F', U', L', U, L
      , U, U, R, U', R', U', F', U
      , F
      ] Refl Refl
  , MkEdgeRow (B, L)
      [ U', B', U, B, U, L, U', L'
      , U, U, R, U', R', U', F', U
      , F
      ] Refl Refl
  , MkEdgeRow (B, R)
      [ U, B, U', B', U', R', U, R
      , U', U, R, U', R', U', F', U
      , F
      ] Refl Refl
  , MkEdgeRow (R, F)
      [ U, R, U', R', U', F', U, F
      , U2, U, R, U', R', U', F', U
      , F
      ] Refl Refl
  ]

||| 青と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backRightEdge : List (EdgeRow 9 (B, R))
backRightEdge =
  [ MkEdgeRow (B, R) [] Refl Refl
  , MkEdgeRow (U, R)
      [ U, B, U', B', U', R', U, R
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ U', R', U, R, U, B, U', B'
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ U, U, B, U', B', U', R', U
      , R
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ U', U, B, U', B', U', R', U
      , R
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ U2, U, B, U', B', U', R', U
      , R
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ U, L, U', L', U', B', U, B
      , U, B, U', B', U', R', U, R
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ U, F, U', F', U', L', U, L
      , U, B, U', B', U', R', U, R
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ U', B', U, B, U, L, U', L'
      , U, B, U', B', U', R', U, R
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ U', U', R', U, R, U, B, U'
      , B'
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ U2, U', R', U, R, U, B, U'
      , B'
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ U', L', U, L, U, F, U', F'
      , U, U, B, U', B', U', R', U
      , R
      ] Refl Refl
  , MkEdgeRow (B, L)
      [ U, L, U', L', U', B', U, B
      , U', U, B, U', B', U', R', U
      , R
      ] Refl Refl
  , MkEdgeRow (R, B)
      [ U, B, U', B', U', R', U, R
      , U2, U, B, U', B', U', R', U
      , R
      ] Refl Refl
  ]

||| 青と赤のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backLeftEdge : List (EdgeRow 10 (B, L))
backLeftEdge =
  [ MkEdgeRow (B, L) [] Refl Refl
  , MkEdgeRow (B, U)
      [ U, L, U', L', U', B', U, B
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ U', B', U, B, U, L, U', L'
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ U, U, L, U', L', U', B', U
      , B
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ U', U, L, U', L', U', B', U
      , B
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ U2, U, L, U', L', U', B', U
      , B
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ U, F, U', F', U', L', U, L
      , U, L, U', L', U', B', U, B
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ U', L', U, L, U, F, U', F'
      , U, L, U', L', U', B', U, B
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ U', U', B', U, B, U, L, U'
      , L'
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ U2, U', B', U, B, U, L, U'
      , L'
      ] Refl Refl
  , MkEdgeRow (F, L)
      [ U, F, U', F', U', L', U, L
      , U', U, L, U', L', U', B', U
      , B
      ] Refl Refl
  , MkEdgeRow (L, B)
      [ U, L, U', L', U', B', U, B
      , U2, U, L, U', L', U', B', U
      , B
      ] Refl Refl
  ]

||| 緑と赤のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontLeftEdge : List (EdgeRow 11 (F, L))
frontLeftEdge =
  [ MkEdgeRow (F, L) [] Refl Refl
  , MkEdgeRow (U, L)
      [ U, F, U', F', U', L', U, L
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ U', L', U, L, U, F, U', F'
      ] Refl Refl
  , MkEdgeRow (U, F)
      [ U, U, F, U', F', U', L', U
      , L
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ U', U, F, U', F', U', L', U
      , L
      ] Refl Refl
  , MkEdgeRow (U, R)
      [ U2, U, F, U', F', U', L', U
      , L
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ U, U', L', U, L, U, F, U'
      , F'
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ U', U', L', U, L, U, F, U'
      , F'
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ U2, U', L', U, L, U, F, U'
      , F'
      ] Refl Refl
  , MkEdgeRow (L, F)
      [ U, F, U', F', U', L', U, L
      , U2, U, F, U', F', U', L', U
      , L
      ] Refl Refl
  ]

||| 黄と緑のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upFrontEdge : List (EdgeRow 12 (U, F))
upFrontEdge =
  [ MkEdgeRow (U, F) [] Refl Refl
  , MkEdgeRow (U, R) [U] Refl Refl
  , MkEdgeRow (U, L) [U'] Refl Refl
  , MkEdgeRow (U, B) [U2] Refl Refl
  , MkEdgeRow (B, U)
      [ F, R, U, R', U', F'
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ L, F, U, F', U', L'
      ] Refl Refl
  , MkEdgeRow (F, U)
      [ F, R, U, R', U', F', U
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ L, F, U, F', U', L', U'
      ] Refl Refl
  ]

||| 黄と橙のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightEdge : List (EdgeRow 13 (U, R))
upRightEdge =
  [ MkEdgeRow (U, R) [] Refl Refl
  , MkEdgeRow (L, U)
      [ R, B, U, B', U', R'
      ] Refl Refl
  , MkEdgeRow (U, L)
      [ R, U, R', U, R, U2, R'
      ] Refl Refl
  , MkEdgeRow (U, B)
      [ L, F, U, F', U', L', U
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ R, B, U, B', U', R', R, B
      , U, B', U', R'
      ] Refl Refl
  , MkEdgeRow (R, U)
      [ R, B, U, B', U', R', L, F
      , U, F', U', L', U
      ] Refl Refl
  ]

||| 黄と青のエッジピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackEdge : List (EdgeRow 14 (U, B))
upBackEdge =
  [ MkEdgeRow (U, B) [] Refl Refl
  , MkEdgeRow (U, L)
      [ F, U, F', U, F, U2, F', U
      ] Refl Refl
  , MkEdgeRow (L, U)
      [ R, U, R', U, R, U2, R', L
      , F, U, F', U', L', U
      ] Refl Refl
  , MkEdgeRow (B, U)
      [ L, U, L', U, L, U2, L', F
      , R, U, R', U', F', U2
      ] Refl Refl
  ]

||| 黄と赤のエッジピースの表。(L, U) の状態は WellFormed の evenEdgeSwaps により起きないので、
||| aligned の状態の 1 行だけを載せる
public export
upLeftEdge : List (EdgeRow 15 (U, L))
upLeftEdge =
  [ MkEdgeRow (U, L) [] Refl Refl
  ]

||| 黄と橙と緑のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightFrontCorner : List (CornerRow 16 (U, R, F))
upRightFrontCorner =
  [ MkCornerRow (U, R, F) [] Refl Refl
  , MkCornerRow (L, U, F)
      [ U, B, U', F', U, B', U', F
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ U, F, U', B', U, F', U', B
      ] Refl Refl
  , MkCornerRow (L, B, U)
      [ F', U, B, U', F, U, B', U'
      ] Refl Refl
  , MkCornerRow (B, R, U)
      [ R', U, L, U', R, U, L', U'
      ] Refl Refl
  , MkCornerRow (U, B, R)
      [ L', U, R, U', L, U, R', U'
      , U, B, U', F', U, B', U', F
      ] Refl Refl
  , MkCornerRow (R, F, U)
      [ U, B, U', F', U, B', U', F
      , U, F, U', B', U, F', U', B
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ L', U, R, U', L, U, R', U'
      , U, F, U', B', U, F', U', B
      ] Refl Refl
  , MkCornerRow (F, U, R)
      [ B', U, F, U', B, U, F', U'
      , F', U, B, U', F, U, B', U'
      ] Refl Refl
  , MkCornerRow (F, L, U)
      [ F, R, U, R', U', F', F, R
      , U, R', U', F', F, R, U, R'
      , U', F'
      ] Refl Refl
  , MkCornerRow (R, U, B)
      [ R, B, U, B', U', R', R, B
      , U, B', U', R', R, B, U, B'
      , U', R'
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ R, U, R', U, R, U2, R', R
      , U, R', U, R, U2, R', R, U
      , R', U, R, U2, R'
      ] Refl Refl
  ]

||| 黄と青と橙のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackRightCorner : List (CornerRow 17 (U, B, R))
upBackRightCorner =
  [ MkCornerRow (U, B, R) [] Refl Refl
  , MkCornerRow (L, U, F)
      [ U, R, U', L', U, R', U', L
      ] Refl Refl
  , MkCornerRow (L, B, U)
      [ L', U, R, U', L, U, R', U'
      ] Refl Refl
  , MkCornerRow (F, L, U)
      [ R', U, L, U', R, U, L', U'
      , U, B, U', F', U, B', U', F
      ] Refl Refl
  , MkCornerRow (U, L, B)
      [ F', U, B, U', F, U, B', U'
      , U, L, U', R', U, L', U', R
      ] Refl Refl
  , MkCornerRow (B, R, U)
      [ F', U, B, U', F, U, B', U'
      , U, L, U', R', U, L', U', R
      , U, R, U', L', U, R', U', L
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ U, F, U', B', U, F', U', B
      , R', U, L, U', R, U, L', U'
      , U, R, U', L', U, R', U', L
      ] Refl Refl
  , MkCornerRow (R, U, B)
      [ L', U, R, U', L, U, R', U'
      , R', U, L, U', R, U, L', U'
      , U, B, U', F', U, B', U', F
      ] Refl Refl
  , MkCornerRow (U, F, L)
      [ B, U, B', U, B, U2, B', F'
      , U, B, U', F, U, B', U', B
      , U, B', U, B, U2, B', B, U
      , B', U, B, U2, B'
      ] Refl Refl
  ]

||| 黄と赤と青のコーナーピースの表。このピースが取りうる状態ごとに、そのピースを aligned にする回転を 1 行ずつ載せる。
||| このピースが黄と緑と赤のコーナーピースの場所にある状態は、WellFormed の evenPieceSwaps により起きないので載せない
public export
upLeftBackCorner : List (CornerRow 18 (U, L, B))
upLeftBackCorner =
  [ MkCornerRow (U, L, B) [] Refl Refl
  , MkCornerRow (L, B, U)
      [ R', U, L, U', R, U, L', U'
      , U, F, U', B', U, F', U', B
      , U, B, U', F', U, B', U', F
      ] Refl Refl
  , MkCornerRow (B, U, L)
      [ F', U, B, U', F, U, B', U'
      , B', U, F, U', B, U, F', U'
      , U, L, U', R', U, L', U', R
      ] Refl Refl
  ]

||| 黄と緑と赤のコーナーピースの表。(F, L, U) と (L, U, F) の状態は WellFormed の twistsDivisible により起きないので、
||| aligned の状態の 1 行だけを載せる
public export
upFrontLeftCorner : List (CornerRow 19 (U, F, L))
upFrontLeftCorner =
  [ MkCornerRow (U, F, L) [] Refl Refl
  ]
