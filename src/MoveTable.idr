module MoveTable

import public Configuration
import Data.List

%default total

||| エッジピースを aligned にしていく順番。12 個のエッジピースを、すべてのコーナーピースより先に aligned にする
public export
edgeOrder : List EdgePiece
edgeOrder = [DF, DR, DB, DL, FR, BR, BL, FL, UF, UR, UB, UL]

||| コーナーピースを aligned にしていく順番。12 個のエッジピースをすべて aligned にしてから始める
public export
cornerOrder : List CornerPiece
cornerOrder = [DFR, DRB, DBL, DLF, URF, UBR, ULB, UFL]

||| 先頭から n 個のピースが、どれも条件に合うか。n が 12 以下なら、エッジピースの n 個を調べる。
||| 12 を超えたら、エッジピースの 12 個と、コーナーピースの n - 12 個を調べる
public export
holdsOnFirst : (n : Nat) -> (EdgePiece -> Bool) -> (CornerPiece -> Bool) -> Bool
holdsOnFirst n p q = all p (take n MoveTable.edgeOrder) && all q (take (minus n 12) MoveTable.cornerOrder)

||| aligned なピースは、moves の回転を先頭から順に行ったあとも aligned のままか
public export
keepsAligned : Piece piece => (moves : List Move) -> piece -> Bool
keepsAligned moves one = isSameFacing {piece} (run {piece} moves (facingOf one solved)) (facingOf one solved)

||| 表の 1 行。先頭から n 個のピースが aligned で、次のピースの Facing が facing のときに使う。
||| moves の回転を先頭から順に行うと、そのピースも aligned になり、先頭の n 個は aligned のままである。
public export
record Row (piece : Type) {auto p : Piece piece} (n : Nat) (goal : Facing {piece}) where
  constructor MkRow
  facing : Facing {piece}
  moves : List Move
  ||| Facing が facing のピースは、moves の回転を先頭から順に行うと goal になる
  0 solves : run {piece} moves facing = goal
  ||| moves の回転を先頭から順に行っても、先頭から n 個のピースは aligned のままである
  0 keeps : holdsOnFirst n (keepsAligned moves) (keepsAligned moves) = True

||| 白と緑のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontEdge : List (Row EdgePiece 0 (D, F))
downFrontEdge =
  [ MkRow (D, F) [] Refl Refl
  , MkRow (D, R) [D'] Refl Refl
  , MkRow (D, B) [D2] Refl Refl
  , MkRow (D, L) [D] Refl Refl
  , MkRow (R, F) [F] Refl Refl
  , MkRow (L, F) [F'] Refl Refl
  , MkRow (U, F) [F2] Refl Refl
  , MkRow (R, D) [R, F] Refl Refl
  , MkRow (L, D) [L', F'] Refl Refl
  , MkRow (F, R) [R', D'] Refl Refl
  , MkRow (B, R) [R, D'] Refl Refl
  , MkRow (R, B) [B', D2] Refl Refl
  , MkRow (B, L) [L', D] Refl Refl
  , MkRow (L, B) [L2, F'] Refl Refl
  , MkRow (F, L) [L, D] Refl Refl
  , MkRow (U, R) [U, F2] Refl Refl
  , MkRow (R, U) [R', F] Refl Refl
  , MkRow (U, B) [U2, F2] Refl Refl
  , MkRow (U, L) [L2, D] Refl Refl
  , MkRow (L, U) [L, F'] Refl Refl
  , MkRow (F, D) [D', L', F'] Refl Refl
  , MkRow (B, D) [B', L', D] Refl Refl
  , MkRow (F, U) [U, L, F'] Refl Refl
  , MkRow (B, U) [B, L', D] Refl Refl
  ]

||| 白と橙のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightEdge : List (Row EdgePiece 1 (D, R))
downRightEdge =
  [ MkRow (D, R) [] Refl Refl
  , MkRow (F, R) [R'] Refl Refl
  , MkRow (B, R) [R] Refl Refl
  , MkRow (U, R) [R2] Refl Refl
  , MkRow (B, D) [B, R] Refl Refl
  , MkRow (B, L) [B2, R] Refl Refl
  , MkRow (U, F) [U', R2] Refl Refl
  , MkRow (U, B) [U, R2] Refl Refl
  , MkRow (B, U) [B', R] Refl Refl
  , MkRow (U, L) [U2, R2] Refl Refl
  , MkRow (D, B) [F', D', F] Refl Refl
  , MkRow (D, L) [F', D2, F] Refl Refl
  , MkRow (R, F) [D', F, D] Refl Refl
  , MkRow (R, B) [D, B', D'] Refl Refl
  , MkRow (L, B) [D, B, D'] Refl Refl
  , MkRow (F, L) [D2, L, D2] Refl Refl
  , MkRow (L, F) [F', D, F] Refl Refl
  , MkRow (F, U) [F, R', F'] Refl Refl
  , MkRow (R, U) [U', B', R] Refl Refl
  , MkRow (L, U) [U, B', R] Refl Refl
  , MkRow (R, D) [D, B, D', R] Refl Refl
  , MkRow (L, D) [L', F', D, F] Refl Refl
  ]

||| 白と青のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackEdge : List (Row EdgePiece 2 (D, B))
downBackEdge =
  [ MkRow (D, B) [] Refl Refl
  , MkRow (R, B) [B'] Refl Refl
  , MkRow (L, B) [B] Refl Refl
  , MkRow (U, B) [B2] Refl Refl
  , MkRow (L, D) [L, B] Refl Refl
  , MkRow (L, F) [L2, B] Refl Refl
  , MkRow (U, F) [U2, B2] Refl Refl
  , MkRow (U, R) [U', B2] Refl Refl
  , MkRow (U, L) [U, B2] Refl Refl
  , MkRow (L, U) [L', B] Refl Refl
  , MkRow (D, L) [L2, U, B2] Refl Refl
  , MkRow (F, R) [D', R', D] Refl Refl
  , MkRow (R, F) [R2, B', R2] Refl Refl
  , MkRow (B, R) [D', R, D] Refl Refl
  , MkRow (B, L) [D, L', D'] Refl Refl
  , MkRow (F, L) [D, L, D'] Refl Refl
  , MkRow (F, U) [U, L', B] Refl Refl
  , MkRow (R, U) [R, B', R'] Refl Refl
  , MkRow (B, U) [U', L', B] Refl Refl
  , MkRow (B, D) [D', R', D, B'] Refl Refl
  ]

||| 白と赤のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftEdge : List (Row EdgePiece 3 (D, L))
downLeftEdge =
  [ MkRow (D, L) [] Refl Refl
  , MkRow (B, L) [L'] Refl Refl
  , MkRow (F, L) [L] Refl Refl
  , MkRow (U, L) [L2] Refl Refl
  , MkRow (U, F) [U, L2] Refl Refl
  , MkRow (U, R) [U2, L2] Refl Refl
  , MkRow (U, B) [U', L2] Refl Refl
  , MkRow (F, R) [F2, L, F2] Refl Refl
  , MkRow (R, F) [D, F, D'] Refl Refl
  , MkRow (B, R) [D2, R, D2] Refl Refl
  , MkRow (R, B) [D', B', D] Refl Refl
  , MkRow (L, B) [D', B, D] Refl Refl
  , MkRow (L, F) [D, F', D'] Refl Refl
  , MkRow (F, U) [F', L, F] Refl Refl
  , MkRow (B, U) [B, L', B'] Refl Refl
  , MkRow (L, D) [D, F, D', L] Refl Refl
  , MkRow (R, U) [F, U, F', L] Refl Refl
  , MkRow (L, U) [L, D, F', D'] Refl Refl
  ]

||| 緑と橙のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontRightEdge : List (Row EdgePiece 4 (F, R))
frontRightEdge =
  [ MkRow (F, R) [] Refl Refl
  , MkRow (U, F) [R, U', R'] Refl Refl
  , MkRow (R, U) [F', U, F] Refl Refl
  , MkRow (U, B) [R, U, R'] Refl Refl
  , MkRow (B, U) [F', U2, F] Refl Refl
  , MkRow (U, L) [R, U2, R'] Refl Refl
  , MkRow (L, U) [F', U', F] Refl Refl
  , MkRow (B, R) [R2, F2, R2, F2] Refl Refl
  , MkRow (B, L) [R2, B2, R2, B2] Refl Refl
  , MkRow (F, L) [F2, R', F2, R] Refl Refl
  , MkRow (F, U) [U', F', U, F] Refl Refl
  , MkRow (U, R) [R', F2, R, F2] Refl Refl
  , MkRow (R, B) [F', R', U, R, F] Refl Refl
  , MkRow (L, B) [F', L, U', L', F] Refl Refl
  , MkRow (L, F) [L', F', U', F, L] Refl Refl
  , MkRow (R, F) [R, U', R', F', U2, F] Refl Refl
  ]

||| 青と橙のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backRightEdge : List (Row EdgePiece 5 (B, R))
backRightEdge =
  [ MkRow (B, R) [] Refl Refl
  , MkRow (U, F) [R', U', R] Refl Refl
  , MkRow (F, U) [B, U2, B'] Refl Refl
  , MkRow (R, U) [B, U', B'] Refl Refl
  , MkRow (U, B) [R', U, R] Refl Refl
  , MkRow (U, L) [R', U2, R] Refl Refl
  , MkRow (L, U) [B, U, B'] Refl Refl
  , MkRow (B, L) [L2, B2, L2, B2] Refl Refl
  , MkRow (F, L) [B2, L2, B2, L2] Refl Refl
  , MkRow (U, R) [R, B2, R', B2] Refl Refl
  , MkRow (B, U) [U2, B, U2, B'] Refl Refl
  , MkRow (L, B) [R, D, B, D', R'] Refl Refl
  , MkRow (L, F) [F, R', U', R, F'] Refl Refl
  , MkRow (R, B) [B, U2, B', R', U', R] Refl Refl
  ]

||| 青と赤のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backLeftEdge : List (Row EdgePiece 6 (B, L))
backLeftEdge =
  [ MkRow (B, L) [] Refl Refl
  , MkRow (U, F) [L, U, L'] Refl Refl
  , MkRow (F, U) [B', U2, B] Refl Refl
  , MkRow (U, R) [L, U2, L'] Refl Refl
  , MkRow (R, U) [B', U', B] Refl Refl
  , MkRow (U, B) [L, U', L'] Refl Refl
  , MkRow (L, U) [B', U, B] Refl Refl
  , MkRow (F, L) [F', L2, F, L2] Refl Refl
  , MkRow (B, U) [B, L2, B', L2] Refl Refl
  , MkRow (U, L) [U, L, U', L'] Refl Refl
  , MkRow (L, F) [F', D', L, D, F] Refl Refl
  , MkRow (L, B) [F', L2, F, L', U, L'] Refl Refl
  ]

||| 緑と赤のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontLeftEdge : List (Row EdgePiece 7 (F, L))
frontLeftEdge =
  [ MkRow (F, L) [] Refl Refl
  , MkRow (U, F) [L', U, L] Refl Refl
  , MkRow (U, R) [L', U2, L] Refl Refl
  , MkRow (R, U) [F, U, F'] Refl Refl
  , MkRow (U, B) [L', U', L] Refl Refl
  , MkRow (B, U) [F, U2, F'] Refl Refl
  , MkRow (L, U) [F, U', F'] Refl Refl
  , MkRow (F, U) [F', L, F, L'] Refl Refl
  , MkRow (U, L) [L, F', L', F] Refl Refl
  , MkRow (L, F) [L', U2, L, F, U, F'] Refl Refl
  ]

||| 黄と緑のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upFrontEdge : List (Row EdgePiece 8 (U, F))
upFrontEdge =
  [ MkRow (U, F) [] Refl Refl
  , MkRow (U, R) [U] Refl Refl
  , MkRow (U, B) [U2] Refl Refl
  , MkRow (U, L) [U'] Refl Refl
  , MkRow (R, U) [F', L', U2, L, U2, F] Refl Refl
  , MkRow (B, U) [F', L', U', L, U, F] Refl Refl
  , MkRow (L, U) [F', U2, L', U2, L, F] Refl Refl
  , MkRow (F, U) [U, F', U2, L', U2, L, F] Refl Refl
  ]

||| 黄と橙のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightEdge : List (Row EdgePiece 9 (U, R))
upRightEdge =
  [ MkRow (U, R) [] Refl Refl
  , MkRow (U, B) [L', B', U', B, U, L] Refl Refl
  , MkRow (B, U) [R, U, B, U', B', R'] Refl Refl
  , MkRow (U, L) [B', U2, R', U2, R, B] Refl Refl
  , MkRow (L, U) [L', U', B', U, B, L] Refl Refl
  , MkRow (R, U) [U, R', U', F', U, F, R] Refl Refl
  ]

||| 黄と青のエッジピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackEdge : List (Row EdgePiece 10 (U, B))
upBackEdge =
  [ MkRow (U, B) [] Refl Refl
  , MkRow (B, U) [L, U', F, U', F', U, L', U] Refl Refl
  , MkRow (U, L) [F2, U, F2, U, F2, U2, F2, U] Refl Refl
  , MkRow (L, U) [B2, L', B, L, B, L', B, L] Refl Refl
  ]

||| 黄と赤のエッジピースの表。(L, U) の Facing は WellFormed の evenEdgeSwaps により起きないので、
||| aligned の Facing の 1 行だけを載せる
public export
upLeftEdge : List (Row EdgePiece 11 (U, L))
upLeftEdge =
  [ MkRow (U, L) [] Refl Refl
  ]

||| 白と緑と橙のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontRightCorner : List (Row CornerPiece 12 (D, F, R))
downFrontRightCorner =
  [ MkRow (D, F, R) [] Refl Refl
  , MkRow (D, R, B) [F2, U, B2, U', F2, U, B2, U'] Refl Refl
  , MkRow (B, D, R) [R, D', L2, D, R', D', L2, D] Refl Refl
  , MkRow (D, B, L) [B', U2, B, D2, B', U2, B, D2] Refl Refl
  , MkRow (B, L, D) [R, F', L2, F, R', F', L2, F] Refl Refl
  , MkRow (L, D, B) [F2, U, B', U', F2, U, B, U'] Refl Refl
  , MkRow (D, L, F) [L', U', L, D', L', U, L, D] Refl Refl
  , MkRow (L, F, D) [F', D, B, D', F, D, B', D'] Refl Refl
  , MkRow (R, F, U) [R, B, R', F', R, B', R', F] Refl Refl
  , MkRow (F, U, R) [R', D', L2, D, R, D', L2, D] Refl Refl
  , MkRow (U, B, R) [R2, D', L2, D, R2, D', L2, D] Refl Refl
  , MkRow (B, R, U) [F', R, B, R', F, R, B', R'] Refl Refl
  , MkRow (R, U, B) [U', F2, U, B, U', F2, U, B'] Refl Refl
  , MkRow (U, L, B) [B, U', F2, U, B', U', F2, U] Refl Refl
  , MkRow (L, B, U) [D, R', U, R, D', R', U', R] Refl Refl
  , MkRow (B, U, L) [F2, U, B, U', F2, U, B', U'] Refl Refl
  , MkRow (U, F, L) [U, B, U', F2, U, B', U', F2] Refl Refl
  , MkRow (F, L, U) [D, R', U2, R, D', R', U2, R] Refl Refl
  , MkRow (L, U, F) [R, F', L', F, R', F', L, F] Refl Refl
  , MkRow (R, B, D) [F, D2, F, U, F', D2, F, U', F2] Refl Refl
  , MkRow (F, D, L) [R', D2, R', U, R, D2, R', U', R2] Refl Refl
  , MkRow (U, R, F) [U2, B, U', F2, U, B', U', F2, U'] Refl Refl
  , MkRow (F, R, D) [D, F', R2, U2, F', D', B, U', L2, F2, U', B'] Refl Refl
  , MkRow (R, D, F) [B, U, F2, L2, U, B', D, F, U2, R2, F, D'] Refl Refl
  ]

||| 白と橙と青のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightBackCorner : List (Row CornerPiece 13 (D, R, B))
downRightBackCorner =
  [ MkRow (D, R, B) [] Refl Refl
  , MkRow (D, B, L) [F', R, F, L', F', R', F, L] Refl Refl
  , MkRow (L, D, B) [B, R, F', R', B', R, F, R'] Refl Refl
  , MkRow (D, L, F) [L', U', L, D2, L', U, L, D2] Refl Refl
  , MkRow (L, F, D) [D', R', D, L, D', R, D, L'] Refl Refl
  , MkRow (F, D, L) [L', B2, L, F, L', B2, L, F'] Refl Refl
  , MkRow (U, R, F) [F', L2, F, R2, F', L2, F, R2] Refl Refl
  , MkRow (R, F, U) [D', F, D, B', D', F', D, B] Refl Refl
  , MkRow (F, U, R) [B, R', F', R, B', R', F, R] Refl Refl
  , MkRow (B, R, U) [D2, L', U2, L, D2, L', U2, L] Refl Refl
  , MkRow (R, U, B) [R', F', R, B, R', F, R, B'] Refl Refl
  , MkRow (U, L, B) [L, F, L', B2, L, F', L', B2] Refl Refl
  , MkRow (L, B, U) [R2, F', L, F, R2, F', L', F] Refl Refl
  , MkRow (B, U, L) [F', R, F, L2, F', R', F, L2] Refl Refl
  , MkRow (U, F, L) [B2, L, F, L', B2, L, F', L'] Refl Refl
  , MkRow (F, L, U) [F, L', B2, L, F', L', B2, L] Refl Refl
  , MkRow (L, U, F) [U2, F', D2, F, U2, F', D2, F] Refl Refl
  , MkRow (B, L, D) [L2, F, L', B2, L, F', L', B2, L'] Refl Refl
  , MkRow (U, B, R) [D', R2, D', L, D, R2, D', L', D2] Refl Refl
  , MkRow (R, B, D) [D2, U', L', U', B2, L, U', D2, R', U', F2, R] Refl Refl
  , MkRow (B, D, R) [R', F2, U, R, D2, U, L', B2, U, L, U, D2] Refl Refl
  ]

||| 白と青と赤のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackLeftCorner : List (Row CornerPiece 14 (D, B, L))
downBackLeftCorner =
  [ MkRow (D, B, L) [] Refl Refl
  , MkRow (D, L, F) [D', L, U', L', D, L, U, L'] Refl Refl
  , MkRow (F, D, L) [F', R2, F, L', F', R2, F, L] Refl Refl
  , MkRow (U, R, F) [B2, R', F', R, B2, R', F, R] Refl Refl
  , MkRow (R, F, U) [L', D', L, U2, L', D, L, U2] Refl Refl
  , MkRow (F, U, R) [L, U2, L', D', L, U2, L', D] Refl Refl
  , MkRow (U, B, R) [R', F', R, B2, R', F, R, B2] Refl Refl
  , MkRow (B, R, U) [L', F', R2, F, L, F', R2, F] Refl Refl
  , MkRow (R, U, B) [L, U', L', D', L, U, L', D] Refl Refl
  , MkRow (L, B, U) [L, F, L', B', L, F', L', B] Refl Refl
  , MkRow (B, U, L) [B', U', B, D', B', U, B, D] Refl Refl
  , MkRow (U, F, L) [L2, D', R2, D, L2, D', R2, D] Refl Refl
  , MkRow (F, L, U) [B', L, F, L', B, L, F', L'] Refl Refl
  , MkRow (L, U, F) [R', D2, R, U', R', D2, R, U] Refl Refl
  , MkRow (L, F, D) [F2, U2, F, D2, F', U2, F, D2, F] Refl Refl
  , MkRow (U, L, B) [D', B2, D', F2, D, B2, D', F2, D2] Refl Refl
  , MkRow (B, L, D) [R', U', L2, F2, U', R, D', L', U2, B2, L', D] Refl Refl
  , MkRow (L, D, B) [D', L, B2, U2, L, D, R', U, F2, L2, U, R] Refl Refl
  ]

||| 白と赤と緑のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftFrontCorner : List (Row CornerPiece 15 (D, L, F))
downLeftFrontCorner =
  [ MkRow (D, L, F) [] Refl Refl
  , MkRow (U, R, F) [F2, D', B2, D, F2, D', B2, D] Refl Refl
  , MkRow (R, F, U) [B, D', B', U2, B, D, B', U2] Refl Refl
  , MkRow (F, U, R) [U', R', D, R, U, R', D', R] Refl Refl
  , MkRow (U, B, R) [F, L', B, L, F', L', B', L] Refl Refl
  , MkRow (B, R, U) [B, D', B', U', B, D, B', U] Refl Refl
  , MkRow (R, U, B) [R', D, R, U, R', D', R, U'] Refl Refl
  , MkRow (U, L, B) [L2, F', R2, F, L2, F', R2, F] Refl Refl
  , MkRow (L, B, U) [D', B, D, F2, D', B', D, F2] Refl Refl
  , MkRow (B, U, L) [F, L', B', L, F', L', B, L] Refl Refl
  , MkRow (F, L, U) [L, F', R2, F, L', F', R2, F] Refl Refl
  , MkRow (L, U, F) [L', B', L, F, L', B, L, F'] Refl Refl
  , MkRow (U, F, L) [D', L2, D', R, D, L2, D', R', D2] Refl Refl
  , MkRow (L, F, D) [R', B', L, F', D2, R2, F', L', B, R', U2, F2] Refl Refl
  , MkRow (F, D, L) [F2, U2, R, B', L, F, R2, D2, F, L', B, R] Refl Refl
  ]

||| 黄と橙と緑のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightFrontCorner : List (Row CornerPiece 16 (U, R, F))
upRightFrontCorner =
  [ MkRow (U, R, F) [] Refl Refl
  , MkRow (U, B, R) [B', R', F', R, B, R', F, R] Refl Refl
  , MkRow (B, R, U) [R', F', L', F, R, F', L, F] Refl Refl
  , MkRow (L, B, U) [R', F', R, B', R', F, R, B] Refl Refl
  , MkRow (B, U, L) [F, R, F', L, F, R', F', L'] Refl Refl
  , MkRow (U, F, L) [F', L', F, R', F', L, F, R] Refl Refl
  , MkRow (L, U, F) [F, U', B', U, F', U', B, U] Refl Refl
  , MkRow (R, U, B) [F', U2, F', D', F, U2, F', D, F2] Refl Refl
  , MkRow (U, L, B) [F2, L2, F', R', F, L2, F', R, F'] Refl Refl
  , MkRow (F, L, U) [L2, D', L, U2, L', D, L, U2, L] Refl Refl
  , MkRow (R, F, U) [U2, B, R', D2, R, B', U2, B, R', D2, R, B'] Refl Refl
  , MkRow (F, U, R) [B, R', D2, R, B', U2, B, R', D2, R, B', U2] Refl Refl
  ]

||| 黄と青と橙のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackRightCorner : List (Row CornerPiece 17 (U, B, R))
upBackRightCorner =
  [ MkRow (U, B, R) [] Refl Refl
  , MkRow (U, L, B) [F, R', F', L, F, R, F', L'] Refl Refl
  , MkRow (L, B, U) [L, F, L', B, L, F', L', B'] Refl Refl
  , MkRow (F, L, U) [B, L, F, L', B', L, F', L'] Refl Refl
  , MkRow (L, U, F) [B, U', F', U, B', U', F, U] Refl Refl
  , MkRow (B, U, L) [R, B2, R, F2, R', B2, R, F2, R2] Refl Refl
  , MkRow (U, F, L) [R2, F2, R', B2, R, F2, R', B2, R'] Refl Refl
  , MkRow (B, R, U) [F', R, D2, R', F, U2, F', R, D2, R', F, U2] Refl Refl
  , MkRow (R, U, B) [U2, F', R, D2, R', F, U2, F', R, D2, R', F] Refl Refl
  ]

||| 黄と赤と青のコーナーピースの表。このピースが取りうる Facing ごとに、そのピースを aligned にする回転を 1 行ずつ載せる。
||| このピースが黄と緑と赤のコーナーピースの位置にある Facing は、WellFormed の evenPieceSwaps により起きないので載せない
public export
upLeftBackCorner : List (Row CornerPiece 18 (U, L, B))
upLeftBackCorner =
  [ MkRow (U, L, B) [] Refl Refl
  , MkRow (L, B, U) [B', U2, B', L, D2, L', B, U2, B', L, D2, L', B2] Refl Refl
  , MkRow (B, U, L) [B2, L, D2, L', B, U2, B', L, D2, L', B, U2, B] Refl Refl
  ]

||| 黄と緑と赤のコーナーピースの表。(F, L, U) と (L, U, F) の Facing は WellFormed の twistsDivisible により起きないので、
||| aligned の Facing の 1 行だけを載せる
public export
upFrontLeftCorner : List (Row CornerPiece 19 (U, F, L))
upFrontLeftCorner =
  [ MkRow (U, F, L) [] Refl Refl
  ]
