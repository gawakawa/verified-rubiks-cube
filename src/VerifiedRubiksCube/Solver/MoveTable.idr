module VerifiedRubiksCube.Solver.MoveTable

import public VerifiedRubiksCube.Cube.Configuration
import Data.Nat

%default total

------------------------------------------------------------
-- 先頭から n 個のピースが aligned であること
------------------------------------------------------------

||| 番号順で先頭から n 個のエッジピースが aligned であること
public export
EdgesAlignedUpTo : Nat -> Configuration -> Type
EdgesAlignedUpTo n config =
  (i : Fin Configuration.edgeCount) -> LT (finToNat i) n -> Aligned config.edges.positions config.edges.orientations i

||| 番号順で先頭から n 個のエッジピースが aligned であるかは決定可能である
export
areEdgesAlignedUpTo : (n : Nat) -> (config : Configuration) -> Dec (EdgesAlignedUpTo n config)
areEdgesAlignedUpTo n config = finiteDecAll (\i =>
  implies (isLT (finToNat i) n) (decEq (index i config.edges.positions.images, index i config.edges.orientations) (i, 0)))

||| 番号順で先頭から n 個のコーナーピースが aligned であること
public export
CornersAlignedUpTo : Nat -> Configuration -> Type
CornersAlignedUpTo n config =
  (i : Fin Configuration.cornerCount) -> LT (finToNat i) n -> Aligned config.corners.positions config.corners.orientations i

||| 番号順で先頭から n 個のコーナーピースが aligned であるかは決定可能である
export
areCornersAlignedUpTo : (n : Nat) -> (config : Configuration) -> Dec (CornersAlignedUpTo n config)
areCornersAlignedUpTo n config = finiteDecAll (\i =>
  implies (isLT (finToNat i) n) (decEq (index i config.corners.positions.images, index i config.corners.orientations) (i, 0)))

------------------------------------------------------------
-- 表の行
------------------------------------------------------------

||| 回転の列を行うと、エッジピースの位置と向きがどう変わるか。
||| たとえば、BL の位置で向きが 1 のエッジピースは、B を回すと、DB の位置に移り、向きがそろう
public export
turnEdge : List Move -> (Fin Configuration.edgeCount, ZMod 2) -> (Fin Configuration.edgeCount, ZMod 2)
turnEdge moves (position, orientation) =
  ( index position (turnProduct moves).edges.positions.images
  , ZMod.add orientation (index position (turnProduct moves).edges.orientations) )

||| 回転の列を行うと、コーナーピースの位置と向きがどう変わるか。
||| たとえば、DLF の位置で向きが 2 のコーナーピースは、L、D'、R、D、L'、D'、R'、D を順に回すと、DBL の位置に移り、向きがそろう
public export
turnCorner : List Move -> (Fin Configuration.cornerCount, ZMod 3) -> (Fin Configuration.cornerCount, ZMod 3)
turnCorner moves (position, orientation) =
  ( index position (turnProduct moves).corners.positions.images
  , ZMod.add orientation (index position (turnProduct moves).corners.orientations) )

namespace Edge
  ||| エッジピースの表の 1 行。エッジピースがどの位置にあり、どの向きであるかによって、どの回転で aligned になるかを表す。
  ||| たとえば、DB の表にある次の行は、DB が BL の位置にあり、向きが 1 であるとき、B を回すと aligned になることを表す。
  |||
  |||     MkRow BL 1 [B] Refl Refl
  |||
  ||| 2 つの Refl は、この回転でピースが aligned になることと、先に aligned にしたピースが aligned のままであることの証明である
  public export
  record EdgeRow (edge : Fin Configuration.edgeCount) where
    constructor MkRow
    position    : EdgeOrbit
    orientation : ZMod 2
    moves       : List Move
    ||| この回転を行うと、エッジピースは aligned になる
    0 solves : turnEdge moves (Orbit.edgeOrbitIso.to position, orientation) = (edge, 0)
    ||| この回転を行っても、先に aligned にしたエッジピースは aligned のままである
    0 keeps  : isYes (areEdgesAlignedUpTo (finToNat edge) (turnProduct moves)) = True

namespace Corner
  ||| コーナーピースの表の 1 行。コーナーピースがどの位置にあり、どの向きであるかによって、どの回転で aligned になるかを表す。
  ||| たとえば、DBL の表にある次の行は、DBL が DLF の位置にあり、向きが 2 であるとき、
  ||| L、D'、R、D、L'、D'、R'、D を順に回すと aligned になることを表す。
  |||
  |||     MkRow DLF 2 [L, D', R, D, L', D', R', D] Refl Refl
  |||
  ||| 2 つの Refl は、この回転でピースが aligned になることと、先に aligned にしたピースが aligned のままであることの証明である
  public export
  record CornerRow (corner : Fin Configuration.cornerCount) where
    constructor MkRow
    position    : CornerOrbit
    orientation : ZMod 3
    moves       : List Move
    ||| この回転を行うと、コーナーピースは aligned になる
    0 solves : turnCorner moves (Orbit.cornerOrbitIso.to position, orientation) = (corner, 0)
    ||| この回転を行っても、すべてのエッジピースと、先に aligned にしたコーナーピースは aligned のままである
    0 keeps  : ( isYes (areEdgesAlignedUpTo Configuration.edgeCount (turnProduct moves))
               , isYes (areCornersAlignedUpTo (finToNat corner) (turnProduct moves)) ) = (True, True)

------------------------------------------------------------
-- エッジピースの表
------------------------------------------------------------

||| DB を aligned にする回転の表
public export
tableDB : List (EdgeRow (Orbit.edgeOrbitIso.to DB))
tableDB =
  [ MkRow DB 0 [] Refl Refl
  , MkRow DF 0 [D2] Refl Refl
  , MkRow UB 0 [B2] Refl Refl
  , MkRow BL 1 [B] Refl Refl
  , MkRow BR 1 [B'] Refl Refl
  , MkRow DL 0 [D'] Refl Refl
  , MkRow DR 0 [D] Refl Refl
  , MkRow UF 0 [F2, D2] Refl Refl
  , MkRow BL 0 [L', D'] Refl Refl
  , MkRow BR 0 [R, D] Refl Refl
  , MkRow FL 0 [L, D'] Refl Refl
  , MkRow FL 1 [F', D2] Refl Refl
  , MkRow FR 0 [R', D] Refl Refl
  , MkRow FR 1 [F, D2] Refl Refl
  , MkRow DL 1 [L, B] Refl Refl
  , MkRow UL 0 [L2, D'] Refl Refl
  , MkRow UL 1 [L', B] Refl Refl
  , MkRow DR 1 [R', B'] Refl Refl
  , MkRow UR 0 [R2, D] Refl Refl
  , MkRow UR 1 [R, B'] Refl Refl
  , MkRow DB 1 [D', R', B'] Refl Refl
  , MkRow DF 1 [D', L, B] Refl Refl
  , MkRow UB 1 [U, R, B'] Refl Refl
  , MkRow UF 1 [F', L, D'] Refl Refl
  ]

||| DF を aligned にする回転の表
public export
tableDF : List (EdgeRow (Orbit.edgeOrbitIso.to DF))
tableDF =
  [ MkRow DF 0 [] Refl Refl
  , MkRow UF 0 [F2] Refl Refl
  , MkRow FL 1 [F'] Refl Refl
  , MkRow FR 1 [F] Refl Refl
  , MkRow UB 0 [U2, F2] Refl Refl
  , MkRow BL 1 [L2, F'] Refl Refl
  , MkRow BR 1 [R2, F] Refl Refl
  , MkRow DL 1 [L', F'] Refl Refl
  , MkRow UL 0 [U', F2] Refl Refl
  , MkRow UL 1 [L, F'] Refl Refl
  , MkRow DR 1 [R, F] Refl Refl
  , MkRow UR 0 [U, F2] Refl Refl
  , MkRow UR 1 [R', F] Refl Refl
  , MkRow UB 1 [U, R', F] Refl Refl
  , MkRow UF 1 [U, L, F'] Refl Refl
  , MkRow BL 0 [D', L', D] Refl Refl
  , MkRow BR 0 [D, R, D'] Refl Refl
  , MkRow FL 0 [D', L, D] Refl Refl
  , MkRow FR 0 [D, R', D'] Refl Refl
  , MkRow DL 0 [B, D, B'] Refl Refl
  , MkRow DR 0 [B, D', B'] Refl Refl
  , MkRow DF 1 [D, R, D', F] Refl Refl
  ]

||| UB を aligned にする回転の表
public export
tableUB : List (EdgeRow (Orbit.edgeOrbitIso.to UB))
tableUB =
  [ MkRow UB 0 [] Refl Refl
  , MkRow UF 0 [U2] Refl Refl
  , MkRow UL 0 [U] Refl Refl
  , MkRow UR 0 [U'] Refl Refl
  , MkRow BL 0 [L, U] Refl Refl
  , MkRow BR 0 [R', U'] Refl Refl
  , MkRow FL 0 [L', U] Refl Refl
  , MkRow FR 0 [R, U'] Refl Refl
  , MkRow DL 0 [L2, U] Refl Refl
  , MkRow DR 0 [R2, U'] Refl Refl
  , MkRow BL 1 [D', B', D] Refl Refl
  , MkRow BR 1 [D', B, D] Refl Refl
  , MkRow FL 1 [B, L2, B'] Refl Refl
  , MkRow FR 1 [B', R2, B] Refl Refl
  , MkRow DL 1 [B, L, B'] Refl Refl
  , MkRow UL 1 [B, L', B'] Refl Refl
  , MkRow DR 1 [B', R', B] Refl Refl
  , MkRow UR 1 [B', R, B] Refl Refl
  , MkRow UB 1 [U', B, L', B'] Refl Refl
  , MkRow UF 1 [B, U, L', B'] Refl Refl
  ]

||| UF を aligned にする回転の表
public export
tableUF : List (EdgeRow (Orbit.edgeOrbitIso.to UF))
tableUF =
  [ MkRow UF 0 [] Refl Refl
  , MkRow BL 0 [U, L, U'] Refl Refl
  , MkRow BL 1 [B', U2, B] Refl Refl
  , MkRow BR 0 [U', R', U] Refl Refl
  , MkRow BR 1 [B, U2, B'] Refl Refl
  , MkRow FL 0 [U, L', U'] Refl Refl
  , MkRow FL 1 [D', F, D] Refl Refl
  , MkRow FR 0 [U', R, U] Refl Refl
  , MkRow FR 1 [D', F', D] Refl Refl
  , MkRow DL 0 [U, L2, U'] Refl Refl
  , MkRow DL 1 [F', L', F] Refl Refl
  , MkRow UL 0 [B', U', B] Refl Refl
  , MkRow UL 1 [F', L, F] Refl Refl
  , MkRow DR 0 [D', F2, D] Refl Refl
  , MkRow DR 1 [F, R, F'] Refl Refl
  , MkRow UR 0 [B', U, B] Refl Refl
  , MkRow UR 1 [F, R', F'] Refl Refl
  , MkRow UF 1 [U, F', L, U', F] Refl Refl
  ]

||| BL を aligned にする回転の表
public export
tableBL : List (EdgeRow (Orbit.edgeOrbitIso.to BL))
tableBL =
  [ MkRow BL 0 [] Refl Refl
  , MkRow FL 0 [L2] Refl Refl
  , MkRow DL 0 [L] Refl Refl
  , MkRow UL 0 [L'] Refl Refl
  , MkRow FR 0 [B2, R2, B2] Refl Refl
  , MkRow DR 0 [B2, R', B2] Refl Refl
  , MkRow UR 0 [B2, R, B2] Refl Refl
  , MkRow BR 0 [R', B2, R, B2] Refl Refl
  , MkRow DL 1 [B, F', D', F, B'] Refl Refl
  , MkRow UL 1 [B', U, B2, U', B'] Refl Refl
  , MkRow DR 1 [B, D, B2, D', B] Refl Refl
  , MkRow UR 1 [B', U', B2, U, B'] Refl Refl
  , MkRow BL 1 [L', B, F, D', F', B'] Refl Refl
  , MkRow BR 1 [R, B, D, B2, D', B] Refl Refl
  , MkRow FL 1 [F', R', D', F, L, D] Refl Refl
  , MkRow FR 1 [F, L', D', L, D, F'] Refl Refl
  ]

||| BR を aligned にする回転の表
public export
tableBR : List (EdgeRow (Orbit.edgeOrbitIso.to BR))
tableBR =
  [ MkRow BR 0 [] Refl Refl
  , MkRow FR 0 [R2] Refl Refl
  , MkRow DR 0 [R'] Refl Refl
  , MkRow UR 0 [R] Refl Refl
  , MkRow FL 0 [F2, R2, F2] Refl Refl
  , MkRow DL 0 [B2, L, B2] Refl Refl
  , MkRow UL 0 [B2, L', B2] Refl Refl
  , MkRow DL 1 [D, B', D2, B, D] Refl Refl
  , MkRow UL 1 [B, F', U, F, B'] Refl Refl
  , MkRow DR 1 [D', B', D2, B, D'] Refl Refl
  , MkRow UR 1 [B, F', U', F, B'] Refl Refl
  , MkRow BR 1 [R', B, F', U', F, B'] Refl Refl
  , MkRow FL 1 [B, U', L', U, L, B'] Refl Refl
  , MkRow FR 1 [D', R', B', D, L, B] Refl Refl
  ]

||| FL を aligned にする回転の表
public export
tableFL : List (EdgeRow (Orbit.edgeOrbitIso.to FL))
tableFL =
  [ MkRow FL 0 [] Refl Refl
  , MkRow FR 0 [F2, L', F2, L] Refl Refl
  , MkRow DL 0 [L', F2, L, F2] Refl Refl
  , MkRow UL 0 [L, F2, L', F2] Refl Refl
  , MkRow DR 0 [F2, R, F2, R'] Refl Refl
  , MkRow UR 0 [F2, R', F2, R] Refl Refl
  , MkRow DL 1 [F', D, F2, D', F'] Refl Refl
  , MkRow UL 1 [D', U', F', U, D] Refl Refl
  , MkRow DR 1 [F', D', F2, D, F'] Refl Refl
  , MkRow UR 1 [D', U, F', U', D] Refl Refl
  , MkRow FL 1 [F', L', F, L, D, F, D'] Refl Refl
  , MkRow FR 1 [R, B, F, U, F', B', R'] Refl Refl
  ]

||| FR を aligned にする回転の表
public export
tableFR : List (EdgeRow (Orbit.edgeOrbitIso.to FR))
tableFR =
  [ MkRow FR 0 [] Refl Refl
  , MkRow DL 0 [R', D2, R, D2] Refl Refl
  , MkRow UL 0 [R, U2, R', U2] Refl Refl
  , MkRow DR 0 [D2, R', D2, R] Refl Refl
  , MkRow UR 0 [U2, R, U2, R'] Refl Refl
  , MkRow DL 1 [D', F, D2, F', D'] Refl Refl
  , MkRow UL 1 [U, F', U2, F, U] Refl Refl
  , MkRow DR 1 [D, F, D2, F', D] Refl Refl
  , MkRow UR 1 [U', F', U2, F, U'] Refl Refl
  , MkRow FR 1 [D', R, F', R', F, R', D, R] Refl Refl
  ]

||| DL を aligned にする回転の表
public export
tableDL : List (EdgeRow (Orbit.edgeOrbitIso.to DL))
tableDL =
  [ MkRow DL 0 [] Refl Refl
  , MkRow UL 0 [L2, D2, L2, D2] Refl Refl
  , MkRow DR 0 [R2, D2, R2, D2] Refl Refl
  , MkRow UR 0 [D2, R2, D2, R2] Refl Refl
  , MkRow DL 1 [L2, D, L', F, L2, F', L, D'] Refl Refl
  , MkRow UL 1 [D', B', U2, L, U2, L', B, D] Refl Refl
  , MkRow DR 1 [R, D', B, R2, B', R2, D, R'] Refl Refl
  , MkRow UR 1 [R, D', R2, B, R2, B', D, R'] Refl Refl
  ]

||| UL を aligned にする回転の表
public export
tableUL : List (EdgeRow (Orbit.edgeOrbitIso.to UL))
tableUL =
  [ MkRow UL 0 [] Refl Refl
  , MkRow DR 0 [U2, R2, U2, R2] Refl Refl
  , MkRow UR 0 [R2, U2, R2, U2] Refl Refl
  , MkRow UL 1 [R, U', B, U2, B', U, R', U2] Refl Refl
  , MkRow DR 1 [D', F', U2, R, U2, R', F, D] Refl Refl
  , MkRow UR 1 [L', B, D', R2, D, R2, B', L] Refl Refl
  ]

||| DR を aligned にする回転の表
public export
tableDR : List (EdgeRow (Orbit.edgeOrbitIso.to DR))
tableDR =
  [ MkRow DR 0 [] Refl Refl
  , MkRow DR 1 [R2, D', R, F', R2, F, R', D] Refl Refl
  , MkRow UR 0 [D', R2, B', D, B, R2, F, D, F'] Refl Refl
  , MkRow UR 1 [D', R2, D, B, R', B', D', R', D, R'] Refl Refl
  ]

||| UR を aligned にする回転の表。
||| ほかのエッジピースがどれも aligned なら、UR の向きはそろっているので、向きがそろっていないときの行はない
public export
tableUR : List (EdgeRow (Orbit.edgeOrbitIso.to UR))
tableUR =
  [ MkRow UR 0 [] Refl Refl
  ]

||| エッジピース edge の表
public export
edgeTable : (edge : Fin Configuration.edgeCount) -> List (EdgeRow edge)
edgeTable 0  = tableDB
edgeTable 1  = tableDF
edgeTable 2  = tableUB
edgeTable 3  = tableUF
edgeTable 4  = tableBL
edgeTable 5  = tableBR
edgeTable 6  = tableFL
edgeTable 7  = tableFR
edgeTable 8  = tableDL
edgeTable 9  = tableUL
edgeTable 10 = tableDR
edgeTable 11 = tableUR

------------------------------------------------------------
-- コーナーピースの表
------------------------------------------------------------

||| DBL を aligned にする回転の表
public export
tableDBL : List (CornerRow (Orbit.cornerOrbitIso.to DBL))
tableDBL =
  [ MkRow DBL 0 [] Refl Refl
  , MkRow DLF 0 [B2, U, F2, U', B2, U, F2, U'] Refl Refl
  , MkRow DLF 2 [L, D', R, D, L', D', R', D] Refl Refl
  , MkRow ULB 1 [F, D2, F', U2, F, D2, F', U2] Refl Refl
  , MkRow ULB 2 [L', D', R, D, L, D', R', D] Refl Refl
  , MkRow UFL 0 [L2, D', R, D, L2, D', R', D] Refl Refl
  , MkRow UFL 1 [F, D2, F', U', F, D2, F', U] Refl Refl
  , MkRow UFL 2 [U', B2, U, F, U', B2, U, F'] Refl Refl
  , MkRow DRB 0 [R, B', L', B, R', B', L, B] Refl Refl
  , MkRow DRB 1 [B', L', F, L, B, L', F', L] Refl Refl
  , MkRow DFR 0 [F', U2, F, D2, F', U2, F, D2] Refl Refl
  , MkRow DFR 1 [L', F, L, B', L', F', L, B] Refl Refl
  , MkRow DFR 2 [B', L, F2, L', B, L, F2, L'] Refl Refl
  , MkRow UBR 0 [U, F', U', B2, U, F, U', B2] Refl Refl
  , MkRow UBR 1 [D', R, D, L', D', R', D, L] Refl Refl
  , MkRow UBR 2 [F', D, F, U2, F', D', F, U2] Refl Refl
  , MkRow URF 0 [B', L, F', L', B, L, F, L'] Refl Refl
  , MkRow URF 1 [B, R2, B', L2, B, R2, B', L2] Refl Refl
  , MkRow URF 2 [L', F2, L, B', L', F2, L, B] Refl Refl
  , MkRow DLF 1 [B, D2, B, U', B', D2, B, U, B2] Refl Refl
  , MkRow ULB 0 [D', B2, D', F', D, B2, D', F, D2] Refl Refl
  , MkRow DRB 2 [L, B2, L, F', L', B2, L, F, L2] Refl Refl
  , MkRow DBL 1 [B', L', R2, F, U2, L', F', R2, L', B, D2, L'] Refl Refl
  , MkRow DBL 2 [L, D2, B', L, R2, F, L, U2, F', R2, L, B] Refl Refl
  ]

||| DLF を aligned にする回転の表
public export
tableDLF : List (CornerRow (Orbit.cornerOrbitIso.to DLF))
tableDLF =
  [ MkRow DLF 0 [] Refl Refl
  , MkRow ULB 0 [L2, D, R, D', L2, D, R', D'] Refl Refl
  , MkRow ULB 1 [U, F2, U', B', U, F2, U', B] Refl Refl
  , MkRow ULB 2 [F2, R, B', R', F2, R, B, R'] Refl Refl
  , MkRow UFL 1 [F, U, F', D2, F, U', F', D2] Refl Refl
  , MkRow UFL 2 [L', B', L, F, L', B, L, F'] Refl Refl
  , MkRow DRB 0 [D2, F, U2, F', D2, F, U2, F'] Refl Refl
  , MkRow DRB 1 [B, L2, B', R', B, L2, B', R] Refl Refl
  , MkRow DRB 2 [L, B', L', F, L, B, L', F'] Refl Refl
  , MkRow DFR 0 [R, U2, R', D, R, U2, R', D'] Refl Refl
  , MkRow DFR 2 [F, L, B', L', F', L, B, L'] Refl Refl
  , MkRow UBR 0 [B', U, F2, U', B, U, F2, U'] Refl Refl
  , MkRow UBR 1 [B', R', F2, R, B, R', F2, R] Refl Refl
  , MkRow UBR 2 [L, D, L', U2, L, D', L', U2] Refl Refl
  , MkRow URF 0 [F2, L, B', L', F2, L, B, L'] Refl Refl
  , MkRow URF 1 [B, L2, B', R, B, L2, B', R'] Refl Refl
  , MkRow URF 2 [L, D, L', U, L, D', L', U'] Refl Refl
  , MkRow UFL 0 [U2, B', U, F2, U', B, U, F2, U] Refl Refl
  , MkRow DFR 1 [L', F2, L', B', L, F2, L', B, L2] Refl Refl
  , MkRow DLF 1 [F2, D', R, B2, D, R', F2, R, D', B2, R', D] Refl Refl
  , MkRow DLF 2 [D', R, B2, D, R', F2, R, D', B2, R', D, F2] Refl Refl
  ]

||| ULB を aligned にする回転の表
public export
tableULB : List (CornerRow (Orbit.cornerOrbitIso.to ULB))
tableULB =
  [ MkRow ULB 0 [] Refl Refl
  , MkRow UFL 0 [F2, L', B', L, F2, L', B, L] Refl Refl
  , MkRow UFL 1 [U', F', U, B2, U', F, U, B2] Refl Refl
  , MkRow DRB 0 [B2, U', F', U, B2, U', F, U] Refl Refl
  , MkRow DRB 1 [R, U2, R', D', R, U2, R', D] Refl Refl
  , MkRow DRB 2 [D, R', U, R, D', R', U', R] Refl Refl
  , MkRow DFR 0 [U', F2, U, B2, U', F2, U, B2] Refl Refl
  , MkRow DFR 1 [D', R, U2, R', D, R, U2, R'] Refl Refl
  , MkRow DFR 2 [U2, R', D', R, U2, R', D, R] Refl Refl
  , MkRow UBR 0 [R, D, R', U, R, D', R', U'] Refl Refl
  , MkRow UBR 2 [R', F', R, B', R', F, R, B] Refl Refl
  , MkRow URF 0 [R', D', R, U2, R', D, R, U2] Refl Refl
  , MkRow URF 1 [L', B', L, F', L', B, L, F] Refl Refl
  , MkRow URF 2 [B', R', F', R, B, R', F, R] Refl Refl
  , MkRow UFL 2 [F2, D, F', U2, F, D', F', U2, F'] Refl Refl
  , MkRow UBR 1 [R2, D', R, U2, R', D, R, U2, R] Refl Refl
  , MkRow ULB 1 [B2, R2, D', L', U, R', F2, D2, R', U', L, D'] Refl Refl
  , MkRow ULB 2 [D, L', U, R, D2, F2, R, U', L, D, R2, B2] Refl Refl
  ]

||| UFL を aligned にする回転の表
public export
tableUFL : List (CornerRow (Orbit.cornerOrbitIso.to UFL))
tableUFL =
  [ MkRow UFL 0 [] Refl Refl
  , MkRow DRB 0 [R, D, L2, D', R', D, L2, D'] Refl Refl
  , MkRow DRB 1 [R, U', R', D', R, U, R', D] Refl Refl
  , MkRow DRB 2 [L', B2, L, F', L', B2, L, F] Refl Refl
  , MkRow DFR 0 [F2, U, B2, U', F2, U, B2, U'] Refl Refl
  , MkRow DFR 1 [D', R, U', R', D, R, U, R'] Refl Refl
  , MkRow DFR 2 [U', R', D', R, U, R', D, R] Refl Refl
  , MkRow UBR 0 [U2, F', D2, F, U2, F', D2, F] Refl Refl
  , MkRow UBR 1 [D, L2, D', R, D, L2, D', R'] Refl Refl
  , MkRow UBR 2 [B, R', F, R, B', R', F', R] Refl Refl
  , MkRow URF 0 [R', D', R, U', R', D, R, U] Refl Refl
  , MkRow URF 1 [F', U, B2, U', F, U, B2, U'] Refl Refl
  , MkRow URF 2 [L, F2, L, B', L', F2, L, B, L2] Refl Refl
  , MkRow UFL 1 [U2, R2, B', L', F, R', D2, B2, R', F', L, B'] Refl Refl
  , MkRow UFL 2 [B, L', F, R, B2, D2, R, F', L, B, R2, U2] Refl Refl
  ]

||| DRB を aligned にする回転の表
public export
tableDRB : List (CornerRow (Orbit.cornerOrbitIso.to DRB))
tableDRB =
  [ MkRow DRB 0 [] Refl Refl
  , MkRow DFR 0 [R, U, R', D', R, U', R', D] Refl Refl
  , MkRow DFR 1 [B, U, F', U', B', U, F, U'] Refl Refl
  , MkRow UBR 1 [B, U, B', D, B, U', B', D'] Refl Refl
  , MkRow UBR 2 [U, F', U', B, U, F, U', B'] Refl Refl
  , MkRow URF 1 [D', R, U, R', D, R, U', R'] Refl Refl
  , MkRow URF 2 [B, R', F', R, B', R', F, R] Refl Refl
  , MkRow DFR 2 [B, R2, B, L, B', R2, B, L', B2] Refl Refl
  , MkRow UBR 0 [D, B2, D, F2, D', B2, D, F2, D2] Refl Refl
  , MkRow URF 0 [F', U2, F', D2, F, U2, F', D2, F2] Refl Refl
  , MkRow DRB 1 [R2, B', U, L2, U', B, R2, B', U, L2, U', B] Refl Refl
  , MkRow DRB 2 [B', U, L2, U', B, R2, B', U, L2, U', B, R2] Refl Refl
  ]

||| DFR を aligned にする回転の表
public export
tableDFR : List (CornerRow (Orbit.cornerOrbitIso.to DFR))
tableDFR =
  [ MkRow DFR 0 [] Refl Refl
  , MkRow UBR 1 [F', R, B, R', F, R, B', R'] Refl Refl
  , MkRow UBR 2 [D, B', D', F, D, B, D', F'] Refl Refl
  , MkRow URF 1 [R, B, R', F', R, B', R', F] Refl Refl
  , MkRow URF 2 [B', D, B, U', B', D', B, U] Refl Refl
  , MkRow UBR 0 [B, U2, B, D2, B', U2, B, D2, B2] Refl Refl
  , MkRow URF 0 [D', F2, D', B2, D, F2, D', B2, D2] Refl Refl
  , MkRow DFR 1 [R2, D', B, L2, B', D, R2, D', B, L2, B', D] Refl Refl
  , MkRow DFR 2 [D', B, L2, B', D, R2, D', B, L2, B', D, R2] Refl Refl
  ]

||| UBR を aligned にする回転の表。
||| UBR と URF だけが入れ替わっていることはないので、UBR が URF の位置にあるときの行はない
public export
tableUBR : List (CornerRow (Orbit.cornerOrbitIso.to UBR))
tableUBR =
  [ MkRow UBR 0 [] Refl Refl
  , MkRow UBR 1 [R2, D', R2, D, B', R2, U, R2, U', B2, D, B', D'] Refl Refl
  , MkRow UBR 2 [D, B, D', B2, U, R2, U', R2, B, D', R2, D, R2] Refl Refl
  ]

||| URF を aligned にする回転の表。
||| ほかのコーナーピースがどれも aligned なら、URF の向きはそろっているので、向きがそろっていないときの行はない
public export
tableURF : List (CornerRow (Orbit.cornerOrbitIso.to URF))
tableURF =
  [ MkRow URF 0 [] Refl Refl
  ]

||| コーナーピース corner の表
public export
cornerTable : (corner : Fin Configuration.cornerCount) -> List (CornerRow corner)
cornerTable 0 = tableDBL
cornerTable 1 = tableDLF
cornerTable 2 = tableULB
cornerTable 3 = tableUFL
cornerTable 4 = tableDRB
cornerTable 5 = tableDFR
cornerTable 6 = tableUBR
cornerTable 7 = tableURF
