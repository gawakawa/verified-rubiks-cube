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
  (i : Fin Configuration.edgeCount) -> LT (finToNat i) n -> Aligned config.edgePositions config.edgeFlips i

||| 番号順で先頭から n 個のエッジピースが aligned であるかは決定可能である
export
areEdgesAlignedUpTo : (n : Nat) -> (config : Configuration) -> Dec (EdgesAlignedUpTo n config)
areEdgesAlignedUpTo n config = finiteDecAll (\i =>
  implies (isLT (finToNat i) n) (decEq (index i config.edgePositions.images, index i config.edgeFlips) (i, 0)))

||| 番号順で先頭から n 個のコーナーピースが aligned であること
public export
CornersAlignedUpTo : Nat -> Configuration -> Type
CornersAlignedUpTo n config =
  (i : Fin Configuration.cornerCount) -> LT (finToNat i) n -> Aligned config.cornerPositions config.cornerTwists i

||| 番号順で先頭から n 個のコーナーピースが aligned であるかは決定可能である
export
areCornersAlignedUpTo : (n : Nat) -> (config : Configuration) -> Dec (CornersAlignedUpTo n config)
areCornersAlignedUpTo n config = finiteDecAll (\i =>
  implies (isLT (finToNat i) n) (decEq (index i config.cornerPositions.images, index i config.cornerTwists) (i, 0)))

------------------------------------------------------------
-- 表の行
------------------------------------------------------------

||| 回転の列を行うと、エッジピースの位置と裏返りがどう変わるか。
||| たとえば、FR の位置で裏返っているエッジピースは、F を回すと、DF の位置に移り、裏返っていない
public export
turnEdge : List Move -> (Fin Configuration.edgeCount, EdgeFlip) -> (Fin Configuration.edgeCount, EdgeFlip)
turnEdge moves (position, flip) =
  ( index position (turnAll moves Configuration.solved).edgePositions.images
  , ZMod.add flip (index position (turnAll moves Configuration.solved).edgeFlips) )

||| 回転の列を行うと、コーナーピースの位置とひねりがどう変わるか。
||| たとえば、DFR の位置で右にひねられているコーナーピースは、R を回すと、URF の位置に移り、ひねられていない
public export
turnCorner : List Move -> (Fin Configuration.cornerCount, CornerTwist) -> (Fin Configuration.cornerCount, CornerTwist)
turnCorner moves (position, twist) =
  ( index position (turnAll moves Configuration.solved).cornerPositions.images
  , ZMod.add twist (index position (turnAll moves Configuration.solved).cornerTwists) )

namespace Edge
  ||| エッジピースの表の 1 行。エッジピースがどの位置にあり、裏返っているかどうかによって、どの回転で aligned になるかを表す。
  ||| たとえば、DF の表にある次の行は、DF が FR の位置で裏返っているとき、F を回すと aligned になることを表す。
  |||
  |||     MkRow FR flipped [F] Refl Refl
  |||
  ||| 2 つの Refl は、この回転でピースが aligned になることと、先に aligned にしたピースが aligned のままであることの証明である
  public export
  record EdgeRow (edge : Fin Configuration.edgeCount) where
    constructor MkRow
    position : EdgePiece
    flip     : EdgeFlip
    moves    : List Move
    ||| この回転を行うと、エッジピースは aligned になる
    0 solves : turnEdge moves (cast position, flip) = (edge, 0)
    ||| この回転を行っても、先に aligned にしたエッジピースは aligned のままである
    0 keeps  : isYes (areEdgesAlignedUpTo (finToNat edge) (turnAll moves Configuration.solved)) = True

namespace Corner
  ||| コーナーピースの表の 1 行。コーナーピースがどの位置にあり、どうひねられているかによって、どの回転で aligned になるかを表す。
  ||| たとえば、DFR の表にある次の行は、DFR が DRB の位置で左にひねられているとき、
  ||| R、D'、L2、D、R'、D'、L2、D を順に回すと aligned になることを表す。
  |||
  |||     MkRow DRB twistedLeft [R, D', L2, D, R', D', L2, D] Refl Refl
  |||
  ||| 2 つの Refl は、この回転でピースが aligned になることと、先に aligned にしたピースが aligned のままであることの証明である
  public export
  record CornerRow (corner : Fin Configuration.cornerCount) where
    constructor MkRow
    position : CornerPiece
    twist    : CornerTwist
    moves    : List Move
    ||| この回転を行うと、コーナーピースは aligned になる
    0 solves : turnCorner moves (cast position, twist) = (corner, 0)
    ||| この回転を行っても、すべてのエッジピースと、先に aligned にしたコーナーピースは aligned のままである
    0 keeps  : ( isYes (areEdgesAlignedUpTo Configuration.edgeCount (turnAll moves Configuration.solved))
               , isYes (areCornersAlignedUpTo (finToNat corner) (turnAll moves Configuration.solved)) ) = (True, True)

------------------------------------------------------------
-- エッジピースの表
------------------------------------------------------------

||| DF を aligned にする回転の表
public export
tableDF : List (EdgeRow (cast DF))
tableDF =
  [ MkRow DF oriented [] Refl Refl
  , MkRow DR oriented [D'] Refl Refl
  , MkRow DB oriented [D2] Refl Refl
  , MkRow DL oriented [D] Refl Refl
  , MkRow FR flipped [F] Refl Refl
  , MkRow FL flipped [F'] Refl Refl
  , MkRow UF oriented [F2] Refl Refl
  , MkRow DR flipped [R, F] Refl Refl
  , MkRow DL flipped [L', F'] Refl Refl
  , MkRow FR oriented [R', D'] Refl Refl
  , MkRow BR oriented [R, D'] Refl Refl
  , MkRow BR flipped [B', D2] Refl Refl
  , MkRow BL oriented [L', D] Refl Refl
  , MkRow BL flipped [L2, F'] Refl Refl
  , MkRow FL oriented [L, D] Refl Refl
  , MkRow UR oriented [U, F2] Refl Refl
  , MkRow UR flipped [R', F] Refl Refl
  , MkRow UB oriented [U2, F2] Refl Refl
  , MkRow UL oriented [L2, D] Refl Refl
  , MkRow UL flipped [L, F'] Refl Refl
  , MkRow DF flipped [D', L', F'] Refl Refl
  , MkRow DB flipped [B', L', D] Refl Refl
  , MkRow UF flipped [U, L, F'] Refl Refl
  , MkRow UB flipped [B, L', D] Refl Refl
  ]

||| DR を aligned にする回転の表
public export
tableDR : List (EdgeRow (cast DR))
tableDR =
  [ MkRow DR oriented [] Refl Refl
  , MkRow FR oriented [R'] Refl Refl
  , MkRow BR oriented [R] Refl Refl
  , MkRow UR oriented [R2] Refl Refl
  , MkRow DB flipped [B, R] Refl Refl
  , MkRow BL oriented [B2, R] Refl Refl
  , MkRow UF oriented [U', R2] Refl Refl
  , MkRow UB oriented [U, R2] Refl Refl
  , MkRow UB flipped [B', R] Refl Refl
  , MkRow UL oriented [U2, R2] Refl Refl
  , MkRow DB oriented [F', D', F] Refl Refl
  , MkRow DL oriented [F', D2, F] Refl Refl
  , MkRow FR flipped [D', F, D] Refl Refl
  , MkRow BR flipped [D, B', D'] Refl Refl
  , MkRow BL flipped [D, B, D'] Refl Refl
  , MkRow FL oriented [D2, L, D2] Refl Refl
  , MkRow FL flipped [F', D, F] Refl Refl
  , MkRow UF flipped [F, R', F'] Refl Refl
  , MkRow UR flipped [U', B', R] Refl Refl
  , MkRow UL flipped [U, B', R] Refl Refl
  , MkRow DR flipped [D, B, D', R] Refl Refl
  , MkRow DL flipped [L', F', D, F] Refl Refl
  ]

||| DB を aligned にする回転の表
public export
tableDB : List (EdgeRow (cast DB))
tableDB =
  [ MkRow DB oriented [] Refl Refl
  , MkRow BR flipped [B'] Refl Refl
  , MkRow BL flipped [B] Refl Refl
  , MkRow UB oriented [B2] Refl Refl
  , MkRow DL flipped [L, B] Refl Refl
  , MkRow FL flipped [L2, B] Refl Refl
  , MkRow UF oriented [U2, B2] Refl Refl
  , MkRow UR oriented [U', B2] Refl Refl
  , MkRow UL oriented [U, B2] Refl Refl
  , MkRow UL flipped [L', B] Refl Refl
  , MkRow DL oriented [L2, U, B2] Refl Refl
  , MkRow FR oriented [D', R', D] Refl Refl
  , MkRow FR flipped [R2, B', R2] Refl Refl
  , MkRow BR oriented [D', R, D] Refl Refl
  , MkRow BL oriented [D, L', D'] Refl Refl
  , MkRow FL oriented [D, L, D'] Refl Refl
  , MkRow UF flipped [U, L', B] Refl Refl
  , MkRow UR flipped [R, B', R'] Refl Refl
  , MkRow UB flipped [U', L', B] Refl Refl
  , MkRow DB flipped [D', R', D, B'] Refl Refl
  ]

||| DL を aligned にする回転の表
public export
tableDL : List (EdgeRow (cast DL))
tableDL =
  [ MkRow DL oriented [] Refl Refl
  , MkRow BL oriented [L'] Refl Refl
  , MkRow FL oriented [L] Refl Refl
  , MkRow UL oriented [L2] Refl Refl
  , MkRow UF oriented [U, L2] Refl Refl
  , MkRow UR oriented [U2, L2] Refl Refl
  , MkRow UB oriented [U', L2] Refl Refl
  , MkRow FR oriented [F2, L, F2] Refl Refl
  , MkRow FR flipped [D, F, D'] Refl Refl
  , MkRow BR oriented [D2, R, D2] Refl Refl
  , MkRow BR flipped [D', B', D] Refl Refl
  , MkRow BL flipped [D', B, D] Refl Refl
  , MkRow FL flipped [D, F', D'] Refl Refl
  , MkRow UF flipped [F', L, F] Refl Refl
  , MkRow UB flipped [B, L', B'] Refl Refl
  , MkRow DL flipped [D, F, D', L] Refl Refl
  , MkRow UR flipped [F, U, F', L] Refl Refl
  , MkRow UL flipped [L, D, F', D'] Refl Refl
  ]

||| FR を aligned にする回転の表
public export
tableFR : List (EdgeRow (cast FR))
tableFR =
  [ MkRow FR oriented [] Refl Refl
  , MkRow UF oriented [R, U', R'] Refl Refl
  , MkRow UR flipped [F', U, F] Refl Refl
  , MkRow UB oriented [R, U, R'] Refl Refl
  , MkRow UB flipped [F', U2, F] Refl Refl
  , MkRow UL oriented [R, U2, R'] Refl Refl
  , MkRow UL flipped [F', U', F] Refl Refl
  , MkRow BR oriented [R2, F2, R2, F2] Refl Refl
  , MkRow BL oriented [R2, B2, R2, B2] Refl Refl
  , MkRow FL oriented [F2, R', F2, R] Refl Refl
  , MkRow UF flipped [U', F', U, F] Refl Refl
  , MkRow UR oriented [R', F2, R, F2] Refl Refl
  , MkRow BR flipped [F', R', U, R, F] Refl Refl
  , MkRow BL flipped [F', L, U', L', F] Refl Refl
  , MkRow FL flipped [L', F', U', F, L] Refl Refl
  , MkRow FR flipped [R, U', R', F', U2, F] Refl Refl
  ]

||| BR を aligned にする回転の表
public export
tableBR : List (EdgeRow (cast BR))
tableBR =
  [ MkRow BR oriented [] Refl Refl
  , MkRow UF oriented [R', U', R] Refl Refl
  , MkRow UF flipped [B, U2, B'] Refl Refl
  , MkRow UR flipped [B, U', B'] Refl Refl
  , MkRow UB oriented [R', U, R] Refl Refl
  , MkRow UL oriented [R', U2, R] Refl Refl
  , MkRow UL flipped [B, U, B'] Refl Refl
  , MkRow BL oriented [L2, B2, L2, B2] Refl Refl
  , MkRow FL oriented [B2, L2, B2, L2] Refl Refl
  , MkRow UR oriented [R, B2, R', B2] Refl Refl
  , MkRow UB flipped [U2, B, U2, B'] Refl Refl
  , MkRow BL flipped [R, D, B, D', R'] Refl Refl
  , MkRow FL flipped [F, R', U', R, F'] Refl Refl
  , MkRow BR flipped [B, U2, B', R', U', R] Refl Refl
  ]

||| BL を aligned にする回転の表
public export
tableBL : List (EdgeRow (cast BL))
tableBL =
  [ MkRow BL oriented [] Refl Refl
  , MkRow UF oriented [L, U, L'] Refl Refl
  , MkRow UF flipped [B', U2, B] Refl Refl
  , MkRow UR oriented [L, U2, L'] Refl Refl
  , MkRow UR flipped [B', U', B] Refl Refl
  , MkRow UB oriented [L, U', L'] Refl Refl
  , MkRow UL flipped [B', U, B] Refl Refl
  , MkRow FL oriented [F', L2, F, L2] Refl Refl
  , MkRow UB flipped [B, L2, B', L2] Refl Refl
  , MkRow UL oriented [U, L, U', L'] Refl Refl
  , MkRow FL flipped [F', D', L, D, F] Refl Refl
  , MkRow BL flipped [F', L2, F, L', U, L'] Refl Refl
  ]

||| FL を aligned にする回転の表
public export
tableFL : List (EdgeRow (cast FL))
tableFL =
  [ MkRow FL oriented [] Refl Refl
  , MkRow UF oriented [L', U, L] Refl Refl
  , MkRow UR oriented [L', U2, L] Refl Refl
  , MkRow UR flipped [F, U, F'] Refl Refl
  , MkRow UB oriented [L', U', L] Refl Refl
  , MkRow UB flipped [F, U2, F'] Refl Refl
  , MkRow UL flipped [F, U', F'] Refl Refl
  , MkRow UF flipped [F', L, F, L'] Refl Refl
  , MkRow UL oriented [L, F', L', F] Refl Refl
  , MkRow FL flipped [L', U2, L, F, U, F'] Refl Refl
  ]

||| UF を aligned にする回転の表
public export
tableUF : List (EdgeRow (cast UF))
tableUF =
  [ MkRow UF oriented [] Refl Refl
  , MkRow UR oriented [U] Refl Refl
  , MkRow UB oriented [U2] Refl Refl
  , MkRow UL oriented [U'] Refl Refl
  , MkRow UR flipped [F', L', U2, L, U2, F] Refl Refl
  , MkRow UB flipped [F', L', U', L, U, F] Refl Refl
  , MkRow UL flipped [F', U2, L', U2, L, F] Refl Refl
  , MkRow UF flipped [U, F', U2, L', U2, L, F] Refl Refl
  ]

||| UR を aligned にする回転の表
public export
tableUR : List (EdgeRow (cast UR))
tableUR =
  [ MkRow UR oriented [] Refl Refl
  , MkRow UB oriented [L', B', U', B, U, L] Refl Refl
  , MkRow UB flipped [R, U, B, U', B', R'] Refl Refl
  , MkRow UL oriented [B', U2, R', U2, R, B] Refl Refl
  , MkRow UL flipped [L', U', B', U, B, L] Refl Refl
  , MkRow UR flipped [U, R', U', F', U, F, R] Refl Refl
  ]

||| UB を aligned にする回転の表
public export
tableUB : List (EdgeRow (cast UB))
tableUB =
  [ MkRow UB oriented [] Refl Refl
  , MkRow UB flipped [L, U', F, U', F', U, L', U] Refl Refl
  , MkRow UL oriented [F2, U, F2, U, F2, U2, F2, U] Refl Refl
  , MkRow UL flipped [B2, L', B, L, B, L', B, L] Refl Refl
  ]

||| UL を aligned にする回転の表。
||| ほかのエッジピースがどれも aligned なら、UL が裏返っていることはないので、裏返っているときの行はない
public export
tableUL : List (EdgeRow (cast UL))
tableUL =
  [ MkRow UL oriented [] Refl Refl
  ]

||| エッジピース edge の表
public export
edgeTable : (edge : Fin Configuration.edgeCount) -> List (EdgeRow edge)
edgeTable 0  = tableDF
edgeTable 1  = tableDR
edgeTable 2  = tableDB
edgeTable 3  = tableDL
edgeTable 4  = tableFR
edgeTable 5  = tableBR
edgeTable 6  = tableBL
edgeTable 7  = tableFL
edgeTable 8  = tableUF
edgeTable 9  = tableUR
edgeTable 10 = tableUB
edgeTable 11 = tableUL

------------------------------------------------------------
-- コーナーピースの表
------------------------------------------------------------

||| DFR を aligned にする回転の表
public export
tableDFR : List (CornerRow (cast DFR))
tableDFR =
  [ MkRow DFR oriented [] Refl Refl
  , MkRow DRB oriented [F2, U, B2, U', F2, U, B2, U'] Refl Refl
  , MkRow DRB twistedLeft [R, D', L2, D, R', D', L2, D] Refl Refl
  , MkRow DBL oriented [B', U2, B, D2, B', U2, B, D2] Refl Refl
  , MkRow DBL twistedRight [R, F', L2, F, R', F', L2, F] Refl Refl
  , MkRow DBL twistedLeft [F2, U, B', U', F2, U, B, U'] Refl Refl
  , MkRow DLF oriented [L', U', L, D', L', U, L, D] Refl Refl
  , MkRow DLF twistedRight [F', D, B, D', F, D, B', D'] Refl Refl
  , MkRow URF twistedRight [R, B, R', F', R, B', R', F] Refl Refl
  , MkRow URF twistedLeft [R', D', L2, D, R, D', L2, D] Refl Refl
  , MkRow UBR oriented [R2, D', L2, D, R2, D', L2, D] Refl Refl
  , MkRow UBR twistedRight [F', R, B, R', F, R, B', R'] Refl Refl
  , MkRow UBR twistedLeft [U', F2, U, B, U', F2, U, B'] Refl Refl
  , MkRow ULB oriented [B, U', F2, U, B', U', F2, U] Refl Refl
  , MkRow ULB twistedRight [D, R', U, R, D', R', U', R] Refl Refl
  , MkRow ULB twistedLeft [F2, U, B, U', F2, U, B', U'] Refl Refl
  , MkRow UFL oriented [U, B, U', F2, U, B', U', F2] Refl Refl
  , MkRow UFL twistedRight [D, R', U2, R, D', R', U2, R] Refl Refl
  , MkRow UFL twistedLeft [R, F', L', F, R', F', L, F] Refl Refl
  , MkRow DRB twistedRight [F, D2, F, U, F', D2, F, U', F2] Refl Refl
  , MkRow DLF twistedLeft [R', D2, R', U, R, D2, R', U', R2] Refl Refl
  , MkRow URF oriented [U2, B, U', F2, U, B', U', F2, U'] Refl Refl
  , MkRow DFR twistedRight [D, F', R2, U2, F', D', B, U', L2, F2, U', B'] Refl Refl
  , MkRow DFR twistedLeft [B, U, F2, L2, U, B', D, F, U2, R2, F, D'] Refl Refl
  ]

||| DRB を aligned にする回転の表
public export
tableDRB : List (CornerRow (cast DRB))
tableDRB =
  [ MkRow DRB oriented [] Refl Refl
  , MkRow DBL oriented [F', R, F, L', F', R', F, L] Refl Refl
  , MkRow DBL twistedLeft [B, R, F', R', B', R, F, R'] Refl Refl
  , MkRow DLF oriented [L', U', L, D2, L', U, L, D2] Refl Refl
  , MkRow DLF twistedRight [D', R', D, L, D', R, D, L'] Refl Refl
  , MkRow DLF twistedLeft [L', B2, L, F, L', B2, L, F'] Refl Refl
  , MkRow URF oriented [F', L2, F, R2, F', L2, F, R2] Refl Refl
  , MkRow URF twistedRight [D', F, D, B', D', F', D, B] Refl Refl
  , MkRow URF twistedLeft [B, R', F', R, B', R', F, R] Refl Refl
  , MkRow UBR twistedRight [D2, L', U2, L, D2, L', U2, L] Refl Refl
  , MkRow UBR twistedLeft [R', F', R, B, R', F, R, B'] Refl Refl
  , MkRow ULB oriented [L, F, L', B2, L, F', L', B2] Refl Refl
  , MkRow ULB twistedRight [R2, F', L, F, R2, F', L', F] Refl Refl
  , MkRow ULB twistedLeft [F', R, F, L2, F', R', F, L2] Refl Refl
  , MkRow UFL oriented [B2, L, F, L', B2, L, F', L'] Refl Refl
  , MkRow UFL twistedRight [F, L', B2, L, F', L', B2, L] Refl Refl
  , MkRow UFL twistedLeft [U2, F', D2, F, U2, F', D2, F] Refl Refl
  , MkRow DBL twistedRight [L2, F, L', B2, L, F', L', B2, L'] Refl Refl
  , MkRow UBR oriented [D', R2, D', L, D, R2, D', L', D2] Refl Refl
  , MkRow DRB twistedRight [D2, U', L', U', B2, L, U', D2, R', U', F2, R] Refl Refl
  , MkRow DRB twistedLeft [R', F2, U, R, D2, U, L', B2, U, L, U, D2] Refl Refl
  ]

||| DBL を aligned にする回転の表
public export
tableDBL : List (CornerRow (cast DBL))
tableDBL =
  [ MkRow DBL oriented [] Refl Refl
  , MkRow DLF oriented [D', L, U', L', D, L, U, L'] Refl Refl
  , MkRow DLF twistedLeft [F', R2, F, L', F', R2, F, L] Refl Refl
  , MkRow URF oriented [B2, R', F', R, B2, R', F, R] Refl Refl
  , MkRow URF twistedRight [L', D', L, U2, L', D, L, U2] Refl Refl
  , MkRow URF twistedLeft [L, U2, L', D', L, U2, L', D] Refl Refl
  , MkRow UBR oriented [R', F', R, B2, R', F, R, B2] Refl Refl
  , MkRow UBR twistedRight [L', F', R2, F, L, F', R2, F] Refl Refl
  , MkRow UBR twistedLeft [L, U', L', D', L, U, L', D] Refl Refl
  , MkRow ULB twistedRight [L, F, L', B', L, F', L', B] Refl Refl
  , MkRow ULB twistedLeft [B', U', B, D', B', U, B, D] Refl Refl
  , MkRow UFL oriented [L2, D', R2, D, L2, D', R2, D] Refl Refl
  , MkRow UFL twistedRight [B', L, F, L', B, L, F', L'] Refl Refl
  , MkRow UFL twistedLeft [R', D2, R, U', R', D2, R, U] Refl Refl
  , MkRow DLF twistedRight [F2, U2, F, D2, F', U2, F, D2, F] Refl Refl
  , MkRow ULB oriented [D', B2, D', F2, D, B2, D', F2, D2] Refl Refl
  , MkRow DBL twistedRight [R', U', L2, F2, U', R, D', L', U2, B2, L', D] Refl Refl
  , MkRow DBL twistedLeft [D', L, B2, U2, L, D, R', U, F2, L2, U, R] Refl Refl
  ]

||| DLF を aligned にする回転の表
public export
tableDLF : List (CornerRow (cast DLF))
tableDLF =
  [ MkRow DLF oriented [] Refl Refl
  , MkRow URF oriented [F2, D', B2, D, F2, D', B2, D] Refl Refl
  , MkRow URF twistedRight [B, D', B', U2, B, D, B', U2] Refl Refl
  , MkRow URF twistedLeft [U', R', D, R, U, R', D', R] Refl Refl
  , MkRow UBR oriented [F, L', B, L, F', L', B', L] Refl Refl
  , MkRow UBR twistedRight [B, D', B', U', B, D, B', U] Refl Refl
  , MkRow UBR twistedLeft [R', D, R, U, R', D', R, U'] Refl Refl
  , MkRow ULB oriented [L2, F', R2, F, L2, F', R2, F] Refl Refl
  , MkRow ULB twistedRight [D', B, D, F2, D', B', D, F2] Refl Refl
  , MkRow ULB twistedLeft [F, L', B', L, F', L', B, L] Refl Refl
  , MkRow UFL twistedRight [L, F', R2, F, L', F', R2, F] Refl Refl
  , MkRow UFL twistedLeft [L', B', L, F, L', B, L, F'] Refl Refl
  , MkRow UFL oriented [D', L2, D', R, D, L2, D', R', D2] Refl Refl
  , MkRow DLF twistedRight [R', B', L, F', D2, R2, F', L', B, R', U2, F2] Refl Refl
  , MkRow DLF twistedLeft [F2, U2, R, B', L, F, R2, D2, F, L', B, R] Refl Refl
  ]

||| URF を aligned にする回転の表
public export
tableURF : List (CornerRow (cast URF))
tableURF =
  [ MkRow URF oriented [] Refl Refl
  , MkRow UBR oriented [B', R', F', R, B, R', F, R] Refl Refl
  , MkRow UBR twistedRight [R', F', L', F, R, F', L, F] Refl Refl
  , MkRow ULB twistedRight [R', F', R, B', R', F, R, B] Refl Refl
  , MkRow ULB twistedLeft [F, R, F', L, F, R', F', L'] Refl Refl
  , MkRow UFL oriented [F', L', F, R', F', L, F, R] Refl Refl
  , MkRow UFL twistedLeft [F, U', B', U, F', U', B, U] Refl Refl
  , MkRow UBR twistedLeft [F', U2, F', D', F, U2, F', D, F2] Refl Refl
  , MkRow ULB oriented [F2, L2, F', R', F, L2, F', R, F'] Refl Refl
  , MkRow UFL twistedRight [L2, D', L, U2, L', D, L, U2, L] Refl Refl
  , MkRow URF twistedRight [U2, B, R', D2, R, B', U2, B, R', D2, R, B'] Refl Refl
  , MkRow URF twistedLeft [B, R', D2, R, B', U2, B, R', D2, R, B', U2] Refl Refl
  ]

||| UBR を aligned にする回転の表
public export
tableUBR : List (CornerRow (cast UBR))
tableUBR =
  [ MkRow UBR oriented [] Refl Refl
  , MkRow ULB oriented [F, R', F', L, F, R, F', L'] Refl Refl
  , MkRow ULB twistedRight [L, F, L', B, L, F', L', B'] Refl Refl
  , MkRow UFL twistedRight [B, L, F, L', B', L, F', L'] Refl Refl
  , MkRow UFL twistedLeft [B, U', F', U, B', U', F, U] Refl Refl
  , MkRow ULB twistedLeft [R, B2, R, F2, R', B2, R, F2, R2] Refl Refl
  , MkRow UFL oriented [R2, F2, R', B2, R, F2, R', B2, R'] Refl Refl
  , MkRow UBR twistedRight [F', R, D2, R', F, U2, F', R, D2, R', F, U2] Refl Refl
  , MkRow UBR twistedLeft [U2, F', R, D2, R', F, U2, F', R, D2, R', F] Refl Refl
  ]

||| ULB を aligned にする回転の表。
||| ULB と UFL だけが入れ替わっていることはないので、ULB が UFL の位置にあるときの行はない
public export
tableULB : List (CornerRow (cast ULB))
tableULB =
  [ MkRow ULB oriented [] Refl Refl
  , MkRow ULB twistedRight [B', U2, B', L, D2, L', B, U2, B', L, D2, L', B2] Refl Refl
  , MkRow ULB twistedLeft [B2, L, D2, L', B, U2, B', L, D2, L', B, U2, B] Refl Refl
  ]

||| UFL を aligned にする回転の表。
||| ほかのコーナーピースがどれも aligned なら、UFL がひねられていることはないので、ひねられているときの行はない
public export
tableUFL : List (CornerRow (cast UFL))
tableUFL =
  [ MkRow UFL oriented [] Refl Refl
  ]

||| コーナーピース corner の表
public export
cornerTable : (corner : Fin Configuration.cornerCount) -> List (CornerRow corner)
cornerTable 0 = tableDFR
cornerTable 1 = tableDRB
cornerTable 2 = tableDBL
cornerTable 3 = tableDLF
cornerTable 4 = tableURF
cornerTable 5 = tableUBR
cornerTable 6 = tableULB
cornerTable 7 = tableUFL
