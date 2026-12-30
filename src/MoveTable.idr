module MoveTable

import public Configuration
import public Data.List
import public Data.List.Quantifiers

%default total

||| エッジピースを aligned にしていく順番。12 個のエッジピースを、すべてのコーナーピースより先に aligned にする
public export
edgeOrder : List EdgePiece
edgeOrder = [DF, DR, DB, DL, FR, BR, BL, FL, UF, UR, UB, UL]

||| コーナーピースを aligned にしていく順番。12 個のエッジピースをすべて aligned にしてから始める
public export
cornerOrder : List CornerPiece
cornerOrder = [DFR, DRB, DBL, DLF, URF, UBR, ULB, UFL]

||| 先頭から n 個のピースが aligned である
public export
AlignedUpTo : Nat -> Configuration -> Type
AlignedUpTo n config =
  ( All (Aligned config.edgePositions config.edgeFlips)
        (map Prelude.cast (take n MoveTable.edgeOrder))
  , All (Aligned config.cornerPositions config.cornerTwists)
        (map Prelude.cast (take (minus n Configuration.edgeCount) MoveTable.cornerOrder)) )

||| 先頭から n 個のピースが aligned であるかは決定可能である
public export
isAlignedUpTo : (n : Nat) -> (config : Configuration) -> Dec (AlignedUpTo n config)
isAlignedUpTo n config =
  case ( all (\i => decEq (index i config.edgePositions.images, index i config.edgeFlips) (i, 0)) (map cast (take n edgeOrder))
       , all (\i => decEq (index i config.cornerPositions.images, index i config.cornerTwists) (i, 0))
             (map cast (take (minus n edgeCount) cornerOrder)) ) of
    (Yes edges, Yes corners) => Yes (edges, corners)
    (No differs, _)          => No (\aligned => differs (fst aligned))
    (_, No differs)          => No (\aligned => differs (snd aligned))

||| 表の 1 行。先頭から count 個のピースが aligned で、次のピース goal が、位置 position に、裏返りかひねり turned であるときに使う。
||| moves の回転を先頭から順に行うと、goal も aligned になり、先頭の count 個は aligned のままである。
||| たとえば、DF の表の MkRow FR flipped [F] Refl Refl は、DF のピースが FR の位置で裏返っているとき、F を回すと
||| aligned になることを表す
public export
record Row {n, m : Nat} {0 piece : Type} {auto number : Cast piece (Fin n)}
           (positions : Configuration -> Permutation n) (turns : Configuration -> Vect n (Cyclic (S m)))
           (count : Nat) (goal : piece) where
  constructor MkRow
  ||| ピースが今ある位置
  position : piece
  ||| ピースの今の裏返りかひねり
  turned   : Cyclic (S m)
  ||| 行う回転の列
  moves    : List Move
  ||| この行に当たるピースは、moves の回転を先頭から順に行うと、solved での位置に移り、裏返りもひねりもなくなる
  0 solves : ( index (cast position) (positions (turnAll moves Configuration.solved)).images
             , Cyclic.add turned (index (cast position) (turns (turnAll moves Configuration.solved))) ) = (cast goal, 0)
  ||| moves の回転を先頭から順に行っても、先頭から count 個のピースは aligned のままである
  0 keeps  : isYes (isAlignedUpTo count (turnAll moves Configuration.solved)) = True

||| 白と緑のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontEdge : List (Row (.edgePositions) (.edgeFlips) 0 DF)
downFrontEdge =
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

||| 白と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightEdge : List (Row (.edgePositions) (.edgeFlips) 1 DR)
downRightEdge =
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

||| 白と青のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackEdge : List (Row (.edgePositions) (.edgeFlips) 2 DB)
downBackEdge =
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

||| 白と赤のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftEdge : List (Row (.edgePositions) (.edgeFlips) 3 DL)
downLeftEdge =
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

||| 緑と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontRightEdge : List (Row (.edgePositions) (.edgeFlips) 4 FR)
frontRightEdge =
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

||| 青と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backRightEdge : List (Row (.edgePositions) (.edgeFlips) 5 BR)
backRightEdge =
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

||| 青と赤のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backLeftEdge : List (Row (.edgePositions) (.edgeFlips) 6 BL)
backLeftEdge =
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

||| 緑と赤のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontLeftEdge : List (Row (.edgePositions) (.edgeFlips) 7 FL)
frontLeftEdge =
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

||| 黄と緑のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upFrontEdge : List (Row (.edgePositions) (.edgeFlips) 8 UF)
upFrontEdge =
  [ MkRow UF oriented [] Refl Refl
  , MkRow UR oriented [U] Refl Refl
  , MkRow UB oriented [U2] Refl Refl
  , MkRow UL oriented [U'] Refl Refl
  , MkRow UR flipped [F', L', U2, L, U2, F] Refl Refl
  , MkRow UB flipped [F', L', U', L, U, F] Refl Refl
  , MkRow UL flipped [F', U2, L', U2, L, F] Refl Refl
  , MkRow UF flipped [U, F', U2, L', U2, L, F] Refl Refl
  ]

||| 黄と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightEdge : List (Row (.edgePositions) (.edgeFlips) 9 UR)
upRightEdge =
  [ MkRow UR oriented [] Refl Refl
  , MkRow UB oriented [L', B', U', B, U, L] Refl Refl
  , MkRow UB flipped [R, U, B, U', B', R'] Refl Refl
  , MkRow UL oriented [B', U2, R', U2, R, B] Refl Refl
  , MkRow UL flipped [L', U', B', U, B, L] Refl Refl
  , MkRow UR flipped [U, R', U', F', U, F, R] Refl Refl
  ]

||| 黄と青のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackEdge : List (Row (.edgePositions) (.edgeFlips) 10 UB)
upBackEdge =
  [ MkRow UB oriented [] Refl Refl
  , MkRow UB flipped [L, U', F, U', F', U, L', U] Refl Refl
  , MkRow UL oriented [F2, U, F2, U, F2, U2, F2, U] Refl Refl
  , MkRow UL flipped [B2, L', B, L, B, L', B, L] Refl Refl
  ]

||| 黄と赤のエッジピースの表。ほかのエッジピースがどれも aligned のとき、このピースが裏返っていることはないので、
||| aligned の 1 行だけを載せる
public export
upLeftEdge : List (Row (.edgePositions) (.edgeFlips) 11 UL)
upLeftEdge =
  [ MkRow UL oriented [] Refl Refl
  ]

||| 白と緑と橙のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontRightCorner : List (Row (.cornerPositions) (.cornerTwists) 12 DFR)
downFrontRightCorner =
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

||| 白と橙と青のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightBackCorner : List (Row (.cornerPositions) (.cornerTwists) 13 DRB)
downRightBackCorner =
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

||| 白と青と赤のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackLeftCorner : List (Row (.cornerPositions) (.cornerTwists) 14 DBL)
downBackLeftCorner =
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

||| 白と赤と緑のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftFrontCorner : List (Row (.cornerPositions) (.cornerTwists) 15 DLF)
downLeftFrontCorner =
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

||| 黄と橙と緑のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightFrontCorner : List (Row (.cornerPositions) (.cornerTwists) 16 URF)
upRightFrontCorner =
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

||| 黄と青と橙のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackRightCorner : List (Row (.cornerPositions) (.cornerTwists) 17 UBR)
upBackRightCorner =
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

||| 黄と赤と青のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる。
||| 残りの 2 個のピースが入れ替わっていることはないので、このピースが UFL の位置にある行は載せない
public export
upLeftBackCorner : List (Row (.cornerPositions) (.cornerTwists) 18 ULB)
upLeftBackCorner =
  [ MkRow ULB oriented [] Refl Refl
  , MkRow ULB twistedRight [B', U2, B', L, D2, L', B, U2, B', L, D2, L', B2] Refl Refl
  , MkRow ULB twistedLeft [B2, L, D2, L', B, U2, B', L, D2, L', B, U2, B] Refl Refl
  ]

||| 黄と緑と赤のコーナーピースの表。ほかのコーナーピースがどれも aligned のとき、このピースがひねられていることはないので、
||| aligned の 1 行だけを載せる
public export
upFrontLeftCorner : List (Row (.cornerPositions) (.cornerTwists) 19 UFL)
upFrontLeftCorner =
  [ MkRow UFL oriented [] Refl Refl
  ]
