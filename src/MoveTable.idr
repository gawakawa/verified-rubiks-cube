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

||| リストのどの要素も条件に合うか
public export
holdsOnAll : (a -> Bool) -> List a -> Bool
holdsOnAll p []        = True
holdsOnAll p (x :: xs) = p x && holdsOnAll p xs

||| 先頭から n 個のピースが aligned である。n が 12 以下なら、エッジピースの n 個を調べる。
||| 12 を超えたら、エッジピースの 12 個と、コーナーピースの n - 12 個を調べる
public export
AlignedUpTo : Nat -> Configuration -> Type
AlignedUpTo n config =
  (holdsOnAll (\edge => isAligned config.edgePositions config.edgeFlips (cast edge)) (take n MoveTable.edgeOrder) &&
   holdsOnAll (\corner => isAligned config.cornerPositions config.cornerTwists (cast corner)) (take (minus n 12) MoveTable.cornerOrder)) = True

||| 表の 1 行。先頭から count 個のピースが aligned で、次のピース goal が、位置 position に、裏返りかひねり turned であるときに使う。
||| moves の回転を先頭から順に行うと、goal も aligned になり、先頭の count 個は aligned のままである。
||| たとえば、DF の表の MkRow FR Flipped [F] Refl Refl は、DF のピースが FR の位置で裏返っているとき、F を回すと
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
  0 keeps  : AlignedUpTo count (turnAll moves Configuration.solved)

||| 白と緑のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontEdge : List (Row (.edgePositions) (.edgeFlips) 0 DF)
downFrontEdge =
  [ MkRow DF Oriented [] Refl Refl
  , MkRow DR Oriented [D'] Refl Refl
  , MkRow DB Oriented [D2] Refl Refl
  , MkRow DL Oriented [D] Refl Refl
  , MkRow FR Flipped [F] Refl Refl
  , MkRow FL Flipped [F'] Refl Refl
  , MkRow UF Oriented [F2] Refl Refl
  , MkRow DR Flipped [R, F] Refl Refl
  , MkRow DL Flipped [L', F'] Refl Refl
  , MkRow FR Oriented [R', D'] Refl Refl
  , MkRow BR Oriented [R, D'] Refl Refl
  , MkRow BR Flipped [B', D2] Refl Refl
  , MkRow BL Oriented [L', D] Refl Refl
  , MkRow BL Flipped [L2, F'] Refl Refl
  , MkRow FL Oriented [L, D] Refl Refl
  , MkRow UR Oriented [U, F2] Refl Refl
  , MkRow UR Flipped [R', F] Refl Refl
  , MkRow UB Oriented [U2, F2] Refl Refl
  , MkRow UL Oriented [L2, D] Refl Refl
  , MkRow UL Flipped [L, F'] Refl Refl
  , MkRow DF Flipped [D', L', F'] Refl Refl
  , MkRow DB Flipped [B', L', D] Refl Refl
  , MkRow UF Flipped [U, L, F'] Refl Refl
  , MkRow UB Flipped [B, L', D] Refl Refl
  ]

||| 白と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightEdge : List (Row (.edgePositions) (.edgeFlips) 1 DR)
downRightEdge =
  [ MkRow DR Oriented [] Refl Refl
  , MkRow FR Oriented [R'] Refl Refl
  , MkRow BR Oriented [R] Refl Refl
  , MkRow UR Oriented [R2] Refl Refl
  , MkRow DB Flipped [B, R] Refl Refl
  , MkRow BL Oriented [B2, R] Refl Refl
  , MkRow UF Oriented [U', R2] Refl Refl
  , MkRow UB Oriented [U, R2] Refl Refl
  , MkRow UB Flipped [B', R] Refl Refl
  , MkRow UL Oriented [U2, R2] Refl Refl
  , MkRow DB Oriented [F', D', F] Refl Refl
  , MkRow DL Oriented [F', D2, F] Refl Refl
  , MkRow FR Flipped [D', F, D] Refl Refl
  , MkRow BR Flipped [D, B', D'] Refl Refl
  , MkRow BL Flipped [D, B, D'] Refl Refl
  , MkRow FL Oriented [D2, L, D2] Refl Refl
  , MkRow FL Flipped [F', D, F] Refl Refl
  , MkRow UF Flipped [F, R', F'] Refl Refl
  , MkRow UR Flipped [U', B', R] Refl Refl
  , MkRow UL Flipped [U, B', R] Refl Refl
  , MkRow DR Flipped [D, B, D', R] Refl Refl
  , MkRow DL Flipped [L', F', D, F] Refl Refl
  ]

||| 白と青のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackEdge : List (Row (.edgePositions) (.edgeFlips) 2 DB)
downBackEdge =
  [ MkRow DB Oriented [] Refl Refl
  , MkRow BR Flipped [B'] Refl Refl
  , MkRow BL Flipped [B] Refl Refl
  , MkRow UB Oriented [B2] Refl Refl
  , MkRow DL Flipped [L, B] Refl Refl
  , MkRow FL Flipped [L2, B] Refl Refl
  , MkRow UF Oriented [U2, B2] Refl Refl
  , MkRow UR Oriented [U', B2] Refl Refl
  , MkRow UL Oriented [U, B2] Refl Refl
  , MkRow UL Flipped [L', B] Refl Refl
  , MkRow DL Oriented [L2, U, B2] Refl Refl
  , MkRow FR Oriented [D', R', D] Refl Refl
  , MkRow FR Flipped [R2, B', R2] Refl Refl
  , MkRow BR Oriented [D', R, D] Refl Refl
  , MkRow BL Oriented [D, L', D'] Refl Refl
  , MkRow FL Oriented [D, L, D'] Refl Refl
  , MkRow UF Flipped [U, L', B] Refl Refl
  , MkRow UR Flipped [R, B', R'] Refl Refl
  , MkRow UB Flipped [U', L', B] Refl Refl
  , MkRow DB Flipped [D', R', D, B'] Refl Refl
  ]

||| 白と赤のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftEdge : List (Row (.edgePositions) (.edgeFlips) 3 DL)
downLeftEdge =
  [ MkRow DL Oriented [] Refl Refl
  , MkRow BL Oriented [L'] Refl Refl
  , MkRow FL Oriented [L] Refl Refl
  , MkRow UL Oriented [L2] Refl Refl
  , MkRow UF Oriented [U, L2] Refl Refl
  , MkRow UR Oriented [U2, L2] Refl Refl
  , MkRow UB Oriented [U', L2] Refl Refl
  , MkRow FR Oriented [F2, L, F2] Refl Refl
  , MkRow FR Flipped [D, F, D'] Refl Refl
  , MkRow BR Oriented [D2, R, D2] Refl Refl
  , MkRow BR Flipped [D', B', D] Refl Refl
  , MkRow BL Flipped [D', B, D] Refl Refl
  , MkRow FL Flipped [D, F', D'] Refl Refl
  , MkRow UF Flipped [F', L, F] Refl Refl
  , MkRow UB Flipped [B, L', B'] Refl Refl
  , MkRow DL Flipped [D, F, D', L] Refl Refl
  , MkRow UR Flipped [F, U, F', L] Refl Refl
  , MkRow UL Flipped [L, D, F', D'] Refl Refl
  ]

||| 緑と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontRightEdge : List (Row (.edgePositions) (.edgeFlips) 4 FR)
frontRightEdge =
  [ MkRow FR Oriented [] Refl Refl
  , MkRow UF Oriented [R, U', R'] Refl Refl
  , MkRow UR Flipped [F', U, F] Refl Refl
  , MkRow UB Oriented [R, U, R'] Refl Refl
  , MkRow UB Flipped [F', U2, F] Refl Refl
  , MkRow UL Oriented [R, U2, R'] Refl Refl
  , MkRow UL Flipped [F', U', F] Refl Refl
  , MkRow BR Oriented [R2, F2, R2, F2] Refl Refl
  , MkRow BL Oriented [R2, B2, R2, B2] Refl Refl
  , MkRow FL Oriented [F2, R', F2, R] Refl Refl
  , MkRow UF Flipped [U', F', U, F] Refl Refl
  , MkRow UR Oriented [R', F2, R, F2] Refl Refl
  , MkRow BR Flipped [F', R', U, R, F] Refl Refl
  , MkRow BL Flipped [F', L, U', L', F] Refl Refl
  , MkRow FL Flipped [L', F', U', F, L] Refl Refl
  , MkRow FR Flipped [R, U', R', F', U2, F] Refl Refl
  ]

||| 青と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backRightEdge : List (Row (.edgePositions) (.edgeFlips) 5 BR)
backRightEdge =
  [ MkRow BR Oriented [] Refl Refl
  , MkRow UF Oriented [R', U', R] Refl Refl
  , MkRow UF Flipped [B, U2, B'] Refl Refl
  , MkRow UR Flipped [B, U', B'] Refl Refl
  , MkRow UB Oriented [R', U, R] Refl Refl
  , MkRow UL Oriented [R', U2, R] Refl Refl
  , MkRow UL Flipped [B, U, B'] Refl Refl
  , MkRow BL Oriented [L2, B2, L2, B2] Refl Refl
  , MkRow FL Oriented [B2, L2, B2, L2] Refl Refl
  , MkRow UR Oriented [R, B2, R', B2] Refl Refl
  , MkRow UB Flipped [U2, B, U2, B'] Refl Refl
  , MkRow BL Flipped [R, D, B, D', R'] Refl Refl
  , MkRow FL Flipped [F, R', U', R, F'] Refl Refl
  , MkRow BR Flipped [B, U2, B', R', U', R] Refl Refl
  ]

||| 青と赤のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
backLeftEdge : List (Row (.edgePositions) (.edgeFlips) 6 BL)
backLeftEdge =
  [ MkRow BL Oriented [] Refl Refl
  , MkRow UF Oriented [L, U, L'] Refl Refl
  , MkRow UF Flipped [B', U2, B] Refl Refl
  , MkRow UR Oriented [L, U2, L'] Refl Refl
  , MkRow UR Flipped [B', U', B] Refl Refl
  , MkRow UB Oriented [L, U', L'] Refl Refl
  , MkRow UL Flipped [B', U, B] Refl Refl
  , MkRow FL Oriented [F', L2, F, L2] Refl Refl
  , MkRow UB Flipped [B, L2, B', L2] Refl Refl
  , MkRow UL Oriented [U, L, U', L'] Refl Refl
  , MkRow FL Flipped [F', D', L, D, F] Refl Refl
  , MkRow BL Flipped [F', L2, F, L', U, L'] Refl Refl
  ]

||| 緑と赤のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
frontLeftEdge : List (Row (.edgePositions) (.edgeFlips) 7 FL)
frontLeftEdge =
  [ MkRow FL Oriented [] Refl Refl
  , MkRow UF Oriented [L', U, L] Refl Refl
  , MkRow UR Oriented [L', U2, L] Refl Refl
  , MkRow UR Flipped [F, U, F'] Refl Refl
  , MkRow UB Oriented [L', U', L] Refl Refl
  , MkRow UB Flipped [F, U2, F'] Refl Refl
  , MkRow UL Flipped [F, U', F'] Refl Refl
  , MkRow UF Flipped [F', L, F, L'] Refl Refl
  , MkRow UL Oriented [L, F', L', F] Refl Refl
  , MkRow FL Flipped [L', U2, L, F, U, F'] Refl Refl
  ]

||| 黄と緑のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upFrontEdge : List (Row (.edgePositions) (.edgeFlips) 8 UF)
upFrontEdge =
  [ MkRow UF Oriented [] Refl Refl
  , MkRow UR Oriented [U] Refl Refl
  , MkRow UB Oriented [U2] Refl Refl
  , MkRow UL Oriented [U'] Refl Refl
  , MkRow UR Flipped [F', L', U2, L, U2, F] Refl Refl
  , MkRow UB Flipped [F', L', U', L, U, F] Refl Refl
  , MkRow UL Flipped [F', U2, L', U2, L, F] Refl Refl
  , MkRow UF Flipped [U, F', U2, L', U2, L, F] Refl Refl
  ]

||| 黄と橙のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightEdge : List (Row (.edgePositions) (.edgeFlips) 9 UR)
upRightEdge =
  [ MkRow UR Oriented [] Refl Refl
  , MkRow UB Oriented [L', B', U', B, U, L] Refl Refl
  , MkRow UB Flipped [R, U, B, U', B', R'] Refl Refl
  , MkRow UL Oriented [B', U2, R', U2, R, B] Refl Refl
  , MkRow UL Flipped [L', U', B', U, B, L] Refl Refl
  , MkRow UR Flipped [U, R', U', F', U, F, R] Refl Refl
  ]

||| 黄と青のエッジピースの表。このピースが取りうる位置と裏返りの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackEdge : List (Row (.edgePositions) (.edgeFlips) 10 UB)
upBackEdge =
  [ MkRow UB Oriented [] Refl Refl
  , MkRow UB Flipped [L, U', F, U', F', U, L', U] Refl Refl
  , MkRow UL Oriented [F2, U, F2, U, F2, U2, F2, U] Refl Refl
  , MkRow UL Flipped [B2, L', B, L, B, L', B, L] Refl Refl
  ]

||| 黄と赤のエッジピースの表。ほかのエッジピースがどれも aligned のとき、このピースが裏返っていることはないので、
||| aligned の 1 行だけを載せる
public export
upLeftEdge : List (Row (.edgePositions) (.edgeFlips) 11 UL)
upLeftEdge =
  [ MkRow UL Oriented [] Refl Refl
  ]

||| 白と緑と橙のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downFrontRightCorner : List (Row (.cornerPositions) (.cornerTwists) 12 DFR)
downFrontRightCorner =
  [ MkRow DFR Oriented [] Refl Refl
  , MkRow DRB Oriented [F2, U, B2, U', F2, U, B2, U'] Refl Refl
  , MkRow DRB TwistedLeft [R, D', L2, D, R', D', L2, D] Refl Refl
  , MkRow DBL Oriented [B', U2, B, D2, B', U2, B, D2] Refl Refl
  , MkRow DBL TwistedRight [R, F', L2, F, R', F', L2, F] Refl Refl
  , MkRow DBL TwistedLeft [F2, U, B', U', F2, U, B, U'] Refl Refl
  , MkRow DLF Oriented [L', U', L, D', L', U, L, D] Refl Refl
  , MkRow DLF TwistedRight [F', D, B, D', F, D, B', D'] Refl Refl
  , MkRow URF TwistedRight [R, B, R', F', R, B', R', F] Refl Refl
  , MkRow URF TwistedLeft [R', D', L2, D, R, D', L2, D] Refl Refl
  , MkRow UBR Oriented [R2, D', L2, D, R2, D', L2, D] Refl Refl
  , MkRow UBR TwistedRight [F', R, B, R', F, R, B', R'] Refl Refl
  , MkRow UBR TwistedLeft [U', F2, U, B, U', F2, U, B'] Refl Refl
  , MkRow ULB Oriented [B, U', F2, U, B', U', F2, U] Refl Refl
  , MkRow ULB TwistedRight [D, R', U, R, D', R', U', R] Refl Refl
  , MkRow ULB TwistedLeft [F2, U, B, U', F2, U, B', U'] Refl Refl
  , MkRow UFL Oriented [U, B, U', F2, U, B', U', F2] Refl Refl
  , MkRow UFL TwistedRight [D, R', U2, R, D', R', U2, R] Refl Refl
  , MkRow UFL TwistedLeft [R, F', L', F, R', F', L, F] Refl Refl
  , MkRow DRB TwistedRight [F, D2, F, U, F', D2, F, U', F2] Refl Refl
  , MkRow DLF TwistedLeft [R', D2, R', U, R, D2, R', U', R2] Refl Refl
  , MkRow URF Oriented [U2, B, U', F2, U, B', U', F2, U'] Refl Refl
  , MkRow DFR TwistedRight [D, F', R2, U2, F', D', B, U', L2, F2, U', B'] Refl Refl
  , MkRow DFR TwistedLeft [B, U, F2, L2, U, B', D, F, U2, R2, F, D'] Refl Refl
  ]

||| 白と橙と青のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downRightBackCorner : List (Row (.cornerPositions) (.cornerTwists) 13 DRB)
downRightBackCorner =
  [ MkRow DRB Oriented [] Refl Refl
  , MkRow DBL Oriented [F', R, F, L', F', R', F, L] Refl Refl
  , MkRow DBL TwistedLeft [B, R, F', R', B', R, F, R'] Refl Refl
  , MkRow DLF Oriented [L', U', L, D2, L', U, L, D2] Refl Refl
  , MkRow DLF TwistedRight [D', R', D, L, D', R, D, L'] Refl Refl
  , MkRow DLF TwistedLeft [L', B2, L, F, L', B2, L, F'] Refl Refl
  , MkRow URF Oriented [F', L2, F, R2, F', L2, F, R2] Refl Refl
  , MkRow URF TwistedRight [D', F, D, B', D', F', D, B] Refl Refl
  , MkRow URF TwistedLeft [B, R', F', R, B', R', F, R] Refl Refl
  , MkRow UBR TwistedRight [D2, L', U2, L, D2, L', U2, L] Refl Refl
  , MkRow UBR TwistedLeft [R', F', R, B, R', F, R, B'] Refl Refl
  , MkRow ULB Oriented [L, F, L', B2, L, F', L', B2] Refl Refl
  , MkRow ULB TwistedRight [R2, F', L, F, R2, F', L', F] Refl Refl
  , MkRow ULB TwistedLeft [F', R, F, L2, F', R', F, L2] Refl Refl
  , MkRow UFL Oriented [B2, L, F, L', B2, L, F', L'] Refl Refl
  , MkRow UFL TwistedRight [F, L', B2, L, F', L', B2, L] Refl Refl
  , MkRow UFL TwistedLeft [U2, F', D2, F, U2, F', D2, F] Refl Refl
  , MkRow DBL TwistedRight [L2, F, L', B2, L, F', L', B2, L'] Refl Refl
  , MkRow UBR Oriented [D', R2, D', L, D, R2, D', L', D2] Refl Refl
  , MkRow DRB TwistedRight [D2, U', L', U', B2, L, U', D2, R', U', F2, R] Refl Refl
  , MkRow DRB TwistedLeft [R', F2, U, R, D2, U, L', B2, U, L, U, D2] Refl Refl
  ]

||| 白と青と赤のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downBackLeftCorner : List (Row (.cornerPositions) (.cornerTwists) 14 DBL)
downBackLeftCorner =
  [ MkRow DBL Oriented [] Refl Refl
  , MkRow DLF Oriented [D', L, U', L', D, L, U, L'] Refl Refl
  , MkRow DLF TwistedLeft [F', R2, F, L', F', R2, F, L] Refl Refl
  , MkRow URF Oriented [B2, R', F', R, B2, R', F, R] Refl Refl
  , MkRow URF TwistedRight [L', D', L, U2, L', D, L, U2] Refl Refl
  , MkRow URF TwistedLeft [L, U2, L', D', L, U2, L', D] Refl Refl
  , MkRow UBR Oriented [R', F', R, B2, R', F, R, B2] Refl Refl
  , MkRow UBR TwistedRight [L', F', R2, F, L, F', R2, F] Refl Refl
  , MkRow UBR TwistedLeft [L, U', L', D', L, U, L', D] Refl Refl
  , MkRow ULB TwistedRight [L, F, L', B', L, F', L', B] Refl Refl
  , MkRow ULB TwistedLeft [B', U', B, D', B', U, B, D] Refl Refl
  , MkRow UFL Oriented [L2, D', R2, D, L2, D', R2, D] Refl Refl
  , MkRow UFL TwistedRight [B', L, F, L', B, L, F', L'] Refl Refl
  , MkRow UFL TwistedLeft [R', D2, R, U', R', D2, R, U] Refl Refl
  , MkRow DLF TwistedRight [F2, U2, F, D2, F', U2, F, D2, F] Refl Refl
  , MkRow ULB Oriented [D', B2, D', F2, D, B2, D', F2, D2] Refl Refl
  , MkRow DBL TwistedRight [R', U', L2, F2, U', R, D', L', U2, B2, L', D] Refl Refl
  , MkRow DBL TwistedLeft [D', L, B2, U2, L, D, R', U, F2, L2, U, R] Refl Refl
  ]

||| 白と赤と緑のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
downLeftFrontCorner : List (Row (.cornerPositions) (.cornerTwists) 15 DLF)
downLeftFrontCorner =
  [ MkRow DLF Oriented [] Refl Refl
  , MkRow URF Oriented [F2, D', B2, D, F2, D', B2, D] Refl Refl
  , MkRow URF TwistedRight [B, D', B', U2, B, D, B', U2] Refl Refl
  , MkRow URF TwistedLeft [U', R', D, R, U, R', D', R] Refl Refl
  , MkRow UBR Oriented [F, L', B, L, F', L', B', L] Refl Refl
  , MkRow UBR TwistedRight [B, D', B', U', B, D, B', U] Refl Refl
  , MkRow UBR TwistedLeft [R', D, R, U, R', D', R, U'] Refl Refl
  , MkRow ULB Oriented [L2, F', R2, F, L2, F', R2, F] Refl Refl
  , MkRow ULB TwistedRight [D', B, D, F2, D', B', D, F2] Refl Refl
  , MkRow ULB TwistedLeft [F, L', B', L, F', L', B, L] Refl Refl
  , MkRow UFL TwistedRight [L, F', R2, F, L', F', R2, F] Refl Refl
  , MkRow UFL TwistedLeft [L', B', L, F, L', B, L, F'] Refl Refl
  , MkRow UFL Oriented [D', L2, D', R, D, L2, D', R', D2] Refl Refl
  , MkRow DLF TwistedRight [R', B', L, F', D2, R2, F', L', B, R', U2, F2] Refl Refl
  , MkRow DLF TwistedLeft [F2, U2, R, B', L, F, R2, D2, F, L', B, R] Refl Refl
  ]

||| 黄と橙と緑のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upRightFrontCorner : List (Row (.cornerPositions) (.cornerTwists) 16 URF)
upRightFrontCorner =
  [ MkRow URF Oriented [] Refl Refl
  , MkRow UBR Oriented [B', R', F', R, B, R', F, R] Refl Refl
  , MkRow UBR TwistedRight [R', F', L', F, R, F', L, F] Refl Refl
  , MkRow ULB TwistedRight [R', F', R, B', R', F, R, B] Refl Refl
  , MkRow ULB TwistedLeft [F, R, F', L, F, R', F', L'] Refl Refl
  , MkRow UFL Oriented [F', L', F, R', F', L, F, R] Refl Refl
  , MkRow UFL TwistedLeft [F, U', B', U, F', U', B, U] Refl Refl
  , MkRow UBR TwistedLeft [F', U2, F', D', F, U2, F', D, F2] Refl Refl
  , MkRow ULB Oriented [F2, L2, F', R', F, L2, F', R, F'] Refl Refl
  , MkRow UFL TwistedRight [L2, D', L, U2, L', D, L, U2, L] Refl Refl
  , MkRow URF TwistedRight [U2, B, R', D2, R, B', U2, B, R', D2, R, B'] Refl Refl
  , MkRow URF TwistedLeft [B, R', D2, R, B', U2, B, R', D2, R, B', U2] Refl Refl
  ]

||| 黄と青と橙のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる
public export
upBackRightCorner : List (Row (.cornerPositions) (.cornerTwists) 17 UBR)
upBackRightCorner =
  [ MkRow UBR Oriented [] Refl Refl
  , MkRow ULB Oriented [F, R', F', L, F, R, F', L'] Refl Refl
  , MkRow ULB TwistedRight [L, F, L', B, L, F', L', B'] Refl Refl
  , MkRow UFL TwistedRight [B, L, F, L', B', L, F', L'] Refl Refl
  , MkRow UFL TwistedLeft [B, U', F', U, B', U', F, U] Refl Refl
  , MkRow ULB TwistedLeft [R, B2, R, F2, R', B2, R, F2, R2] Refl Refl
  , MkRow UFL Oriented [R2, F2, R', B2, R, F2, R', B2, R'] Refl Refl
  , MkRow UBR TwistedRight [F', R, D2, R', F, U2, F', R, D2, R', F, U2] Refl Refl
  , MkRow UBR TwistedLeft [U2, F', R, D2, R', F, U2, F', R, D2, R', F] Refl Refl
  ]

||| 黄と赤と青のコーナーピースの表。このピースが取りうる位置とひねりの組ごとに、そのピースを aligned にする回転を 1 行ずつ載せる。
||| 残りの 2 個のピースが入れ替わっていることはないので、このピースが UFL の位置にある行は載せない
public export
upLeftBackCorner : List (Row (.cornerPositions) (.cornerTwists) 18 ULB)
upLeftBackCorner =
  [ MkRow ULB Oriented [] Refl Refl
  , MkRow ULB TwistedRight [B', U2, B', L, D2, L', B, U2, B', L, D2, L', B2] Refl Refl
  , MkRow ULB TwistedLeft [B2, L, D2, L', B, U2, B', L, D2, L', B, U2, B] Refl Refl
  ]

||| 黄と緑と赤のコーナーピースの表。ほかのコーナーピースがどれも aligned のとき、このピースがひねられていることはないので、
||| aligned の 1 行だけを載せる
public export
upFrontLeftCorner : List (Row (.cornerPositions) (.cornerTwists) 19 UFL)
upFrontLeftCorner =
  [ MkRow UFL Oriented [] Refl Refl
  ]
