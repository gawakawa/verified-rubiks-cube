module Configuration

import Data.List
import public Data.Vect
import Deriving.Show

%default total
%language ElabReflection

||| キューブの 6 つの面。面の文字は、キューブの回転の書き方として広く使われている Singmaster 記法に合わせてある。
||| 中心のシールの色は、U 黄、D 白、F 緑、B 青、R 橙、L 赤である。中心のシールが同じ色の面の文字を、シールの文字と呼ぶ。
||| たとえば、白のシールの文字は D である。
|||
|||     +-----+
|||    /  U  /|
|||   +-----+R|
|||   |     | +
|||   |  F  |/
|||   +-----+
|||
||| D、L、B は、それぞれ U、R、F の反対側の面である。
public export
data Face = U | D | R | L | F | B

||| 2 つの面が同じ面かどうか
public export
Eq Face where
  U == U = True
  D == D = True
  R == R = True
  L == L = True
  F == F = True
  B == B = True
  _ == _ = False

||| face を反時計回りに 90 度回したとき、from を向いていたシールが次に向く面。
||| 回す向きは、face を外から見て決める。たとえば R を回すと、F を向いていたシールは D へ、
||| D は B へ、B は U へ、U は F へ移る。
|||
|||         U
|||       +---+
|||     F | R | B      R を外から見た向き
|||       +---+
|||         D
|||
||| face 自身と、その反対側の面を向いていたシールは、同じ面を向いたままである。
public export
rotate : (face : Face) -> (from : Face) -> Face
rotate R F = D
rotate R D = B
rotate R B = U
rotate R U = F
rotate L F = U
rotate L U = B
rotate L B = D
rotate L D = F
rotate U F = R
rotate U R = B
rotate U B = L
rotate U L = F
rotate D F = L
rotate D L = B
rotate D B = R
rotate D R = F
rotate F U = L
rotate F L = D
rotate F D = R
rotate F R = U
rotate B U = R
rotate B R = D
rotate B D = L
rotate B L = U
rotate _ from = from

namespace Move
  ||| 面の回転。U、D、R、L、F、B のどれかを X として、次のように表す。
  |||
  |||   X    X の面を時計回りに 90 度回す
  |||   X2   X の面を 180 度回す
  |||   X'   X の面を反時計回りに 90 度回す
  |||
  ||| たとえば、R' は R の面を反時計回りに 90 度回す。
  public export
  data Move = U | U2 | U' | D | D2 | D' | R | R2 | R' | L | L2 | L' | F | F2 | F' | B | B2 | B'

||| 回転を記法のとおりの文字列にする
export
%hint
showMove : Show Move
showMove = %runElab derive

||| 記法で書いた文字列を回転に直す。記法にない文字列なら Nothing を返す
export
Cast String (Maybe Move) where
  cast word = Data.List.find (\move => show move == word)
    [U, U2, U', D, D2, D', R, R2, R',
     L, L2, L', F, F2, F', B, B2, B']

||| 回す面と、その面を反時計回りに 90 度ずつ回す回数に直す
public export
Cast Move (Face, Nat) where
  cast U  = (U, 3)
  cast U2 = (U, 2)
  cast U' = (U, 1)
  cast D  = (D, 3)
  cast D2 = (D, 2)
  cast D' = (D, 1)
  cast R  = (R, 3)
  cast R2 = (R, 2)
  cast R' = (R, 1)
  cast L  = (L, 3)
  cast L2 = (L, 2)
  cast L' = (L, 1)
  cast F  = (F, 3)
  cast F2 = (F, 2)
  cast F' = (F, 1)
  cast B  = (B, 3)
  cast B2 = (B, 2)
  cast B' = (B, 1)

||| エッジピースの状態。
|||
||| キューブは小さな立方体（ピース）が集まってできていて、どの面を見てもピースは次のように並ぶ。
|||
|||   +---+---+---+
|||   | C | E | C |
|||   +---+---+---+
|||   | E |   | E |
|||   +---+---+---+
|||   | C | E | C |
|||   +---+---+---+
|||
||| 辺の真ん中にあってシールが 2 枚のピース（E）をエッジピース、角にあってシールが 3 枚のピース（C）を
||| コーナーピースと呼ぶ。面の中心のピースは、回しても場所が変わらないので扱わない。
|||
||| エッジピースの状態は、2 枚のシールがそれぞれ今向いている面の組で表す。ピースのシールが、どれも自分の文字の面を
||| 向いている状態を aligned と呼ぶ。たとえば白と緑のエッジピースは、aligned のときは白が D、緑が F を向くので
||| (D, F) である。そこから F を 90 度回すと白が R を向き、(R, F) になる。
||| どちらのシールを先に書くかは、solved に書いた順で決まる。
public export
EdgeState : Type
EdgeState = (Face, Face)

||| コーナーピースの状態。3 枚のシールがそれぞれ今向いている面の組で表す。
||| どのシールから書くかは、エッジピースと同じく solved に書いた順で決まる。
public export
CornerState : Type
CornerState = (Face, Face, Face)

||| face を反時計回りに 90 度回したあとの、エッジピースの状態。
||| シールのどちらも face を向いていなければ、ピースは動かない。
public export
rotateEdge : (face : Face) -> EdgeState -> EdgeState
rotateEdge face (a, b) =
  if face == a || face == b then (rotate face a, rotate face b) else (a, b)

||| face を反時計回りに 90 度回したあとの、コーナーピースの状態。
||| シールのどれも face を向いていなければ、ピースは動かない。
public export
rotateCorner : (face : Face) -> CornerState -> CornerState
rotateCorner face (a, b, c) =
  if face == a || face == b || face == c then (rotate face a, rotate face b, rotate face c) else (a, b, c)

||| エッジピースとコーナーピースに共通する性質。面を回すと、状態がどう変わるかが決まっている
public export
interface Piece state where
  ||| face を反時計回りに 90 度回したあとの状態
  quarter : (face : Face) -> state -> state

||| エッジピースは rotateEdge のとおりに動く
public export
Piece EdgeState where
  quarter = rotateEdge

||| コーナーピースは rotateCorner のとおりに動く
public export
Piece CornerState where
  quarter = rotateCorner

||| 指定した面を反時計回りに 90 度回すことを、指定した回数だけ繰り返したあとの、ピースの状態
public export
repeatTurn : Piece state => Face -> Nat -> state -> state
repeatTurn face Z     = id
repeatTurn face (S n) = repeatTurn face n . quarter face

||| 回転を 1 回行ったあとの、ピースの状態
public export
turnBy : Piece state => Move -> state -> state
turnBy move = let turns = the (Face, Nat) (cast move) in repeatTurn (fst turns) (snd turns)

||| 回転の列を先頭から順に行ったあとの、ピースの状態
public export
run : Piece state => List Move -> state -> state
run []              piece = piece
run (move :: moves) piece = run moves (turnBy move piece)

||| キューブ全体の状態。edges は 12 個のエッジピースの今の状態を、corners は 8 個のコーナーピースの今の状態を、
||| どちらも solved と同じ順に並べた列である。
public export
record Configuration where
  constructor MkConfiguration
  edges   : Vect 12 EdgeState
  corners : Vect 8 CornerState

||| 20 個のピースがどれも aligned である、キューブ全体の状態。
||| シールを書く順は、エッジピースでは黄か白のシールが先で、どちらもなければ緑か青のシールが先である。
||| コーナーピースでは黄か白のシールから始め、ピースを外から見て時計回りに書く。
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

||| 回転を 1 回行ったあとの Configuration
public export
turn : Move -> Configuration -> Configuration
turn move config = MkConfiguration (map (turnBy move) config.edges) (map (turnBy move) config.corners)

||| 回転の列を先頭から順に行ったあとの Configuration
public export
turnAll : List Move -> Configuration -> Configuration
turnAll []              config = config
turnAll (move :: moves) config = turnAll moves (turn move config)
