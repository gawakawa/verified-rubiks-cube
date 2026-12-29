module Configuration

import Data.List
import public Data.List.Elem
import public Data.Vect
import public Data.Vect.Properties.Index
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

||| 反対側の面
public export
getOpposite : Face -> Face
getOpposite U = D
getOpposite D = U
getOpposite R = L
getOpposite L = R
getOpposite F = B
getOpposite B = F

||| 立方体の 8 つの頂点。頂点ごとに、その頂点を共有する 3 つの面を、外から見て時計回りに並べる
public export
vertices : List (Face, Face, Face)
vertices =
  [ (U, R, F), (U, B, R), (U, L, B), (U, F, L)
  , (D, F, R), (D, R, B), (D, B, L), (D, L, F)
  ]

||| エッジピースの Facing。
|||
||| ルービックキューブは小さな立方体（ピース）が集まってできていて、どの面を見てもピースは次のように並ぶ。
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
||| コーナーピースと呼ぶ。面の中心のピースは、回しても位置が変わらないので扱わない。
|||
||| エッジピースの Facing は、2 枚のシールがそれぞれ今向いている面の組で表す。ピースのシールが、どれも自分の文字の面を
||| 向いていることを aligned と呼ぶ。たとえば白と緑のエッジピースは、aligned のときは白が D、緑が F を向くので
||| (D, F) である。そこから F を反時計回りに 90 度回すと白が R を向き、(R, F) になる。
||| どちらのシールを先に書くかは、solved に書いた順で決まる。
public export
EdgeFacing : Type
EdgeFacing = (Face, Face)

||| コーナーピースの Facing。3 枚のシールがそれぞれ今向いている面の組で表す。
||| どのシールから書くかは、エッジピースと同じく solved に書いた順で決まる。
public export
CornerFacing : Type
CornerFacing = (Face, Face, Face)

||| 指定した面を反時計回りに 90 度回したあとの、エッジピースの Facing。
||| シールのどちらもその面を向いていなければ、ピースは動かない。
public export
rotateEdge : Face -> EdgeFacing -> EdgeFacing
rotateEdge face (a, b) =
  if face == a || face == b then (rotate face a, rotate face b) else (a, b)

||| 指定した面を反時計回りに 90 度回したあとの、コーナーピースの Facing。
||| シールのどれもその面を向いていなければ、ピースは動かない。
public export
rotateCorner : Face -> CornerFacing -> CornerFacing
rotateCorner face (a, b, c) =
  if face == a || face == b || face == c then (rotate face a, rotate face b, rotate face c) else (a, b, c)

||| 20 個のピースの Facing。edges には 12 個のエッジピースの Facing を、corners には 8 個のコーナーピースの Facing を、
||| どちらも solved と同じ順に並べる。
public export
record Configuration where
  constructor MkConfiguration
  edges   : Vect 12 EdgeFacing
  corners : Vect 8 CornerFacing

||| 20 個のピースがどれも aligned である Configuration。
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

||| 指定した面を反時計回りに 90 度回したあとの Configuration
public export
turnFace : Face -> Configuration -> Configuration
turnFace face config = MkConfiguration (map (rotateEdge face) config.edges) (map (rotateCorner face) config.corners)

||| 12 個のエッジピースの名前。文字は U が上、D が下、R が右、L が左、F が前、B が後ろの面を表す。
||| 名前は、solved でそのピースがある位置を表す。面を回してピースの位置が変わっても、名前は変わらない
public export
data EdgePiece = DF | DR | DB | DL | FR | BR | BL | FL | UF | UR | UB | UL

||| 8 個のコーナーピースの名前。文字の意味は EdgePiece と同じで、名前は solved でそのピースがある位置を表す
public export
data CornerPiece = DFR | DRB | DBL | DLF | URF | UBR | ULB | UFL

------------------------------------------------------------
-- 有限個の Facing についての総当たり
------------------------------------------------------------

||| p && q が True なら、p は True である
export
andLeft : {p, q : Bool} -> (p && q) = True -> p = True
andLeft {p = True} _ = Refl
andLeft {p = False} no = absurd no

||| p && q が True なら、q は True である
export
andRight : {p, q : Bool} -> (p && q) = True -> q = True
andRight {p = True} yes = yes
andRight {p = False} no = absurd no

||| p が True で、not p || q も True なら、q は True である
export
useImplied : {p, q : Bool} -> p = True -> (not p || q) = True -> q = True
useImplied {p = True}  _  yes = yes
useImplied {p = False} no _   = absurd no

||| p || q が True なら、p と q の少なくとも一方は True である
export
useOr : {p, q : Bool} -> (p || q) = True -> Either (p = True) (q = True)
useOr {p = True}  _   = Left Refl
useOr {p = False} yes = Right yes

||| p が True なら、p || q も True である
orHere : {p, q : Bool} -> p = True -> (p || q) = True
orHere {p = True}  _  = Refl
orHere {p = False} no = absurd no

||| q が True なら、p || q も True である
orSkip : (p : Bool) -> {q : Bool} -> q = True -> (p || q) = True
orSkip True  _   = Refl
orSkip False yes = yes

||| 6 つの面のどれでも p が True かどうか
public export
holdsOnAllFaces : (Face -> Bool) -> Bool
holdsOnAllFaces p = p U && (p D && (p R && (p L && (p F && p B))))

||| holdsOnAllFaces p が True なら、どの面でも p は True である
export
useAllFaces : (p : Face -> Bool) -> holdsOnAllFaces p = True -> (face : Face) -> p face = True
useAllFaces p all U = andLeft all
useAllFaces p all D = andLeft (andRight {p = p U} all)
useAllFaces p all R = andLeft (andRight {p = p D} (andRight {p = p U} all))
useAllFaces p all L = andLeft (andRight {p = p R} (andRight {p = p D} (andRight {p = p U} all)))
useAllFaces p all F = andLeft (andRight {p = p L} (andRight {p = p R} (andRight {p = p D} (andRight {p = p U} all))))
useAllFaces p all B = andRight {p = p F} (andRight {p = p L} (andRight {p = p R} (andRight {p = p D} (andRight {p = p U} all))))

||| 今の位置にピースがはまるなら、ピースを動かしたあとも、はまるかどうか
public export
isPlaceableAfterTurn : (isPlaceable : facing -> Bool) -> (turn : facing -> facing) -> facing -> Bool
isPlaceableAfterTurn isPlaceable turn facing = not (isPlaceable facing) || isPlaceable (turn facing)

------------------------------------------------------------
-- == で等しい Facing は等しい
------------------------------------------------------------

||| m == n が True なら、m と n は等しい
export
useSame : (m, n : Nat) -> (m == n) = True -> m = n
useSame Z     Z     _   = Refl
useSame (S m) (S n) yes = cong S (useSame m n yes)
useSame Z     (S _) no  = absurd no
useSame (S _) Z     no  = absurd no

||| 面の番号。U、D、R、L、F、B の順に 0 から 5 である
numberFace : Face -> Nat
numberFace U = 0
numberFace D = 1
numberFace R = 2
numberFace L = 3
numberFace F = 4
numberFace B = 5

||| 番号から面を求める。numberFace の逆で、5 以上の番号は B にする
getFace : Nat -> Face
getFace 0 = U
getFace 1 = D
getFace 2 = R
getFace 3 = L
getFace 4 = F
getFace _ = B

||| 面を numberFace で番号にし、getFace で戻すと、もとの面になる
getBack : (face : Face) -> getFace (numberFace face) = face
getBack U = Refl
getBack D = Refl
getBack R = Refl
getBack L = Refl
getBack F = Refl
getBack B = Refl

||| == で等しい 2 つの面は、番号も等しいか
hasSameFaceNumber : Face -> Face -> Bool
hasSameFaceNumber a b = not (a == b) || numberFace a == numberFace b

||| == で比べて等しい 2 つの面は、同じ面である
useEqual : (a, b : Face) -> (a == b) = True -> a = b
useEqual a b same = trans (sym (getBack a)) (trans (cong getFace (useSame _ _ (useImplied same
  (useAllFaces (hasSameFaceNumber a) (useAllFaces (\x => holdsOnAllFaces (hasSameFaceNumber x)) Refl a) b)))) (getBack b))

||| どの面でも、== で自分自身と比べると True になる
faceSelf : (a : Face) -> (a == a) = True
faceSelf U = Refl
faceSelf D = Refl
faceSelf R = Refl
faceSelf L = Refl
faceSelf F = Refl
faceSelf B = Refl

||| == で比べて等しい 2 つの面の組は、等しい
useEqualPair : (d, e : EdgeFacing) -> (d == e) = True -> d = e
useEqualPair (a, b) (x, y) same =
  rewrite useEqual a x (andLeft same) in rewrite useEqual b y (andRight {p = a == x} same) in Refl

||| == で比べて等しい 3 つの面の組は、等しい
useEqualTriple : (d, e : CornerFacing) -> (d == e) = True -> d = e
useEqualTriple (a, b, c) (x, y, z) same =
  let rest = andRight {p = a == x} same
  in rewrite useEqual a x (andLeft same) in rewrite useEqual b y (andLeft rest) in rewrite useEqual c z (andRight {p = b == y} rest) in Refl

||| 2 つの面の組を == で自分自身と比べると、True になる
pairSelf : (e : EdgeFacing) -> (e == e) = True
pairSelf (a, b) = rewrite faceSelf a in faceSelf b

||| 3 つの面の組を == で自分自身と比べると、True になる
tripleSelf : (c : CornerFacing) -> (c == c) = True
tripleSelf (a, b, c) = rewrite faceSelf a in rewrite faceSelf b in faceSelf c

------------------------------------------------------------
-- エッジピースとコーナーピースに共通する性質
------------------------------------------------------------

||| エッジピースとコーナーピースに共通する性質
public export
interface Piece piece where
  ||| ピースの各シールが、どの面を向いているか
  Facing : Type
  ||| 指定したピースの各シールが、どの面を向いているか
  facingOf : piece -> Configuration -> Facing
  ||| 指定した面を反時計回りに 90 度回したあとに、ピースの各シールが向く面
  quarterTurn : Face -> Facing -> Facing
  ||| 各シールがその面を向いたまま、ピースがルービックキューブにはまるか
  isPlaceable : Facing -> Bool
  ||| 2 個のピースが同じ位置にあるか。裏返しやひねりの違いは問わない
  isSamePosition : Facing -> Facing -> Bool
  ||| 2 つの Facing が等しいか
  isSameFacing : Facing -> Facing -> Bool
  ||| すべてのピースを、solved に書いた順に並べたリスト
  allPieces : List piece
  ||| どの Facing も条件に合うか
  holdsOnAllFacings : (Facing -> Bool) -> Bool

  ||| どのピースも allPieces にある
  hasPiece : (one : piece) -> Elem one allPieces
  ||| 面を回したあとの Configuration でのピースの Facing は、回す前の Facing を quarterTurn で移したものである
  facingAfterTurn : (face : Face) -> (one : piece) -> (config : Configuration) ->
                    facingOf one (turnFace face config) = quarterTurn face (facingOf one config)
  ||| すべての Facing で成り立つと確かめた条件は、どの Facing でも成り立つ
  useAllFacings : (p : Facing -> Bool) -> holdsOnAllFacings p = True -> (facing : Facing) -> p facing = True
  ||| ルービックキューブにはまるピースは、面を反時計回りに 90 度回したあとも、はまる
  staysPlaceable : (face : Face) -> (facing : Facing) -> isPlaceable facing = True -> isPlaceable (quarterTurn face facing) = True
  ||| isSameFacing が True になる 2 つの Facing は、等しい
  useSameFacing : (d, e : Facing) -> isSameFacing d e = True -> d = e
  ||| どの Facing も、isSameFacing で自分自身と比べると True になる
  sameFacingSelf : (d : Facing) -> isSameFacing d d = True
  ||| どのピースも、自分自身と同じ位置にある
  samePositionSelf : (d : Facing) -> isSamePosition d d = True
  ||| 2 個のピースがどちらも t と同じ位置にあれば、その 2 個も同じ位置にある
  joinPositions : (t, d, e : Facing) -> isSamePosition t d = True -> isSamePosition t e = True -> isSamePosition d e = True

||| エッジピース。はまるのは、2 枚のシールが 1 本の辺を共有する 2 つの面を向いているときである
public export
Piece EdgePiece where
  Facing = EdgeFacing
  facingOf edge = index (case edge of
    DF => 0
    DR => 1
    DB => 2
    DL => 3
    FR => 4
    BR => 5
    BL => 6
    FL => 7
    UF => 8
    UR => 9
    UB => 10
    UL => 11) . edges
  quarterTurn = rotateEdge
  isPlaceable (a, b) = a /= b && a /= getOpposite b
  isSamePosition (a, b) other = (a, b) == other || (b, a) == other
  isSameFacing = (==)
  allPieces = [DF, DR, DB, DL, FR, BR, BL, FL, UF, UR, UB, UL]
  holdsOnAllFacings p = holdsOnAllFaces (\a => holdsOnAllFaces (\b => p (a, b)))

  hasPiece DF = %search
  hasPiece DR = %search
  hasPiece DB = %search
  hasPiece DL = %search
  hasPiece FR = %search
  hasPiece BR = %search
  hasPiece BL = %search
  hasPiece FL = %search
  hasPiece UF = %search
  hasPiece UR = %search
  hasPiece UB = %search
  hasPiece UL = %search
  facingAfterTurn face edge config = indexNaturality _ _ _
  useAllFacings p yes (a, b) = useAllFaces (\y => p (a, y)) (useAllFaces (\x => holdsOnAllFaces (\y => p (x, y))) yes a) b
  staysPlaceable face facing valid = useImplied valid
    (useAllFacings {piece = EdgePiece} (holds face)
      (useAllFaces (\f => holdsOnAllFacings {piece = EdgePiece} (holds f)) Refl face) facing)
    where
      ||| 今の位置にピースがはまるなら、面を反時計回りに 90 度回したあとも、はまるかどうか
      holds : Face -> EdgeFacing -> Bool
      holds f = isPlaceableAfterTurn (isPlaceable {piece = EdgePiece}) (rotateEdge f)
  useSameFacing  = useEqualPair
  sameFacingSelf = pairSelf
  samePositionSelf (a, b) = orHere (pairSelf (a, b))
  joinPositions (a, b) d e one other = case (split d one, split e other) of
    (Left Refl,  Left Refl)  => orHere (pairSelf (a, b))
    (Left Refl,  Right Refl) => orSkip ((a, b) == (b, a)) (pairSelf (b, a))
    (Right Refl, Left Refl)  => orSkip ((b, a) == (a, b)) (pairSelf (a, b))
    (Right Refl, Right Refl) => orHere (pairSelf (b, a))
    where
      ||| (a, b) と同じ位置にあるエッジピースの Facing は、(a, b) か、その順を入れ替えたものである
      split : (e : EdgeFacing) -> ((a, b) == e || (b, a) == e) = True -> Either ((a, b) = e) ((b, a) = e)
      split e same = bimap (useEqualPair _ e) (useEqualPair _ e) (useOr same)

||| コーナーピース。はまるのは、3 枚のシールが 1 つの頂点を共有する 3 つの面を向き、
||| その 3 つの面が、外から見て時計回りに並ぶときである
public export
Piece CornerPiece where
  Facing = CornerFacing
  facingOf corner = index (case corner of
    DFR => 0
    DRB => 1
    DBL => 2
    DLF => 3
    URF => 4
    UBR => 5
    ULB => 6
    UFL => 7) . corners
  quarterTurn = rotateCorner
  isPlaceable (a, b, c) = elem (a, b, c) vertices || elem (b, c, a) vertices || elem (c, a, b) vertices
  isSamePosition (a, b, c) other = (a, b, c) == other || (b, c, a) == other || (c, a, b) == other
  isSameFacing = (==)
  allPieces = [DFR, DRB, DBL, DLF, URF, UBR, ULB, UFL]
  holdsOnAllFacings p = holdsOnAllFaces (\a => holdsOnAllFaces (\b => holdsOnAllFaces (\c => p (a, b, c))))

  hasPiece DFR = %search
  hasPiece DRB = %search
  hasPiece DBL = %search
  hasPiece DLF = %search
  hasPiece URF = %search
  hasPiece UBR = %search
  hasPiece ULB = %search
  hasPiece UFL = %search
  facingAfterTurn face corner config = indexNaturality _ _ _
  useAllFacings p yes (a, b, c) =
    useAllFaces (\z => p (a, b, z))
      (useAllFaces (\y => holdsOnAllFaces (\z => p (a, y, z)))
        (useAllFaces (\x => holdsOnAllFaces (\y => holdsOnAllFaces (\z => p (x, y, z)))) yes a) b) c
  staysPlaceable face facing valid = useImplied valid
    (useAllFacings {piece = CornerPiece} (holds face)
      (useAllFaces (\f => holdsOnAllFacings {piece = CornerPiece} (holds f)) Refl face) facing)
    where
      ||| 今の位置にピースがはまるなら、面を反時計回りに 90 度回したあとも、はまるかどうか
      holds : Face -> CornerFacing -> Bool
      holds f = isPlaceableAfterTurn (isPlaceable {piece = CornerPiece}) (rotateCorner f)
  useSameFacing  = useEqualTriple
  sameFacingSelf = tripleSelf
  samePositionSelf (a, b, c) = orHere (tripleSelf (a, b, c))
  joinPositions (a, b, c) d e one other = case (split d one, split e other) of
    (Left Refl,          Left Refl)          => orHere (tripleSelf (a, b, c))
    (Left Refl,          Right (Left Refl))  => orSkip ((a, b, c) == (b, c, a)) (orHere (tripleSelf (b, c, a)))
    (Left Refl,          Right (Right Refl)) => orSkip ((a, b, c) == (c, a, b)) (orSkip ((b, c, a) == (c, a, b)) (tripleSelf (c, a, b)))
    (Right (Left Refl),  Left Refl)          => orSkip ((b, c, a) == (a, b, c)) (orSkip ((c, a, b) == (a, b, c)) (tripleSelf (a, b, c)))
    (Right (Left Refl),  Right (Left Refl))  => orHere (tripleSelf (b, c, a))
    (Right (Left Refl),  Right (Right Refl)) => orSkip ((b, c, a) == (c, a, b)) (orHere (tripleSelf (c, a, b)))
    (Right (Right Refl), Left Refl)          => orSkip ((c, a, b) == (a, b, c)) (orHere (tripleSelf (a, b, c)))
    (Right (Right Refl), Right (Left Refl))  => orSkip ((c, a, b) == (b, c, a)) (orSkip ((a, b, c) == (b, c, a)) (tripleSelf (b, c, a)))
    (Right (Right Refl), Right (Right Refl)) => orHere (tripleSelf (c, a, b))
    where
      ||| (a, b, c) と同じ位置にあるコーナーピースの Facing は、(a, b, c) か、その並びを 1 つか 2 つずらしたものである
      split : (e : CornerFacing) -> ((a, b, c) == e || (b, c, a) == e || (c, a, b) == e) = True ->
              Either ((a, b, c) = e) (Either ((b, c, a) = e) ((c, a, b) = e))
      split e same = bimap (useEqualTriple _ e) (bimap (useEqualTriple _ e) (useEqualTriple _ e) . useOr) (useOr same)

||| すべてのピースの Facing を、allPieces の順に並べたリスト
public export
facings : Piece piece => Configuration -> List (Facing {piece})
facings config = map (\one => facingOf {piece} one config) allPieces

------------------------------------------------------------
-- 回転
------------------------------------------------------------

||| 同じ動かし方を、指定した回数だけ繰り返した結果
public export
repeatTurn : Nat -> (a -> a) -> a -> a
repeatTurn Z     turn = id
repeatTurn (S n) turn = repeatTurn n turn . turn

||| 回転を 1 回行ったあとに、ピースの各シールが向く面
public export
turnBy : Piece piece => Move -> Facing {piece} -> Facing {piece}
turnBy move = let turns = the (Face, Nat) (cast move) in repeatTurn (snd turns) (quarterTurn {piece} (fst turns))

||| 回転の列を先頭から順に行ったあとに、ピースの各シールが向く面
public export
run : Piece piece => List Move -> Facing {piece} -> Facing {piece}
run []              facing = facing
run (move :: moves) facing = run {piece} moves (turnBy {piece} move facing)

||| 回転を 1 回行ったあとの Configuration
public export
turn : Move -> Configuration -> Configuration
turn move = let turns = the (Face, Nat) (cast move) in repeatTurn (snd turns) (turnFace (fst turns))

||| 回転の列を先頭から順に行ったあとの Configuration
public export
turnAll : List Move -> Configuration -> Configuration
turnAll []              config = config
turnAll (move :: moves) config = turnAll moves (turn move config)
