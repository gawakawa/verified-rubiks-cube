module Configuration

import public Permutation
import Data.List
import Data.Vect.Properties
import Deriving.Show

%default total
%language ElabReflection

||| ルービックキューブの 6 つの面。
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

------------------------------------------------------------
-- ピース
------------------------------------------------------------

||| 12 個のエッジピース。付いているシールの文字を並べて名前とする。
||| 位置も、その場所が面している面の文字を並べて、同じ名前で呼ぶ
public export
data EdgePiece = DF | DR | DB | DL | FR | BR | BL | FL | UF | UR | UB | UL

||| 8 個のコーナーピース。付いているシールの文字を並べて名前とする。
||| 位置も、その場所が面している面の文字を並べて、同じ名前で呼ぶ
public export
data CornerPiece = DFR | DRB | DBL | DLF | URF | UBR | ULB | UFL

||| エッジピースを、その名前の文字列にする
export
%hint
showEdgePiece : Show EdgePiece
showEdgePiece = %runElab derive

||| コーナーピースを、その名前の文字列にする
export
%hint
showCornerPiece : Show CornerPiece
showCornerPiece = %runElab derive

||| 名前の文字列をエッジピースに直す。どのエッジピースの名前でもなければ Nothing を返す
export
Cast String (Maybe EdgePiece) where
  cast word = Data.List.find (\piece => show piece == word)
    [DF, DR, DB, DL, FR, BR, BL, FL, UF, UR, UB, UL]

||| 名前の文字列をコーナーピースに直す。どのコーナーピースの名前でもなければ Nothing を返す
export
Cast String (Maybe CornerPiece) where
  cast word = Data.List.find (\piece => show piece == word)
    [DFR, DRB, DBL, DLF, URF, UBR, ULB, UFL]

||| エッジピースの個数
public export
edgeCount : Nat
edgeCount = 12

||| コーナーピースの個数
public export
cornerCount : Nat
cornerCount = 8

||| エッジピースの番号。置換には整数を使うので、名前を整数に直す
public export
Cast EdgePiece (Fin Configuration.edgeCount) where
  cast DF = 0
  cast DR = 1
  cast DB = 2
  cast DL = 3
  cast FR = 4
  cast BR = 5
  cast BL = 6
  cast FL = 7
  cast UF = 8
  cast UR = 9
  cast UB = 10
  cast UL = 11

||| コーナーピースの番号。置換には整数を使うので、名前を整数に直す
public export
Cast CornerPiece (Fin Configuration.cornerCount) where
  cast DFR = 0
  cast DRB = 1
  cast DBL = 2
  cast DLF = 3
  cast URF = 4
  cast UBR = 5
  cast ULB = 6
  cast UFL = 7

||| エッジピースの位置を表す置換
public export
EdgePermutation : Type
EdgePermutation = Permutation edgeCount

||| コーナーピースの位置を表す置換
public export
CornerPermutation : Type
CornerPermutation = Permutation cornerCount

||| ピースのある位置の名前を番号順に並べた列から作った、位置の置換
public export
arrange : Cast piece (Fin n) => (positions : Vect n piece) ->
          {auto 0 distinct : isInjective (map (cast {to = Fin n}) positions) = True} -> Permutation n
arrange positions = MkPermutation (map cast positions) distinct

||| エッジピースの裏返りを表す、位数 2 の巡回群
public export
EdgeFlip : Type
EdgeFlip = Cyclic 2

||| コーナーピースのひねりを表す、位数 3 の巡回群
public export
CornerTwist : Type
CornerTwist = Cyclic 3

||| 裏返りもひねりもないこと
public export
oriented : {n : Nat} -> Cyclic (S n)
oriented = 0

||| エッジピースの裏返り
public export
flipped : EdgeFlip
flipped = 1

||| コーナーピースの右ひねり
public export
twistedRight : CornerTwist
twistedRight = 1

||| コーナーピースの左ひねり
public export
twistedLeft : CornerTwist
twistedLeft = 2

------------------------------------------------------------
-- Configuration
------------------------------------------------------------

||| 20 個のピースの位置と、裏返りやひねりの組。どの列も、ピースの番号順に並べる
public export
record Configuration where
  constructor MkConfiguration
  ||| エッジピースの位置。ピースの番号を、位置の番号に写す
  edgePositions   : EdgePermutation
  ||| エッジピースの裏返り
  edgeFlips       : Vect Configuration.edgeCount EdgeFlip
  ||| コーナーピースの位置。ピースの番号を、位置の番号に写す
  cornerPositions : CornerPermutation
  ||| コーナーピースのひねり
  cornerTwists    : Vect Configuration.cornerCount CornerTwist

||| i 番目のピースが aligned かどうか
public export
isAligned : {m : Nat} -> Permutation n -> Vect n (Cyclic (S m)) -> Fin n -> Bool
isAligned positions turns i = index i positions.images == i && index i turns == 0

||| 20 個のピースがどれも aligned である Configuration
public export
solved : Configuration
solved = MkConfiguration identity (replicate edgeCount 0) identity (replicate cornerCount 0)

||| 面を回したあとの裏返りやひねり。今の裏返りやひねりに、それぞれのピースが今ある位置で加わる分を足す
public export
addTurns : {m : Nat} -> Permutation n -> (current, added : Vect n (Cyclic (S m))) -> Vect n (Cyclic (S m))
addTurns positions current added = zipWith Cyclic.add current (map (\i => index i added) positions.images)

||| Configuration の積。左の Configuration に、solved を右の Configuration にする回し方をしたものである。
||| 位置の置換を合成し、裏返りとひねりを足す
public export
(*) : Configuration -> Configuration -> Configuration
c * d = MkConfiguration
  (compose c.edgePositions d.edgePositions)
  (addTurns c.edgePositions c.edgeFlips d.edgeFlips)
  (compose c.cornerPositions d.cornerPositions)
  (addTurns c.cornerPositions c.cornerTwists d.cornerTwists)

------------------------------------------------------------
-- 面の回転
------------------------------------------------------------

||| solved から、指定した面を時計回りに 90 度回した Configuration
public export
quarterTurn : Face -> Configuration
quarterTurn U = MkConfiguration
  (arrange [DF, DR, DB, DL, FR, BR, BL, FL, UL, UF, UR, UB])
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (arrange [DFR, DRB, DBL, DLF, UFL, URF, UBR, ULB])
  [0, 0, 0, 0, 0, 0, 0, 0]
quarterTurn D = MkConfiguration
  (arrange [DR, DB, DL, DF, FR, BR, BL, FL, UF, UR, UB, UL])
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (arrange [DRB, DBL, DLF, DFR, URF, UBR, ULB, UFL])
  [0, 0, 0, 0, 0, 0, 0, 0]
quarterTurn R = MkConfiguration
  (arrange [DF, FR, DB, DL, UR, DR, BL, FL, UF, BR, UB, UL])
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (arrange [URF, DFR, DBL, DLF, UBR, DRB, ULB, UFL])
  [2, 1, 0, 0, 1, 2, 0, 0]
quarterTurn L = MkConfiguration
  (arrange [DF, DR, DB, BL, FR, BR, UL, DL, UF, UR, UB, FL])
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (arrange [DFR, DRB, ULB, DBL, URF, UBR, UFL, DLF])
  [0, 0, 2, 1, 0, 0, 1, 2]
quarterTurn F = MkConfiguration
  (arrange [FL, DR, DB, DL, DF, BR, BL, UF, FR, UR, UB, UL])
  [1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0]
  (arrange [DLF, DRB, DBL, UFL, DFR, UBR, ULB, URF])
  [1, 0, 0, 2, 2, 0, 0, 1]
quarterTurn B = MkConfiguration
  (arrange [DF, DR, BR, DL, FR, UB, DB, FL, UF, UR, BL, UL])
  [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0]
  (arrange [DFR, UBR, DRB, DLF, URF, ULB, DBL, UFL])
  [0, 2, 1, 0, 0, 1, 2, 0]

||| 指定した面を時計回りに 90 度回したあとの Configuration
public export
turnFace : Face -> Configuration -> Configuration
turnFace face config = config * quarterTurn face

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

||| 回す面と、その面を時計回りに 90 度ずつ回す回数に直す
public export
Cast Move (Face, Nat) where
  cast U  = (U, 1)
  cast U2 = (U, 2)
  cast U' = (U, 3)
  cast D  = (D, 1)
  cast D2 = (D, 2)
  cast D' = (D, 3)
  cast R  = (R, 1)
  cast R2 = (R, 2)
  cast R' = (R, 3)
  cast L  = (L, 1)
  cast L2 = (L, 2)
  cast L' = (L, 3)
  cast F  = (F, 1)
  cast F2 = (F, 2)
  cast F' = (F, 3)
  cast B  = (B, 1)
  cast B2 = (B, 2)
  cast B' = (B, 3)

||| 回転を 1 回行ったあとの Configuration
public export
turn : Move -> Configuration -> Configuration
turn move = let (face, count) = the (Face, Nat) (cast move) in Cyclic.iterate count (turnFace face)

||| 回転の列を先頭から順に行ったあとの Configuration
public export
turnAll : List Move -> Configuration -> Configuration
turnAll []              config = config
turnAll (move :: moves) config = turnAll moves (turn move config)

------------------------------------------------------------
-- aligned と solved の性質
------------------------------------------------------------

||| aligned なピースは、自分と同じ名前の位置にあり、裏返りもひねりもない
export
useAligned : {m : Nat} -> (positions : Permutation n) -> (turns : Vect n (Cyclic (S m))) -> (i : Fin n) ->
             isAligned positions turns i = True -> (index i positions.images = i, index i turns = 0)
useAligned positions turns i yes =
  ( equalsMeansSame _ _ (andLeft (index i positions.images == i) (index i turns == 0) yes)
  , equalsMeansSame _ _ (andRight (index i positions.images == i) (index i turns == 0) yes))

||| 自分と同じ名前の位置にあり、裏返りもひねりもないピースは、aligned である
export
makeAligned : {m : Nat} -> (positions : Permutation n) -> (turns : Vect n (Cyclic (S m))) -> (i : Fin n) ->
              index i positions.images = i -> index i turns = 0 -> isAligned positions turns i = True
makeAligned positions turns i home oriented = rewrite home in rewrite oriented in rewrite equalsItself i in Refl

||| どのピースも aligned なら、位置の置換は恒等置換で、裏返りやひねりはどれも 0 である
export
allAlignedImpliesIdentity : {n, m : Nat} -> (positions : Permutation n) -> (turns : Vect n (Cyclic (S m))) ->
                            ((i : Fin n) -> isAligned positions turns i = True) ->
                            (positions = Permutation.identity, turns = replicate n 0)
allAlignedImpliesIdentity positions turns yes =
  ( samePermutation _ _ (vectorExtensionality _ _ (\i => trans (fst (useAligned positions turns i (yes i))) (sym (indexAllFins i))))
  , vectorExtensionality _ _ (\i => trans (snd (useAligned positions turns i (yes i))) (sym (indexReplicate i 0))))

------------------------------------------------------------
-- 積の性質
------------------------------------------------------------

||| 面を回したあとの i 番目のピースの裏返りやひねりは、今の値に、今ある位置で加わる分を足したものである
export
indexTurns : {m : Nat} -> (positions : Permutation n) -> (current, added : Vect n (Cyclic (S m))) -> (i : Fin n) ->
             index i (addTurns positions current added) = Cyclic.add (index i current) (index (index i positions.images) added)
indexTurns positions current added i =
  trans (zipWithIndexLinear add current _ i) (cong (add (index i current)) (indexNaturality i (\j => index j added) positions.images))

||| 裏返りやひねりを続けて足す順序は、結果を変えない
addTurnsAssociative : {m : Nat} -> (p, q : Permutation n) -> (xs, ys, zs : Vect n (Cyclic (S m))) ->
                      addTurns p xs (addTurns q ys zs) = addTurns (compose p q) (addTurns p xs ys) zs
addTurnsAssociative p q xs ys zs = vectorExtensionality _ _ $ \i =>
  rewrite indexTurns p xs (addTurns q ys zs) i in
  rewrite indexTurns q ys zs (index i p.images) in
  rewrite indexTurns (compose p q) (addTurns p xs ys) zs i in
  rewrite indexTurns p xs ys i in
  rewrite indexCompose p q i in
  cyclicGroup.associative

||| 0 をどのピースに足しても、裏返りやひねりは変わらない
addTurnsZero : {n, m : Nat} -> (p : Permutation n) -> (xs : Vect n (Cyclic (S m))) -> addTurns p xs (replicate n 0) = xs
addTurnsZero p xs = vectorExtensionality _ _ $ \i =>
  rewrite indexTurns p xs (replicate n 0) i in
  rewrite indexReplicate (index i p.images) (the (Cyclic (S m)) 0) in
  cyclicGroup.rightNeutral

||| solved の裏返りやひねりに足すと、足した分そのものになる
addTurnsToZero : {n, m : Nat} -> (xs : Vect n (Cyclic (S m))) -> addTurns Permutation.identity (replicate n 0) xs = xs
addTurnsToZero xs = vectorExtensionality _ _ $ \i =>
  rewrite indexTurns identity (replicate n 0) xs i in
  rewrite indexReplicate i (the (Cyclic (S m)) 0) in
  cong (\j => index j xs) (indexAllFins i)

||| 4 つの成分がそれぞれ等しい 2 つの Configuration は等しい
sameConfiguration : {0 p, p' : EdgePermutation} -> {0 xs, xs' : Vect Configuration.edgeCount EdgeFlip} ->
                    {0 q, q' : CornerPermutation} -> {0 ys, ys' : Vect Configuration.cornerCount CornerTwist} ->
                    p = p' -> xs = xs' -> q = q' -> ys = ys' -> MkConfiguration p xs q ys = MkConfiguration p' xs' q' ys'
sameConfiguration Refl Refl Refl Refl = Refl

||| 積は結合的である
productAssociative : (c, d, e : Configuration) -> c * (d * e) = (the Configuration (c * d)) * e
productAssociative (MkConfiguration p xs q ys) (MkConfiguration p' xs' q' ys') (MkConfiguration p'' xs'' q'' ys'') =
  sameConfiguration (composeAssociative p p' p'') (addTurnsAssociative p p' xs xs' xs'')
                    (composeAssociative q q' q'') (addTurnsAssociative q q' ys ys' ys'')

||| solved は積の右単位元である
productSolved : (config : Configuration) -> config * Configuration.solved = config
productSolved (MkConfiguration p xs q ys) =
  sameConfiguration (identityRight p) (addTurnsZero p xs) (identityRight q) (addTurnsZero q ys)

||| solved は積の左単位元である
solvedProduct : (config : Configuration) -> Configuration.solved * config = config
solvedProduct (MkConfiguration p xs q ys) =
  sameConfiguration (identityLeft p) (addTurnsToZero xs) (identityLeft q) (addTurnsToZero ys)

||| Configuration は、積についてモノイドをなす
export
configurationMonoid : Monoid Configuration Configuration.solved (*)
configurationMonoid = MkMonoid (productAssociative _ _ _) (productSolved _) (solvedProduct _)

||| どの Configuration も、すべてのピースが aligned なら solved である
export
allAlignedImpliesSolved : (config : Configuration) ->
                          ((i : Fin Configuration.edgeCount) -> isAligned config.edgePositions config.edgeFlips i = True) ->
                          ((i : Fin Configuration.cornerCount) -> isAligned config.cornerPositions config.cornerTwists i = True) ->
                          config = Configuration.solved
allAlignedImpliesSolved (MkConfiguration p xs q ys) edges corners =
  let (sameP, sameXs) = allAlignedImpliesIdentity p xs edges
      (sameQ, sameYs) = allAlignedImpliesIdentity q ys corners
  in sameConfiguration sameP sameXs sameQ sameYs

||| 回転を 1 回行うことは、solved にその回転を行った Configuration を右から掛けることである
turnIsProduct : (move : Move) -> (config : Configuration) -> turn move config = config * turn move Configuration.solved
turnIsProduct move config with (the (Face, Nat) (cast move))
  _ | (face, count) = go face count
  where
    ||| 90 度の回転を k 回続けても、solved に同じ回転をした Configuration を掛けることと同じである
    go : (side : Face) -> (k : Nat) -> Cyclic.iterate k (turnFace side) config = config * Cyclic.iterate k (turnFace side) Configuration.solved
    go side Z     = sym configurationMonoid.rightNeutral
    go side (S k) = trans (cong (* quarterTurn side) (go side k)) (sym configurationMonoid.associative)

||| 回転の列を行うことは、solved にその列を行った Configuration を右から掛けることである
export
turnAllIsProduct : (moves : List Move) -> (config : Configuration) ->
                   turnAll moves config = config * turnAll moves Configuration.solved
turnAllIsProduct []              config = sym configurationMonoid.rightNeutral
turnAllIsProduct (move :: moves) config =
  trans (turnAllIsProduct moves (turn move config))
    (trans (cong (* turnAll moves solved) (turnIsProduct move config))
      (trans (sym configurationMonoid.associative)
        (cong (config *) (sym (turnAllIsProduct moves (turn move solved))))))
