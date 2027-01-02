module VerifiedRubiksCube.Cube.Configuration

import public VerifiedRubiksCube.Algebra.SemidirectProduct
import public VerifiedRubiksCube.Cube.Orbit
import VerifiedRubiksCube.Algebra.Homomorphism
import VerifiedRubiksCube.Algebra.Action
import Data.List
import Data.Vect.Properties
import Deriving.Show
import Derive.Finite

%default total
%language ElabReflection

------------------------------------------------------------
-- ピースの個数
------------------------------------------------------------

||| エッジピースの個数
public export
edgeCount : Nat
edgeCount = 12

||| コーナーピースの個数
public export
cornerCount : Nat
cornerCount = 8

------------------------------------------------------------
-- Configuration
------------------------------------------------------------

||| 1 つの軌道の、ピースの位置と向きの組。位置は置換で、向きは巡回群の元の列で表し、どちらもピースの番号順に並べる。
||| 型の 1 つ目の引数はピースの向きの数で、2 つ目の引数は軌道にあるピースの数である
public export
0 OrbitConfiguration : (orientationCount, pieceCount : Nat) -> Type
OrbitConfiguration orientationCount pieceCount = Semi (Vect pieceCount (ZMod orientationCount)) (Permutation pieceCount)

namespace OrbitConfiguration
  ||| ピースの位置。ピースの番号を、ピースがある位置の番号に写す
  public export
  (.positions) : OrbitConfiguration orientationCount pieceCount -> Permutation pieceCount
  (.positions) = (.right)

  ||| ピースの向き
  public export
  (.orientations) : OrbitConfiguration orientationCount pieceCount -> Vect pieceCount (ZMod orientationCount)
  (.orientations) = (.left)

||| 20 個のピースの位置と向きの組。エッジピースの軌道とコーナーピースの軌道のそれぞれについて、位置と向きを組にしたものである
public export
record Configuration where
  constructor MkConfiguration
  edges   : OrbitConfiguration 2 Configuration.edgeCount
  corners : OrbitConfiguration 3 Configuration.cornerCount

||| i 番目のピースが aligned であること
public export
Aligned : {m : Nat} -> Permutation n -> Vect n (ZMod (S m)) -> Fin n -> Type
Aligned positions turns i = (index i positions.images, index i turns) = (i, 0)

||| Configuration の積。左の Configuration に、solved を右の Configuration にする回し方をしたものである。
||| 軌道ごとに、位置と向きの組の半直積の積をとる
public export
Prelude.Semigroup Configuration where
  c <+> d = MkConfiguration (c.edges <+> d.edges) (c.corners <+> d.corners)

||| Configuration の積の単位元。どの軌道でも、位置の置換は恒等置換で、向きはどれも 0 である
public export
Prelude.Monoid Configuration where
  neutral = MkConfiguration Prelude.neutral Prelude.neutral

||| 20 個のピースがどれも aligned である Configuration
public export
solved : Configuration
solved = Prelude.neutral

------------------------------------------------------------
-- 層の回転
------------------------------------------------------------

||| solved から、指定した層を軸の正の側から見て時計回りに 90 度回した Configuration
public export
quarterTurn : Layer Orbit.pieceCountPerEdge -> Configuration
quarterTurn layer@(MkLayer face depth) = MkConfiguration
  (MkSemi (turnOrientations {orbit = EdgeOrbit} layer) (turnPositions {orbit = EdgeOrbit} layer))
  (MkSemi (turnOrientations {orbit = CornerOrbit} layer) (turnPositions {orbit = CornerOrbit} layer))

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

  %runElab derive "Move" [Finite]

||| 回転を記法のとおりの文字列にする
export
%hint
showMove : Show Move
showMove = %runElab derive

||| 面の回転を、その面の層の回転に直す。SiGN 記法と同じく、面を時計回りに 90 度回すことは、その面の層を 1 回回すことである
public export
Cast Move (LayerTurn Orbit.pieceCountPerEdge) where
  cast U  = MkLayerTurn (MkLayer U 0) 1
  cast U2 = MkLayerTurn (MkLayer U 0) 2
  cast U' = MkLayerTurn (MkLayer U 0) 3
  cast D  = MkLayerTurn (MkLayer D 0) 1
  cast D2 = MkLayerTurn (MkLayer D 0) 2
  cast D' = MkLayerTurn (MkLayer D 0) 3
  cast R  = MkLayerTurn (MkLayer R 0) 1
  cast R2 = MkLayerTurn (MkLayer R 0) 2
  cast R' = MkLayerTurn (MkLayer R 0) 3
  cast L  = MkLayerTurn (MkLayer L 0) 1
  cast L2 = MkLayerTurn (MkLayer L 0) 2
  cast L' = MkLayerTurn (MkLayer L 0) 3
  cast F  = MkLayerTurn (MkLayer F 0) 1
  cast F2 = MkLayerTurn (MkLayer F 0) 2
  cast F' = MkLayerTurn (MkLayer F 0) 3
  cast B  = MkLayerTurn (MkLayer B 0) 1
  cast B2 = MkLayerTurn (MkLayer B 0) 2
  cast B' = MkLayerTurn (MkLayer B 0) 3

||| 層の回転を行ったあとの Configuration。層を 90 度回すことを、回す回数だけ続ける。
public export
turn : LayerTurn Orbit.pieceCountPerEdge -> Configuration -> Configuration
turn layerTurn = Morphism.iterate layerTurn.count (<+> quarterTurn layerTurn.layer)

||| 面の回転を、列の先頭から順に行ったあとの Configuration
public export
turnAll : List Move -> Configuration -> Configuration
turnAll moves config = foldl (\current, move => turn (cast move) current) config moves

||| 回し方の列は、Configuration を、列の先頭から順に回して右から動かす
RAct Configuration (List Move) where
  ract config moves = turnAll moves config
  ractNeutral _ = Refl
  ractCompose config front back = foldlAppend _ config front back

------------------------------------------------------------
-- aligned と solved の性質
------------------------------------------------------------

||| どのピースも aligned なら、位置の置換は恒等置換で、向きはどれも 0 である
export
allAlignedImpliesIdentity : {n, m : Nat} -> (positions : Permutation n) -> (turns : Vect n (ZMod (S m))) ->
                            ((i : Fin n) -> Aligned positions turns i) ->
                            (positions = Permutation.identity, turns = replicate n 0)
allAlignedImpliesIdentity positions turns yes =
  ( samePermutation _ _ (vectorExtensionality _ _ (\i => trans (cong fst (yes i)) (sym (indexRange i))))
  , vectorExtensionality _ _ (\i => trans (cong snd (yes i)) (sym (indexReplicate i 0))))

------------------------------------------------------------
-- 積の性質
------------------------------------------------------------

||| 面を回したあとのピースの向きは、今の向きに、そのピースが今ある位置で加わる分を足したものである
export
indexTurns : {m : Nat} -> (positions : Permutation n) -> (current, added : Vect n (ZMod (S m))) -> (i : Fin n) ->
             index i (current <+> lact positions added) = ZMod.add (index i current) (index (index i positions.images) added)
indexTurns positions current added i =
  trans (zipWithIndexLinear add current _ i) (cong (add (index i current)) (indexNaturality i (\j => index j added) positions.images))

||| Configuration は、積についてモノイドをなす。軌道ごとの、位置と向きの組の半直積がモノイドをなすことから求める
configurationMonoid : Algebra.Group.Monoid Configuration Prelude.neutral (<+>)
configurationMonoid = MkMonoid (productAssociative _ _ _) (productNeutral _) (neutralProduct _)
  where
    ||| 1 つの軌道の、位置と向きの組の半直積は、モノイドをなす
    orbitMonoid : {orientationCount, pieceCount : Nat} ->
                  Algebra.Group.Monoid (OrbitConfiguration (S orientationCount) pieceCount) Prelude.neutral (<+>)
    orbitMonoid = semidirectProductMonoid (vectMonoid cyclicGroup.mon) permutationMonoid

    ||| 積は結合的である
    productAssociative : (c, d, e : Configuration) -> c <+> (d <+> e) = (c <+> d) <+> e
    productAssociative (MkConfiguration _ _) (MkConfiguration _ _) (MkConfiguration _ _) =
      cong2 MkConfiguration orbitMonoid.associative orbitMonoid.associative

    ||| solved は積の右単位元である
    productNeutral : (config : Configuration) -> config <+> Prelude.neutral = config
    productNeutral (MkConfiguration _ _) = cong2 MkConfiguration orbitMonoid.rightNeutral orbitMonoid.rightNeutral

    ||| solved は積の左単位元である
    neutralProduct : (config : Configuration) -> Prelude.neutral <+> config = config
    neutralProduct (MkConfiguration _ _) = cong2 MkConfiguration orbitMonoid.leftNeutral orbitMonoid.leftNeutral

||| どの Configuration も、すべてのピースが aligned なら solved である
export
allAlignedImpliesSolved : (config : Configuration) ->
                          ((i : Fin Configuration.edgeCount) -> Aligned config.edges.positions config.edges.orientations i) ->
                          ((i : Fin Configuration.cornerCount) -> Aligned config.corners.positions config.corners.orientations i) ->
                          config = Configuration.solved
allAlignedImpliesSolved (MkConfiguration (MkSemi xs p) (MkSemi ys q)) edges corners =
  let (sameP, sameXs) = allAlignedImpliesIdentity p xs edges
      (sameQ, sameYs) = allAlignedImpliesIdentity q ys corners
  in cong2 MkConfiguration (cong2 MkSemi sameXs sameP) (cong2 MkSemi sameYs sameQ)

||| 層の回転を行うことは、solved に同じ層の回転を行った Configuration を右から掛けることである
turnIsProduct : (layerTurn : LayerTurn Orbit.pieceCountPerEdge) -> (config : Configuration) ->
                turn layerTurn config = config <+> turn layerTurn Configuration.solved
turnIsProduct layerTurn config = go layerTurn.count
  where
    ||| 層を 90 度回すことを続けても、solved に同じ回転をした Configuration を掛けることと同じである
    go : (k : Nat) -> Morphism.iterate k (<+> quarterTurn layerTurn.layer) config =
                      config <+> Morphism.iterate k (<+> quarterTurn layerTurn.layer) Configuration.solved
    go Z     = sym configurationMonoid.rightNeutral
    go (S k) = trans (cong (<+> quarterTurn layerTurn.layer) (go k))
                 (sym (configurationMonoid.associative {u = config} {w = quarterTurn layerTurn.layer}))

||| 面の回転の列から、solved に各回転を行った Configuration を、列の先頭から順に掛けた積を求める
public export
turnProduct : List Move -> Configuration
turnProduct moves = foldr (\move, rest => turn (cast move) Configuration.solved <+> rest) Prelude.neutral moves

||| turnProduct は、列の連結を Configuration の積に移す準同型である
turnProductHomomorphism : Homomorphism Configuration.turnProduct
turnProductHomomorphism = MkHomomorphism Refl productOfAppend
  where
    ||| 2 つの列を連結した列の turnProduct は、それぞれの列の turnProduct の積である
    productOfAppend : (front, back : List Move) -> turnProduct (front ++ back) = turnProduct front <+> turnProduct back
    productOfAppend []              back = sym configurationMonoid.leftNeutral
    productOfAppend (move :: front) back =
      trans (cong (turn (cast move) Configuration.solved <+>) (productOfAppend front back)) configurationMonoid.associative

||| 面の回転の列を start に行うことは、start にその列の turnProduct を右から掛けることである
isTurnProduct : (items : List Move) -> (start : Configuration) -> turnAll items start = start <+> turnProduct items
isTurnProduct = listRActEq (\start, items => turnAll items start) (\start, items => start <+> turnProduct items)
  (\_ => Refl)
  (\start, front, back => foldlAppend _ start front back)
  (\_ => configurationMonoid.rightNeutral)
  (\start, front, back => trans (cong (start <+>) (turnProductHomomorphism.mapProduct front back)) configurationMonoid.associative)
  (\start, item => trans (turnIsProduct (cast item) start)
    (cong (start <+>) (sym configurationMonoid.rightNeutral)))

||| 面の回転を列の先頭から順に行うことは、solved に同じ列の回転を行った Configuration を右から掛けることである
export
turnAllIsProduct : (moves : List Move) -> (config : Configuration) ->
                   turnAll moves config = config <+> turnAll moves Configuration.solved
turnAllIsProduct moves config =
  trans (isTurnProduct moves config) (cong (config <+>) (sym (trans (isTurnProduct moves solved) configurationMonoid.leftNeutral)))

||| solved に面の回転の列を行った Configuration は、その列の turnProduct である
export
turnAllSolved : (moves : List Move) -> turnAll moves Configuration.solved = turnProduct moves
turnAllSolved moves = trans (isTurnProduct moves Configuration.solved) configurationMonoid.leftNeutral
