module VerifiedRubiksCube.Cube.WellFormed

import public VerifiedRubiksCube.Cube.Configuration
import Algebra.Solver.Product

%default total

------------------------------------------------------------
-- 3 つの条件
------------------------------------------------------------

||| 現実のルービックキューブとしてありえる Configuration であること
export
record WellFormed (config : Configuration) where
  constructor MkWellFormed
  ||| エッジピースの向きの合計が、位数 2 の巡回群で 0 になる
  edgeOrientationsSumToZero   : addAll config.edges.orientations = 0
  ||| コーナーピースの向きの合計が、位数 3 の巡回群で 0 になる
  cornerOrientationsSumToZero : addAll config.corners.orientations = 0
  ||| エッジピースの位置の置換と、コーナーピースの位置の置換は、parity が等しい
  paritiesAgree               : parity config.edges.positions = parity config.corners.positions

||| solved は WellFormed である
export
solvedIsWellFormed : WellFormed Configuration.solved
solvedIsWellFormed = MkWellFormed Refl Refl Refl

------------------------------------------------------------
-- ルービックキューブは、面を回してもルービックキューブである
------------------------------------------------------------

||| 面を回したあとの向きの合計は、今の合計に、加わる分の合計を足したものである
sumOfTurns : {n, m : Nat} -> (positions : Permutation n) -> (current, added : Vect n (ZMod (S m))) ->
             addAll (current <+> lact positions added) = ZMod.add (addAll current) (addAll added)
sumOfTurns positions current added =
  trans (addAllZip current _) (cong (add (addAll current)) (addAllPermuted positions added))

||| WellFormed な 2 つの Configuration の積は WellFormed である。
||| 3 つの条件は、どれも、Configuration の積を巡回群の和に写す準同型で 0 に写ることなので、kernelProduct から求める
productIsWellFormed : {c, d : Configuration} -> WellFormed c -> WellFormed d -> WellFormed (c <+> d)
productIsWellFormed (MkWellFormed edgeOrientations cornerOrientations parities) (MkWellFormed edgeOrientations' cornerOrientations' parities') = MkWellFormed
  (irrelevantEq (kernelProduct cyclicGroup.mon edgeOrientationSumHomomorphism edgeOrientations edgeOrientations'))
  (irrelevantEq (kernelProduct cyclicGroup.mon cornerOrientationSumHomomorphism cornerOrientations cornerOrientations'))
  (irrelevantEq ((equalIffSumIsZero _ _).rightToLeft
    (kernelProduct cyclicGroup.mon paritySumHomomorphism
      ((equalIffSumIsZero _ _).leftToRight parities) ((equalIffSumIsZero _ _).leftToRight parities'))))
  where
    ||| エッジピースの向きの合計は、Configuration の積を、位数 2 の巡回群の和に写す準同型である
    edgeOrientationSumHomomorphism : Homomorphism (\config : Configuration => addAll config.edges.orientations)
    edgeOrientationSumHomomorphism = MkHomomorphism Refl
      (\first, second => sumOfTurns first.edges.positions first.edges.orientations second.edges.orientations)

    ||| コーナーピースの向きの合計は、Configuration の積を、位数 3 の巡回群の和に写す準同型である
    cornerOrientationSumHomomorphism : Homomorphism (\config : Configuration => addAll config.corners.orientations)
    cornerOrientationSumHomomorphism = MkHomomorphism Refl
      (\first, second => sumOfTurns first.corners.positions first.corners.orientations second.corners.orientations)

    ||| エッジピースの位置の置換の parity と、コーナーピースの位置の置換の parity の和は、
    ||| Configuration の積を、位数 2 の巡回群の和に写す準同型である
    paritySumHomomorphism : Homomorphism (\config : Configuration => add (parity config.edges.positions) (parity config.corners.positions))
    paritySumHomomorphism = MkHomomorphism Refl
      (\first, second => trans
        (cong2 add (parityHomomorphism.mapProduct first.edges.positions second.edges.positions)
                   (parityHomomorphism.mapProduct first.corners.positions second.corners.positions))
        (lemma1324 cyclicGroup.csgrp))

||| 積と、その右の Configuration が WellFormed なら、左の Configuration も WellFormed である
export
leftIsWellFormed : (c, d : Configuration) -> WellFormed (c <+> d) -> WellFormed d -> WellFormed c
leftIsWellFormed c d (MkWellFormed edgeOrientations cornerOrientations parities) (MkWellFormed edgeOrientations' cornerOrientations' parities') = MkWellFormed
  (irrelevantEq $ rightInjective cyclicGroup.grp (trans (sym (sumOfTurns c.edges.positions c.edges.orientations d.edges.orientations)) (trans edgeOrientations (sym edgeOrientations'))))
  (irrelevantEq $ rightInjective cyclicGroup.grp (trans (sym (sumOfTurns c.corners.positions c.corners.orientations d.corners.orientations)) (trans cornerOrientations (sym cornerOrientations'))))
  (irrelevantEq $ rightInjective cyclicGroup.grp
    (trans (sym (parityHomomorphism.mapProduct c.edges.positions d.edges.positions))
      (trans parities
        (trans (parityHomomorphism.mapProduct c.corners.positions d.corners.positions)
          (cong (add (parity c.corners.positions)) (sym parities'))))))

||| solved から、層を 90 度回した Configuration は、どれも WellFormed である
quarterTurnIsWellFormed : (layer : Layer Orbit.pieceCountPerEdge) -> WellFormed (quarterTurn layer)
quarterTurnIsWellFormed (MkLayer U FZ) = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed (MkLayer D FZ) = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed (MkLayer R FZ) = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed (MkLayer L FZ) = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed (MkLayer F FZ) = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed (MkLayer B FZ) = MkWellFormed Refl Refl Refl

||| WellFormed な Configuration は、面の回転を 1 回行っても WellFormed である
turnKeepsWellFormed : (move : Move) -> {config : Configuration} -> WellFormed config -> WellFormed (turn (cast move) config)
turnKeepsWellFormed move wellFormed = go (the (LayerTurn Orbit.pieceCountPerEdge) (cast move)).count
  where
    ||| 層を 90 度回すことを続けても WellFormed である
    go : (k : Nat) -> WellFormed (Morphism.iterate k (<+> quarterTurn (the (LayerTurn Orbit.pieceCountPerEdge) (cast move)).layer) config)
    go Z     = wellFormed
    go (S k) = productIsWellFormed (go k) (quarterTurnIsWellFormed _)

||| WellFormed な Configuration は、面の回転を列の先頭から順に行っても WellFormed である
export
turnAllKeepsWellFormed : (moves : List Move) -> {config : Configuration} -> WellFormed config -> WellFormed (turnAll moves config)
turnAllKeepsWellFormed []              wellFormed = wellFormed
turnAllKeepsWellFormed (move :: moves) wellFormed = turnAllKeepsWellFormed moves (turnKeepsWellFormed move wellFormed)

------------------------------------------------------------
-- 条件からわかること
------------------------------------------------------------

||| 1 個のエッジピースだけ向きがそろっていないルービックキューブはない
export
lastEdgeIsOriented :
  {config : Configuration} -> WellFormed config ->
  (last : Fin Configuration.edgeCount) ->
  ((other : Fin Configuration.edgeCount) ->        -- どのエッジピース other についても、
    Not (other = last) ->                          -- other が last でないなら、
    index other config.edges.orientations = 0) ->  -- other の向きはそろっている
  index last config.edges.orientations = 0         -- このとき、last の向きもそろっている
lastEdgeIsOriented wellFormed last others =
  trans (sym (sumIsSingleTerm config.edges.orientations last others)) (edgeOrientationsSumToZero wellFormed)

||| 1 個のコーナーピースだけ向きがそろっていないルービックキューブはない
export
lastCornerIsOriented :
  {config : Configuration} -> WellFormed config ->
  (last : Fin Configuration.cornerCount) ->
  ((other : Fin Configuration.cornerCount) ->        -- どのコーナーピース other についても、
    Not (other = last) ->                            -- other が last でないなら、
    index other config.corners.orientations = 0) ->  -- other の向きはそろっている
  index last config.corners.orientations = 0         -- このとき、last の向きもそろっている
lastCornerIsOriented wellFormed last others =
  trans (sym (sumIsSingleTerm config.corners.orientations last others)) (cornerOrientationsSumToZero wellFormed)

||| 2 個のコーナーピースだけが入れ替わっているルービックキューブはない
export
lastTwoCornersAreNotSwapped :
  {config : Configuration} -> WellFormed config ->
  config.edges.positions = Permutation.identity ->           -- エッジピースは、どれも solved での位置にある
  (i, j : Fin Configuration.cornerCount) ->
  Not (i = j) ->
  ((other : Fin Configuration.cornerCount) ->                -- どのコーナーピース other についても、
    Not (other = i) -> Not (other = j) ->                    -- other が i でも j でもないなら、
    index other config.corners.positions.images = other) ->  -- other は solved での位置にある
  Not ( index i config.corners.positions.images = j          -- このとき、i と j は入れ替わっていない
      , index j config.corners.positions.images = i )
lastTwoCornersAreNotSwapped wellFormed edgesHome i j differs others (toJ, toI) =
  let even : (parity config.edges.positions = 0) = cong parity edgesHome
      odd = swapIsOdd config.corners.positions i j
              (fromYes (finiteDecAll (\a => finiteDecAll (isOddSwap {n = cornerCount} a))) Refl i j) differs toJ toI others
  in absurd (trans (sym even) (trans (paritiesAgree wellFormed) odd))
