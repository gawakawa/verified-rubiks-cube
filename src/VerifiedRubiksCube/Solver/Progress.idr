module VerifiedRubiksCube.Solver.Progress

import public VerifiedRubiksCube.Cube.WellFormed
import public VerifiedRubiksCube.Solver.MoveTable
import Data.Bool.Decidable
import public Data.DPair
import Data.Fin.Extra
import Data.List
import Data.List.Quantifiers
import Data.Nat.Order.Properties

%default total

------------------------------------------------------------
-- 1. 面を回したあとも aligned であること
------------------------------------------------------------

||| エッジピース edge の、今の位置と向き
edgeState : Configuration -> Fin Configuration.edgeCount -> (Fin Configuration.edgeCount, ZMod 2)
edgeState config edge = (index edge config.edges.positions.images, index edge config.edges.orientations)

||| コーナーピース corner の、今の位置と向き
cornerState : Configuration -> Fin Configuration.cornerCount -> (Fin Configuration.cornerCount, ZMod 3)
cornerState config corner = (index corner config.corners.positions.images, index corner config.corners.orientations)

||| 面を回したあとのエッジピースの位置と向きは、回す前の位置と向きだけで決まる
edgeStateAfter :
  (moves : List Move) -> (config : Configuration) -> (edge : Fin Configuration.edgeCount) ->
  edgeState (turnAll moves config) edge = turnEdge moves (edgeState config edge)
edgeStateAfter moves config edge =
  trans (cong (\c => edgeState c edge) (trans (turnAllIsProduct moves config) (cong (config <+>) (turnAllSolved moves))))
    (cong2 MkPair (indexCompose config.edges.positions (turnProduct moves).edges.positions edge)
                  (indexTurns config.edges.positions config.edges.orientations (turnProduct moves).edges.orientations edge))

||| 面を回したあとのコーナーピースの位置と向きは、回す前の位置と向きだけで決まる
cornerStateAfter :
  (moves : List Move) -> (config : Configuration) -> (corner : Fin Configuration.cornerCount) ->
  cornerState (turnAll moves config) corner = turnCorner moves (cornerState config corner)
cornerStateAfter moves config corner =
  trans (cong (\c => cornerState c corner) (trans (turnAllIsProduct moves config) (cong (config <+>) (turnAllSolved moves))))
    (cong2 MkPair (indexCompose config.corners.positions (turnProduct moves).corners.positions corner)
                  (indexTurns config.corners.positions config.corners.orientations (turnProduct moves).corners.orientations corner))

||| 回転が先頭から n 個のエッジピースを aligned に保つかどうかは、solved で確かめれば十分である
0 edgesStay :
  (moves : List Move) -> (config : Configuration) ->
  EdgesAlignedUpTo n (turnProduct moves) ->                   -- solved を回しても、先頭から n 個のエッジピースが aligned のままなら、
  EdgesAlignedUpTo n config ->                                -- その n 個が aligned な Configuration は、
  EdgesAlignedUpTo n (turnAll moves config)                   -- 回しても、その n 個が aligned のままである
edgesStay moves config keeps before edge less =
  trans (edgeStateAfter moves config edge) (trans (cong (turnEdge moves) (before edge less)) (keeps edge less))

||| 回転が先頭から n 個のコーナーピースを aligned に保つかどうかは、solved で確かめれば十分である
0 cornersStay :
  (moves : List Move) -> (config : Configuration) ->
  CornersAlignedUpTo n (turnProduct moves) ->                   -- solved を回しても、先頭から n 個のコーナーピースが aligned のままなら、
  CornersAlignedUpTo n config ->                                -- その n 個が aligned な Configuration は、
  CornersAlignedUpTo n (turnAll moves config)                   -- 回しても、その n 個が aligned のままである
cornersStay moves config keeps before corner less =
  trans (cornerStateAfter moves config corner) (trans (cong (turnCorner moves) (before corner less)) (keeps corner less))

------------------------------------------------------------
-- 2. 表は網羅的であること
------------------------------------------------------------

||| エッジピースの表は、どれも網羅的である
edgeTablesCover :
  (edge : Fin Configuration.edgeCount) ->                                -- どのエッジピースの表にも、
  (position : Fin Configuration.edgeCount) -> (orientation : ZMod 2) ->  -- どの位置と、どの向きについても、
  Not (LT (finToNat position) (finToNat edge)) ->                        -- 先に aligned にしたピースの位置と、
  (edge = Orbit.edgeOrbitIso.to UR -> orientation = 0) ->                -- 向きがそろっていない UR を除いて、
  Any (\row =>                                                           -- 対応する行がある
    (Orbit.edgeOrbitIso.to row.position, row.orientation) = (position, orientation)) (edgeTable edge)
edgeTablesCover = fromYes (finiteDecAll $ \edge => finiteDecAll $ \position => finiteDecAll $ \orientation =>
  implies (negateDec (isLT (finToNat position) (finToNat edge)))
    (implies (implies (decEq edge (edgeOrbitIso.to UR)) (decEq orientation 0))
      (any (\row => decEq (edgeOrbitIso.to row.position, row.orientation) (position, orientation)) (edgeTable edge)))) Refl

||| コーナーピースの表は、どれも網羅的である
cornerTablesCover :
  (corner : Fin Configuration.cornerCount) ->                                                -- どのコーナーピースの表にも、
  (position : Fin Configuration.cornerCount) -> (orientation : ZMod 3) ->                    -- どの位置と、どの向きについても、
  Not (LT (finToNat position) (finToNat corner)) ->                                          -- 先に aligned にしたピースの位置と、
  (corner = Orbit.cornerOrbitIso.to UBR -> Not (position = Orbit.cornerOrbitIso.to URF)) ->  -- URF の位置にある UBR と、
  (corner = Orbit.cornerOrbitIso.to URF -> orientation = 0) ->                               -- 向きがそろっていない URF を除いて、
  Any (\row =>                                                                               -- 対応する行がある
    (Orbit.cornerOrbitIso.to row.position, row.orientation) = (position, orientation)) (cornerTable corner)
cornerTablesCover = fromYes (finiteDecAll $ \corner => finiteDecAll $ \position => finiteDecAll $ \orientation =>
  implies (negateDec (isLT (finToNat position) (finToNat corner)))
    (implies (implies (decEq corner (cornerOrbitIso.to UBR)) (negateDec (decEq position (cornerOrbitIso.to URF))))
      (implies (implies (decEq corner (cornerOrbitIso.to URF)) (decEq orientation 0))
        (any (\row => decEq (cornerOrbitIso.to row.position, row.orientation) (position, orientation)) (cornerTable corner))))) Refl

------------------------------------------------------------
-- 3. 表に行がない場合は起こらないこと
------------------------------------------------------------

||| 先頭から n 個のピースが aligned なら、ほかのピースは、その n 個の位置にはない
isElsewhere :
  (positions : Permutation k) -> (turns : Vect k (ZMod (S m))) -> (piece : Fin k) ->
  ((i : Fin k) -> LT (finToNat i) n -> Aligned positions turns i) ->  -- 先頭から n 個のピースが aligned で、
  Not (LT (finToNat piece) n) ->                                      -- piece がその n 個に入っていないなら、
  Not (LT (finToNat (index piece positions.images)) n)                -- piece は、その n 個の位置にはない
isElsewhere positions turns piece before new listed =
  let 0 same : (index piece positions.images = piece) = injective @{indexInjective positions} (cong fst (before _ listed))
  in void (new (replace {p = \i => LT (finToNat i) n} same listed))

||| ほかのエッジピースがどれも aligned なら、UR の向きはそろっている
urIsOriented :
  (config : Configuration) -> WellFormed config ->
  EdgesAlignedUpTo (finToNat {n = Configuration.edgeCount} (Orbit.edgeOrbitIso.to UR)) config ->  -- UR より前のエッジピースが aligned なら、
  index (Orbit.edgeOrbitIso.to UR) config.edges.orientations = 0                                  -- UR の向きはそろっている
urIsOriented config wellFormed before = lastEdgeIsOriented wellFormed (edgeOrbitIso.to UR) (\other, differs =>
  cong snd (before other
    (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (edgeOrbitIso.to UR)))
      (isLT (finToNat i) (finToNat {n = Configuration.edgeCount} (edgeOrbitIso.to UR))))) Refl other differs)))

||| ほかのコーナーピースがどれも aligned なら、URF の向きはそろっている
urfIsOriented :
  (config : Configuration) -> WellFormed config ->
  CornersAlignedUpTo (finToNat {n = Configuration.cornerCount} (Orbit.cornerOrbitIso.to URF)) config ->  -- URF より前のコーナーピースが aligned なら、
  index (Orbit.cornerOrbitIso.to URF) config.corners.orientations = 0                                    -- URF の向きはそろっている
urfIsOriented config wellFormed before = lastCornerIsOriented wellFormed (cornerOrbitIso.to URF) (\other, differs =>
  cong snd (before other
    (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cornerOrbitIso.to URF)))
      (isLT (finToNat i) (finToNat {n = Configuration.cornerCount} (cornerOrbitIso.to URF))))) Refl other differs)))

||| UBR と URF のほかのピースがどれも aligned なら、UBR は URF の位置にはない
ubrIsNotAtURF :
  (config : Configuration) -> WellFormed config ->
  EdgesAlignedUpTo Configuration.edgeCount config ->                                                       -- すべてのエッジピースと、
  CornersAlignedUpTo (finToNat {n = Configuration.cornerCount} (Orbit.cornerOrbitIso.to UBR)) config ->    -- UBR より前のコーナーピースが aligned なら、
  Not (index (Orbit.cornerOrbitIso.to UBR) config.corners.positions.images = Orbit.cornerOrbitIso.to URF)  -- UBR は URF の位置にはない
ubrIsNotAtURF config wellFormed edges before atURF =
  let edgesHome = fst (allAlignedImpliesIdentity config.edges.positions config.edges.orientations
                        (\edge => edges edge (elemSmallerThanBound edge)))
      elsewhere = isElsewhere config.corners.positions config.corners.orientations (cornerOrbitIso.to URF) before
                    (fromYes (negateDec (isBeforeUBR (cornerOrbitIso.to URF))) Refl)
      0 apart : Not (index (Orbit.cornerOrbitIso.to URF) config.corners.positions.images = Orbit.cornerOrbitIso.to URF)
      apart = \home => absurd (inj (\i => index i config.corners.positions.images) @{indexInjective config.corners.positions}
                {x = cornerOrbitIso.to UBR, y = cornerOrbitIso.to URF} (trans atURF (sym home)))
      0 atUBR : (index (Orbit.cornerOrbitIso.to URF) config.corners.positions.images = Orbit.cornerOrbitIso.to UBR)
      atUBR = fromYes (finiteDecAll (\i => implies (negateDec (isBeforeUBR i))
                (implies (negateDec (decEq i (cornerOrbitIso.to URF))) (decEq i (cornerOrbitIso.to UBR))))) Refl _ elsewhere apart
  in void (lastTwoCornersAreNotSwapped wellFormed edgesHome (cornerOrbitIso.to UBR) (cornerOrbitIso.to URF) (\case Refl impossible)
       (\other, notUBR, notURF => cong fst (before other
         (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cornerOrbitIso.to UBR)))
           (implies (negateDec (decEq i (cornerOrbitIso.to URF))) (isBeforeUBR i)))) Refl other notUBR notURF)))
       (atURF, atUBR))
  where
    ||| 番号順で UBR より前のコーナーピースであるかは決定可能である
    isBeforeUBR : (i : Fin Configuration.cornerCount) -> Dec (LT (finToNat i) (finToNat {n = Configuration.cornerCount} (Orbit.cornerOrbitIso.to UBR)))
    isBeforeUBR i = isLT _ _

------------------------------------------------------------
-- 4. 次の 1 個を aligned にする
------------------------------------------------------------

||| 条件に合う行が表にあるなら、その行を選ぶ
chooseRow :
  {0 fits : row -> Type} -> (table : List row) ->
  ((r : row) -> Dec (fits r)) ->  -- 行が条件に合うかどうかが決定可能で、
  (0 found : Any fits table) ->   -- 条件に合う行が表にあるなら、
  Subset row fits                 -- その行を選べる
chooseRow table decide found = let (row ** this) = toDPair (recompute (any decide table) found) in Element row this

||| next より前のピースがどれも aligned で、next も aligned なら、next までのピースはどれも aligned である
upToNext :
  {0 aligned : Fin k -> Type} -> (next : Fin k) ->
  ((i : Fin k) -> LT (finToNat i) (finToNat next) -> aligned i) ->  -- next より前のピースがどれも aligned で、
  aligned next ->                                                   -- next も aligned なら、
  (i : Fin k) -> LT (finToNat i) (S (finToNat next)) -> aligned i   -- next までのピースはどれも aligned である
upToNext next before new i bound = case decomposeLte _ _ (fromLteSucc bound) of
  Left less  => before i less
  Right same => replace {p = aligned} (sym (injective {f = finToNat} same)) new

||| 表から行を選んで回し、次のエッジピースを aligned にする
solveEdge :
  (edge : Fin Configuration.edgeCount) ->
  (config : Configuration) -> (0 wellFormed : WellFormed config) ->
  (0 before : EdgesAlignedUpTo (finToNat edge) config) ->         -- edge より前のエッジピースが aligned なら、
  Subset (List Move) (\moves =>                                   -- 面を回して、
    EdgesAlignedUpTo (S (finToNat edge)) (turnAll moves config))  -- edge も aligned にできる
solveEdge edge config wellFormed before =
  let 0 elsewhere = isElsewhere config.edges.positions config.edges.orientations edge before succNotLTEpred
      Element row here = chooseRow (edgeTable edge) (\row => decEq (edgeOrbitIso.to row.position, row.orientation) (edgeState config edge))
                           (edgeTablesCover edge _ _ elsewhere (\case Refl => urIsOriented config wellFormed before))
      0 stay = edgesStay row.moves config (fromYes _ row.keeps) before
      0 new = trans (edgeStateAfter row.moves config edge) (trans (cong (turnEdge row.moves) (sym here)) row.solves)
  in Element row.moves (upToNext edge stay new)

||| 表から行を選んで回し、次のコーナーピースを aligned にする
solveCorner :
  (corner : Fin Configuration.cornerCount) ->
  (config : Configuration) -> (0 wellFormed : WellFormed config) ->
  (0 edges : EdgesAlignedUpTo Configuration.edgeCount config) ->          -- すべてのエッジピースと、
  (0 before : CornersAlignedUpTo (finToNat corner) config) ->             -- corner より前のコーナーピースが aligned なら、
  Subset (List Move) (\moves =>                                           -- 面を回して、
    ( EdgesAlignedUpTo Configuration.edgeCount (turnAll moves config)     -- エッジピースを aligned に保ったまま、
    , CornersAlignedUpTo (S (finToNat corner)) (turnAll moves config) ))  -- corner も aligned にできる
solveCorner corner config wellFormed edges before =
  let 0 elsewhere = isElsewhere config.corners.positions config.corners.orientations corner before succNotLTEpred
      Element row here = chooseRow (cornerTable corner) (\row => decEq (cornerOrbitIso.to row.position, row.orientation) (cornerState config corner))
                           (cornerTablesCover corner _ _ elsewhere
                             (\case Refl => ubrIsNotAtURF config wellFormed edges before)
                             (\case Refl => urfIsOriented config wellFormed before))
      0 stay = cornersStay row.moves config (fromYes _ (cong snd row.keeps)) before
      0 new = trans (cornerStateAfter row.moves config corner) (trans (cong (turnCorner row.moves) (sym here)) row.solves)
  in Element row.moves (edgesStay row.moves config (fromYes _ (cong fst row.keeps)) edges, upToNext corner stay new)

------------------------------------------------------------
-- 5. 番号の順に 1 個ずつ aligned にする
------------------------------------------------------------

||| どのルービックキューブも、面を回して、先頭から n 個のエッジピースを aligned にできる
export
solveEdges :
  (n : Nat) -> (0 atMost : LTE n Configuration.edgeCount) ->
  (config : Configuration) -> (0 wellFormed : WellFormed config) ->
  Subset (List Move) (\moves => EdgesAlignedUpTo n (turnAll moves config))
solveEdges Z     _      config wellFormed = Element [] (\_, less => absurd less)
solveEdges (S n) atMost config wellFormed =
  let Element first edges = solveEdges n (lteSuccLeft atMost) config wellFormed
      0 same : (finToNat (natToFinLTE n atMost) = n) = natToFinToNat n atMost
      Element next more = solveEdge (natToFinLTE n atMost) (turnAll first config)
                            (turnAllKeepsWellFormed first wellFormed) (rewrite same in edges)
  in Element (first ++ next) (rewrite foldlAppend (\current, move => turn (cast move) current) config first next in
       replace {p = \k => EdgesAlignedUpTo (S k) (turnAll next (turnAll first config))} same more)

||| すべてのエッジピースが aligned なルービックキューブは、面を回して、
||| エッジピースを aligned に保ったまま、先頭から n 個のコーナーピースも aligned にできる
export
solveCorners :
  (n : Nat) -> (0 atMost : LTE n Configuration.cornerCount) ->
  (config : Configuration) -> (0 wellFormed : WellFormed config) ->
  (0 edges : EdgesAlignedUpTo Configuration.edgeCount config) ->
  Subset (List Move) (\moves =>
    ( EdgesAlignedUpTo Configuration.edgeCount (turnAll moves config)
    , CornersAlignedUpTo n (turnAll moves config) ))
solveCorners Z     _      config wellFormed edges = Element [] (edges, \_, less => absurd less)
solveCorners (S n) atMost config wellFormed edges =
  let Element first yes = solveCorners n (lteSuccLeft atMost) config wellFormed edges
      0 same : (finToNat (natToFinLTE n atMost) = n) = natToFinToNat n atMost
      Element next more = solveCorner (natToFinLTE n atMost) (turnAll first config)
                            (turnAllKeepsWellFormed first wellFormed) (fst yes) (rewrite same in snd yes)
  in Element (first ++ next) (rewrite foldlAppend (\current, move => turn (cast move) current) config first next in
       ( fst more
       , replace {p = \k => CornersAlignedUpTo (S k) (turnAll next (turnAll first config))} same (snd more) ))

||| すべてのエッジピースとコーナーピースが aligned なら、その Configuration は solved である
export
finishAll :
  (config : Configuration) -> EdgesAlignedUpTo Configuration.edgeCount config ->
  CornersAlignedUpTo Configuration.cornerCount config -> config = Configuration.solved
finishAll config edges corners = allAlignedImpliesSolved config
  (\i => edges i (elemSmallerThanBound i)) (\i => corners i (elemSmallerThanBound i))
