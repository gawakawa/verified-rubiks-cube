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

||| エッジピース edge の、今の位置と裏返り
edgeState : Configuration -> Fin Configuration.edgeCount -> (Fin Configuration.edgeCount, EdgeFlip)
edgeState config edge = (index edge config.edgePositions.images, index edge config.edgeFlips)

||| コーナーピース corner の、今の位置とひねり
cornerState : Configuration -> Fin Configuration.cornerCount -> (Fin Configuration.cornerCount, CornerTwist)
cornerState config corner = (index corner config.cornerPositions.images, index corner config.cornerTwists)

||| 面を回したあとのエッジピースの位置と裏返りは、回す前の位置と裏返りだけで決まる
edgeStateAfter :
  (moves : List Move) -> (config : Configuration) -> (edge : Fin Configuration.edgeCount) ->
  edgeState (turnAll moves config) edge = turnEdge moves (edgeState config edge)
edgeStateAfter moves config edge = rewrite turnAllIsProduct moves config in
  cong2 MkPair (indexCompose config.edgePositions _ edge) (indexTurns config.edgePositions config.edgeFlips _ edge)

||| 面を回したあとのコーナーピースの位置とひねりは、回す前の位置とひねりだけで決まる
cornerStateAfter :
  (moves : List Move) -> (config : Configuration) -> (corner : Fin Configuration.cornerCount) ->
  cornerState (turnAll moves config) corner = turnCorner moves (cornerState config corner)
cornerStateAfter moves config corner = rewrite turnAllIsProduct moves config in
  cong2 MkPair (indexCompose config.cornerPositions _ corner) (indexTurns config.cornerPositions config.cornerTwists _ corner)

||| 回転が先頭から n 個のエッジピースを aligned に保つかどうかは、solved で確かめれば十分である
0 edgesStay :
  (moves : List Move) -> (config : Configuration) ->
  EdgesAlignedUpTo n (turnAll moves Configuration.solved) ->  -- solved を回しても、先頭から n 個のエッジピースが aligned のままなら、
  EdgesAlignedUpTo n config ->                                -- その n 個が aligned な Configuration は、
  EdgesAlignedUpTo n (turnAll moves config)                   -- 回しても、その n 個が aligned のままである
edgesStay moves config keeps before edge less =
  trans (edgeStateAfter moves config edge) (trans (cong (turnEdge moves) (before edge less)) (keeps edge less))

||| 回転が先頭から n 個のコーナーピースを aligned に保つかどうかは、solved で確かめれば十分である
0 cornersStay :
  (moves : List Move) -> (config : Configuration) ->
  CornersAlignedUpTo n (turnAll moves Configuration.solved) ->  -- solved を回しても、先頭から n 個のコーナーピースが aligned のままなら、
  CornersAlignedUpTo n config ->                                -- その n 個が aligned な Configuration は、
  CornersAlignedUpTo n (turnAll moves config)                   -- 回しても、その n 個が aligned のままである
cornersStay moves config keeps before corner less =
  trans (cornerStateAfter moves config corner) (trans (cong (turnCorner moves) (before corner less)) (keeps corner less))

------------------------------------------------------------
-- 2. 表は網羅的であること
------------------------------------------------------------

||| エッジピースの表は、どれも網羅的である
edgeTablesCover :
  (edge : Fin Configuration.edgeCount) ->                           -- どのエッジピースの表にも、
  (position : Fin Configuration.edgeCount) -> (flip : EdgeFlip) ->  -- どの位置と、どの裏返りについても、
  Not (LT (finToNat position) (finToNat edge)) ->                   -- 先に aligned にしたピースの位置と、
  (edge = cast UL -> flip = 0) ->                                   -- 裏返った UL を除いて、
  Any (\row =>                                                      -- 対応する行がある
    (cast row.position, row.flip) = (position, flip)) (edgeTable edge)
edgeTablesCover = fromYes (finiteDecAll $ \edge => finiteDecAll $ \position => finiteDecAll $ \flip =>
  implies (negateDec (isLT (finToNat position) (finToNat edge)))
    (implies (implies (decEq edge (cast UL)) (decEq flip 0))
      (any (\row => decEq (cast row.position, row.flip) (position, flip)) (edgeTable edge)))) Refl

||| コーナーピースの表は、どれも網羅的である
cornerTablesCover :
  (corner : Fin Configuration.cornerCount) ->                             -- どのコーナーピースの表にも、
  (position : Fin Configuration.cornerCount) -> (twist : CornerTwist) ->  -- どの位置と、どのひねりについても、
  Not (LT (finToNat position) (finToNat corner)) ->                       -- 先に aligned にしたピースの位置と、
  (corner = cast ULB -> Not (position = cast UFL)) ->                     -- UFL の位置にある ULB と、
  (corner = cast UFL -> twist = 0) ->                                     -- ひねられた UFL を除いて、
  Any (\row =>                                                            -- 対応する行がある
    (cast row.position, row.twist) = (position, twist)) (cornerTable corner)
cornerTablesCover = fromYes (finiteDecAll $ \corner => finiteDecAll $ \position => finiteDecAll $ \twist =>
  implies (negateDec (isLT (finToNat position) (finToNat corner)))
    (implies (implies (decEq corner (cast ULB)) (negateDec (decEq position (cast UFL))))
      (implies (implies (decEq corner (cast UFL)) (decEq twist 0))
        (any (\row => decEq (cast row.position, row.twist) (position, twist)) (cornerTable corner))))) Refl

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

||| ほかのエッジピースがどれも aligned なら、UL は裏返っていない
ulIsNotFlipped :
  (config : Configuration) -> WellFormed config ->
  EdgesAlignedUpTo (finToNat {n = Configuration.edgeCount} (cast UL)) config ->  -- UL より前のエッジピースが aligned なら、
  index (cast UL) config.edgeFlips = 0                                           -- UL は裏返っていない
ulIsNotFlipped config wellFormed before = lastEdgeIsNotFlipped wellFormed (cast UL) (\other, differs =>
  cong snd (before other
    (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cast UL)))
      (isLT (finToNat i) (finToNat {n = Configuration.edgeCount} (cast UL))))) Refl other differs)))

||| ほかのコーナーピースがどれも aligned なら、UFL はひねられていない
uflIsNotTwisted :
  (config : Configuration) -> WellFormed config ->
  CornersAlignedUpTo (finToNat {n = Configuration.cornerCount} (cast UFL)) config ->  -- UFL より前のコーナーピースが aligned なら、
  index (cast UFL) config.cornerTwists = 0                                            -- UFL はひねられていない
uflIsNotTwisted config wellFormed before = lastCornerIsNotTwisted wellFormed (cast UFL) (\other, differs =>
  cong snd (before other
    (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cast UFL)))
      (isLT (finToNat i) (finToNat {n = Configuration.cornerCount} (cast UFL))))) Refl other differs)))

||| ULB と UFL のほかのピースがどれも aligned なら、ULB は UFL の位置にはない
ulbIsNotAtUFL :
  (config : Configuration) -> WellFormed config ->
  EdgesAlignedUpTo Configuration.edgeCount config ->                                  -- すべてのエッジピースと、
  CornersAlignedUpTo (finToNat {n = Configuration.cornerCount} (cast ULB)) config ->  -- ULB より前のコーナーピースが aligned なら、
  Not (index (cast ULB) config.cornerPositions.images = cast UFL)                     -- ULB は UFL の位置にはない
ulbIsNotAtUFL config wellFormed edges before atUFL =
  let edgesHome = fst (allAlignedImpliesIdentity config.edgePositions config.edgeFlips
                        (\edge => edges edge (elemSmallerThanBound edge)))
      elsewhere = isElsewhere config.cornerPositions config.cornerTwists (cast UFL) before
                    (fromYes (negateDec (isBeforeULB (cast UFL))) Refl)
      0 apart : Not (index (cast UFL) config.cornerPositions.images = cast UFL)
      apart = \home => absurd (inj (\i => index i config.cornerPositions.images) @{indexInjective config.cornerPositions}
                {x = cast ULB, y = cast UFL} (trans atUFL (sym home)))
      0 atULB : (index (cast UFL) config.cornerPositions.images = cast ULB)
      atULB = fromYes (finiteDecAll (\i => implies (negateDec (isBeforeULB i))
                (implies (negateDec (decEq i (cast UFL))) (decEq i (cast ULB))))) Refl _ elsewhere apart
  in void (lastTwoCornersAreNotSwapped wellFormed edgesHome (cast ULB) (cast UFL) (\case Refl impossible)
       (\other, notULB, notUFL => cong fst (before other
         (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cast ULB)))
           (implies (negateDec (decEq i (cast UFL))) (isBeforeULB i)))) Refl other notULB notUFL)))
       (atUFL, atULB))
  where
    ||| 番号順で ULB より前のコーナーピースであるかは決定可能である
    isBeforeULB : (i : Fin Configuration.cornerCount) -> Dec (LT (finToNat i) (finToNat {n = Configuration.cornerCount} (cast ULB)))
    isBeforeULB i = isLT _ _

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
  let 0 elsewhere = isElsewhere config.edgePositions config.edgeFlips edge before succNotLTEpred
      Element row here = chooseRow (edgeTable edge) (\row => decEq (cast row.position, row.flip) (edgeState config edge))
                           (edgeTablesCover edge _ _ elsewhere (\case Refl => ulIsNotFlipped config wellFormed before))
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
  let 0 elsewhere = isElsewhere config.cornerPositions config.cornerTwists corner before succNotLTEpred
      Element row here = chooseRow (cornerTable corner) (\row => decEq (cast row.position, row.twist) (cornerState config corner))
                           (cornerTablesCover corner _ _ elsewhere
                             (\case Refl => ulbIsNotAtUFL config wellFormed edges before)
                             (\case Refl => uflIsNotTwisted config wellFormed before))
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
  in Element (first ++ next) (rewrite foldlAppend (flip turn) config first next in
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
  in Element (first ++ next) (rewrite foldlAppend (flip turn) config first next in
       ( fst more
       , replace {p = \k => CornersAlignedUpTo (S k) (turnAll next (turnAll first config))} same (snd more) ))

||| すべてのエッジピースとコーナーピースが aligned なら、その Configuration は solved である
export
finishAll :
  (config : Configuration) -> EdgesAlignedUpTo Configuration.edgeCount config ->
  CornersAlignedUpTo Configuration.cornerCount config -> config = Configuration.solved
finishAll config edges corners = allAlignedImpliesSolved config
  (\i => edges i (elemSmallerThanBound i)) (\i => corners i (elemSmallerThanBound i))
