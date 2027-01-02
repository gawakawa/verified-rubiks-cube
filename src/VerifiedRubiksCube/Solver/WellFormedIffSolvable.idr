module VerifiedRubiksCube.Solver.WellFormedIffSolvable

import public VerifiedRubiksCube.Cube.WellFormed
import public VerifiedRubiksCube.Cube.Solvable
import Data.List
import VerifiedRubiksCube.Solver.Progress

%default total

------------------------------------------------------------
-- WellFormed ならば Solvable
------------------------------------------------------------

||| WellFormed な Configuration は Solvable である
export
wellFormedIsSolvable : {config : Configuration} -> (0 _ : WellFormed config) -> Solvable config
wellFormedIsSolvable wellFormed =
  let Element first edges = solveEdges edgeCount reflexive config wellFormed
      Element next all = solveCorners cornerCount reflexive (turnAll first config) (turnAllKeepsWellFormed first wellFormed) edges
  in (first ++ next ** irrelevantEq (rewrite foldlAppend (\current, move => turn (cast move) current) config first next in finishAll _ (fst all) (snd all)))

------------------------------------------------------------
-- Solvable ならば WellFormed
------------------------------------------------------------

||| Solvable な Configuration は WellFormed である。
||| WellFormed の条件が強すぎて、解ける Configuration まで除いていないかを確かめるために示す
solvableIsWellFormed : {config : Configuration} -> Solvable config -> WellFormed config
solvableIsWellFormed (moves ** same) =
  leftIsWellFormed config (turnAll moves solved)
    (rewrite sym (turnAllIsProduct moves config) in rewrite same in solvedIsWellFormed)
    (turnAllKeepsWellFormed moves solvedIsWellFormed)

------------------------------------------------------------
-- 同値
------------------------------------------------------------

||| Configuration が WellFormed であることと、Solvable であることは同値である
wellFormedIffSolvable : (config : Configuration) -> WellFormed config <=> Solvable config
wellFormedIffSolvable config = MkEquivalence (\wellFormed => wellFormedIsSolvable wellFormed) solvableIsWellFormed
