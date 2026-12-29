||| ルービックキューブを解く。
module Solve

import RubiksCube
import Progress
import Preservation
import Data.Fin.Extra
import Data.List
import Data.Nat

%default total

||| 2 つの手順をつなげて回した結果は、順に回した結果と同じである
joinTurns : (first, second : List Move) -> (config : Configuration) ->
            turnAll (first ++ second) config = turnAll second (turnAll first config)
joinTurns []              second config = Refl
joinTurns (move :: first) second config = joinTurns first second (turn move config)

||| 先頭から n 個のピースをそろえる手順
solveUpTo : (n : Nat) -> (0 atMost20 : LTE n 20) -> (cube : RubiksCube) ->
            (moves : List Move ** SolvedUpTo n (turnAll moves cube.config))
solveUpTo Z     _        cube = ([] ** Refl)
solveUpTo (S n) atMost20 cube =
  let (first ** yes) = solveUpTo n (lteSuccLeft atMost20) cube
      0 same : (finToNat (natToFinLTE n atMost20) = n)
             = natToFinToNat n atMost20
      (next ** more) = solveNext (natToFinLTE n atMost20) (turnAll first cube.config)
                         (turnAllKeepsWellFormed first cube.wellFormed) (rewrite same in yes)
  in (first ++ next ** rewrite joinTurns first next cube.config in
        replace {p = \k => SolvedUpTo (S k) (turnAll next (turnAll first cube.config))} (irrelevantEq same) more)

||| 正しい形のどのキューブにも、完成形にする手順がある
export
solve : (cube : RubiksCube) -> (moves : List Move ** turnAll moves cube.config = Configuration.solved)
solve cube =
  let (moves ** yes) = solveUpTo 20 reflexive cube
  in (moves ** finishAll yes)
