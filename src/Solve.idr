module Solve

import RubiksCube
import Progress
import Preservation
import Data.Fin.Extra
import Data.List
import Data.Nat

%default total

||| config から first ++ second の回転を先頭から順に行った Configuration は、first の回転、second の回転の順に行った Configuration と等しい
joinTurns : (first, second : List Move) -> (config : Configuration) ->
            turnAll (first ++ second) config = turnAll second (turnAll first config)
joinTurns []              second config = Refl
joinTurns (move :: first) second config = joinTurns first second (turn move config)

||| 20 以下のどの n と、どのルービックキューブ cube にも、cube.config から moves の回転を先頭から順に行うと
||| solvingOrder の先頭から n 個のピースが aligned になる moves がある
solveUpTo : (n : Nat) -> (0 atMost20 : LTE n 20) -> (cube : RubiksCube) ->
            (moves : List Move ** AlignedUpTo n (turnAll moves cube.config))
solveUpTo Z     _        cube = ([] ** Refl)
solveUpTo (S n) atMost20 cube =
  let (first ** yes) = solveUpTo n (lteSuccLeft atMost20) cube
      0 same : (finToNat (natToFinLTE n atMost20) = n)
             = natToFinToNat n atMost20
      (next ** more) = solveNext (natToFinLTE n atMost20) (turnAll first cube.config)
                         (turnAllKeepsWellFormed first cube.wellFormed) (rewrite same in yes)
  in (first ++ next ** rewrite joinTurns first next cube.config in
        replace {p = \k => AlignedUpTo (S k) (turnAll next (turnAll first cube.config))} (irrelevantEq same) more)

||| どのルービックキューブ cube にも、cube.config から moves の回転を先頭から順に行うと solved になる moves がある。
||| このプログラムが証明する命題である
export
solve : (cube : RubiksCube) -> (moves : List Move ** turnAll moves cube.config = Configuration.solved)
solve cube =
  let (moves ** yes) = solveUpTo 20 reflexive cube
  in (moves ** finishAll yes)
