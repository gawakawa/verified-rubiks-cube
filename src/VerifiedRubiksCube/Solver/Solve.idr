module VerifiedRubiksCube.Solver.Solve

import VerifiedRubiksCube.Cube.RubiksCube
import VerifiedRubiksCube.Solver.WellFormedIffSolvable

%default total

||| どのルービックキューブも、有限回の回転で solved にできる
export
solve : (cube : RubiksCube) -> (moves : List Move ** turnAll moves cube.config = Configuration.solved)
solve cube = wellFormedIsSolvable cube.wellFormed
