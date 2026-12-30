module Solve

import RubiksCube
import WellFormedIffSolvable

%default total

||| どのルービックキューブも、有限回の回転で solved にできる
export
solve : (cube : RubiksCube) -> (moves : List Move ** turnAll moves cube.config = Configuration.solved)
solve cube = wellFormedIsSolvable cube.wellFormed
