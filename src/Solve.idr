module Solve

import RubiksCube
import WellFormedIffSolvable

%default total

||| どのルービックキューブにも、先頭から順に行うと solved になる回転の列がある。
||| このプログラムが証明する命題である
export
solve : (cube : RubiksCube) -> (moves : List Move ** turnAll moves cube.config = Configuration.solved)
solve cube = wellFormedIsSolvable cube.wellFormed
