module Solvable

import public Configuration

%default total

||| 有限回の回転で solved にできること
public export
Solvable : Configuration -> Type
Solvable config = (moves : List Move ** turnAll moves config = Configuration.solved)
