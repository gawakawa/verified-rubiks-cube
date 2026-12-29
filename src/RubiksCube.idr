module RubiksCube

import Configuration
import WellFormed

%default total

||| 正しい形のルービックキューブ。キューブ全体の状態と、その状態が WellFormed を満たす証明の組
public export
record RubiksCube where
  constructor MkRubiksCube
  ||| キューブ全体の状態
  config       : Configuration
  ||| config が WellFormed を満たす証明。0 を付けて持つので、実行時には消える
  0 wellFormed : WellFormed config

