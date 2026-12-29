module RubiksCube

import Configuration
import WellFormed

%default total

||| ルービックキューブ。Configuration と、それが WellFormed を満たす証明の組
public export
record RubiksCube where
  constructor MkRubiksCube
  ||| 20 個のピースの Facing
  config       : Configuration
  ||| config が WellFormed を満たす証明。0 を付けて持つので、実行時には消える
  0 wellFormed : WellFormed config

