module RubiksCube

import Configuration
import WellFormed

%default total

||| ルービックキューブ。ピースの配置と、その配置が WellFormed を満たすことの証明の組
public export
record RubiksCube where
  constructor MkRubiksCube
  config       : Configuration
  0 wellFormed : WellFormed config

