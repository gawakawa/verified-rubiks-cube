module VerifiedRubiksCube.Cube.RubiksCube

import public VerifiedRubiksCube.Cube.WellFormed

%default total

||| ルービックキューブ。Configuration と、それが WellFormed を満たす証明の組
public export
record RubiksCube where
  constructor MkRubiksCube
  ||| 20 個のピースの位置と向き
  config       : Configuration
  ||| Configuration が WellFormed を満たす証明
  0 wellFormed : WellFormed config
