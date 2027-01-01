module Main

import VerifiedRubiksCube.Cube.RubiksCube
import VerifiedRubiksCube.Solver.Solve
import Data.List
import Data.String
import System.Random
import Data.Finite

%default total

||| solved であるルービックキューブ
%export "javascript:solvedCube"
solvedCube : () -> RubiksCube
solvedCube () = MkRubiksCube Configuration.solved solvedIsWellFormed

||| U や R' のような文字列が表す回転を 1 回行う。回転を表さない文字列なら、ルービックキューブを変えずに返す
%export "javascript:turnCube"
turnCube : String -> RubiksCube -> RubiksCube
turnCube word cube = case find (\move => show move == word) (values {a = Move}) of
  Nothing   => cube
  Just move => MkRubiksCube (turnAll [move] cube.config) (turnAllKeepsWellFormed [move] cube.wellFormed)

||| solved のルービックキューブを、ランダムに選んだ回転で 20 回回して崩す
%export "javascript:randomCube"
randomCube : () -> IO RubiksCube
randomCube () = do
  moves <- sequence (replicate 20 (rndSelect (values {a = Move})))
  pure (MkRubiksCube (turnAll moves Configuration.solved) (turnAllKeepsWellFormed moves solvedIsWellFormed))

||| ルービックキューブを solved にする回転の並びを、空白で区切った文字列で返す
%export "javascript:solveCube"
solveCube : RubiksCube -> String
solveCube cube = let (moves ** _) = solve cube in unwords (map show moves)

||| JavaScript に変換するときに要る main。何もしない
main : IO ()
main = pure ()
