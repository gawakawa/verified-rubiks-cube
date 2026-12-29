module Main

import Configuration
import RubiksCube
import Preservation
import Solve
import Data.String
import System
import System.File

%default covering

||| 1 行に書いた回転の列で solved のキューブを混ぜ、そのキューブを solved に戻す回転の列を 1 行で返す。
||| 読めない回転があれば、その行を添えて知らせる
answer : String -> String
answer line = case the (Maybe (List Move)) (traverse cast (words line)) of
  Nothing    => "読めない回転があります: " ++ line
  Just moves =>
    let (solution ** _) = solve (MkRubiksCube (turnAll moves solved) (turnAllKeepsWellFormed moves solvedIsWellFormed))
    in unwords (map show solution)

||| 標準入力を終わりまで 1 行ずつ読み、行ごとに answer の結果を出力する
answerAll : IO ()
answerAll = do
  line <- getLine
  done <- fEOF stdin
  if done && line == "" then pure () else do
    putStrLn (answer line)
    if done then pure () else answerAll

||| 引数があれば、引数全体を 1 行の回転の列として answer に渡す。なければ標準入力の各行を解く
main : IO ()
main = do
  args <- getArgs
  case args of
    (_ :: first :: more) => putStrLn (answer (unwords (first :: more)))
    _                    => answerAll
