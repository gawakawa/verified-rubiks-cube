module Main

import Configuration
import RubiksCube
import Preservation
import Solve
import Data.String
import System
import System.File

%default covering

||| 1 文字を面に直す。U 上 D 下 R 右 L 左 F 前 B 後
readFace : Char -> Maybe Face
readFace 'U' = Just Up
readFace 'D' = Just Down
readFace 'R' = Just Right
readFace 'L' = Just Left
readFace 'F' = Just Front
readFace 'B' = Just Back
readFace _   = Nothing

||| "R"、"R2"、"R'" を回転に直す
readMove : String -> Maybe Move
readMove word = case unpack word of
  [f]       => map (\face => (face, Clockwise)) (readFace f)
  [f, '2']  => map (\face => (face, HalfTurn)) (readFace f)
  [f, '\''] => map (\face => (face, Counterclockwise)) (readFace f)
  _         => Nothing

||| 面を 1 文字で表す。U 上 D 下 R 右 L 左 F 前 B 後
showFace : Face -> String
showFace Up    = "U"
showFace Down  = "D"
showFace Right = "R"
showFace Left  = "L"
showFace Front = "F"
showFace Back  = "B"

||| 回転を "R"、"R2"、"R'" の形の文字列に直す
showMove : Move -> String
showMove (f, Clockwise)        = showFace f
showMove (f, HalfTurn)         = showFace f ++ "2"
showMove (f, Counterclockwise) = showFace f ++ "'"

||| 完成形を moves で回したキューブ
scramble : List Move -> RubiksCube -> RubiksCube
scramble []              cube = cube
scramble (move :: moves) cube =
  scramble moves (MkRubiksCube (turn move cube.config) (turnKeepsWellFormed move cube.wellFormed))

||| 1 行の回転の列を読み、解く手順を 1 行で返す
answer : String -> String
answer line = case the (Maybe (List Move)) (traverse readMove (words line)) of
  Nothing    => "読めない回転があります: " ++ line
  Just moves =>
    let (solution ** _) = solve (scramble moves (MkRubiksCube Configuration.solved solvedIsWellFormed))
    in unwords (map showMove solution)

||| 標準入力を終わりまで 1 行ずつ読み、行ごとに解く手順を出力する
answerAll : IO ()
answerAll = do
  line <- getLine
  done <- fEOF stdin
  if done && line == "" then pure () else do
    putStrLn (answer line)
    if done then pure () else answerAll

||| 引数があれば、それを 1 行の回転の列として解く。なければ標準入力の各行を解く
main : IO ()
main = do
  args <- getArgs
  case args of
    (_ :: first :: more) => putStrLn (answer (unwords (first :: more)))
    _                    => answerAll
