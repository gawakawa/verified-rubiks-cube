module Main

import Configuration
import RubiksCube
import Preservation
import Solve
import Data.String
import System
import System.File

%default covering

||| 面を表す 1 文字（U D R L F B）を、面に直す
readFace : Char -> Maybe Face
readFace 'U' = Just U
readFace 'D' = Just D
readFace 'R' = Just R
readFace 'L' = Just L
readFace 'F' = Just F
readFace 'B' = Just B
readFace _   = Nothing

||| Singmaster 記法で書いた 1 手を Move に直す。この記法では、R は R を外から見て時計回りに 90 度、
||| R' は反時計回りに 90 度、R2 は 180 度回す手である。Move の角度は反時計回りで数えるので、R は (R, ThreeQuarters) になる
readMove : String -> Maybe Move
readMove word = case unpack word of
  [f]       => map (\face => (face, ThreeQuarters)) (readFace f)
  [f, '2']  => map (\face => (face, Half)) (readFace f)
  [f, '\''] => map (\face => (face, Quarter)) (readFace f)
  _         => Nothing

||| 面を 1 文字で表す
showFace : Face -> String
showFace U = "U"
showFace D = "D"
showFace R = "R"
showFace L = "L"
showFace F = "F"
showFace B = "B"

||| 1 手を、readMove で読める Singmaster 記法の文字列にする
showMove : Move -> String
showMove (f, ThreeQuarters) = showFace f
showMove (f, Half)          = showFace f ++ "2"
showMove (f, Quarter)       = showFace f ++ "'"

||| cube を moves の手で先頭から順に回したキューブ。WellFormed の証明は turnKeepsWellFormed で作り直す
scramble : List Move -> RubiksCube -> RubiksCube
scramble []              cube = cube
scramble (move :: moves) cube =
  scramble moves (MkRubiksCube (turn move cube.config) (turnKeepsWellFormed move cube.wellFormed))

||| 1 行に書いた手の列で solved のキューブを混ぜ、そのキューブを solved に戻す手の列を 1 行で返す。
||| 読めない手があれば、その行を添えて知らせる
answer : String -> String
answer line = case the (Maybe (List Move)) (traverse readMove (words line)) of
  Nothing    => "読めない回転があります: " ++ line
  Just moves =>
    let (solution ** _) = solve (scramble moves (MkRubiksCube Configuration.solved solvedIsWellFormed))
    in unwords (map showMove solution)

||| 標準入力を終わりまで 1 行ずつ読み、行ごとに answer の結果を出力する
answerAll : IO ()
answerAll = do
  line <- getLine
  done <- fEOF stdin
  if done && line == "" then pure () else do
    putStrLn (answer line)
    if done then pure () else answerAll

||| 引数があれば、引数全体を 1 行の手の列として answer に渡す。なければ標準入力の各行を解く
main : IO ()
main = do
  args <- getArgs
  case args of
    (_ :: first :: more) => putStrLn (answer (unwords (first :: more)))
    _                    => answerAll
