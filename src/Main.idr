module Main

import Configuration
import RubiksCube
import Preservation
import Solve
import Data.String
import System
import System.File

%default covering

||| 1 行に書いた回転で solved を崩し、それを solved に戻す回転の列を返す。読めない回転があれば、そのことをその行とともに知らせる
answer : (line : String) -> String
answer line = case the (Maybe (List Move)) (traverse cast (words line)) of
  Nothing    => "読めない回転があります: " ++ line
  Just moves =>
    let cube = MkRubiksCube (turnAll moves solved) (turnAllKeepsWellFormed moves solvedIsWellFormed)
        (solution ** _) = solve cube
    in unwords (map show solution)

||| 引数で渡されたファイルを読み、1 行ごとに answer の結果を出力する
main : IO ()
main = do
  [_, path] <- getArgs
    | _ => die "回転を書いたファイルを 1 つ指定してください"
  Right contents <- readFile path
    | Left err => die ("ファイルを読めません: " ++ path ++ ": " ++ show err)
  traverse_ (putStrLn . answer) (lines contents)
