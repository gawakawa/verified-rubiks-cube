module Main

import RubiksCube
import Solve
import Data.String
import System
import System.File

%default covering

||| 引数で渡されたファイルからルービックキューブを読み、それを solved にする回転の列を出力する
main : IO ()
main = do
  [_, path] <- getArgs
    | _ => die "ルービックキューブを書いたファイルを 1 つ指定してください"
  Right contents <- readFile path
    | Left err => die ("ファイルを読めません: " ++ path ++ ": " ++ show err)
  let Just cube = parse contents
    | Nothing => die ("ルービックキューブとして読めません: " ++ path)
  let (moves ** _) = solve cube
  putStrLn (unwords (map show moves))
