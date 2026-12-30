module Main

import RubiksCube
import Solve
import Data.String
import System
import System.File

%default total

||| ファイルに書かれたルービックキューブを読む。書き方が違うか、WellFormed でなければ Nothing を返す
parse : String -> Maybe RubiksCube
parse text = do
  let [edges, flips, corners, twists] = map words (lines text)
    | _ => Nothing
  config <- [| MkConfiguration (readPositions {piece = EdgePiece} edges) (readTurns flips)
                               (readPositions {piece = CornerPiece} corners) (readTurns twists) |]
  let Yes wellFormed = isWellFormed config
    | No _ => Nothing
  Just (MkRubiksCube config wellFormed)
  where
    ||| 並んだピースの名前を、ピースの位置を表す置換に直す。知らない名前があるか、個数が違うか、同じ名前が 2 回出てくれば Nothing を返す
    readPositions : {n : Nat} -> Cast String (Maybe piece) => Cast piece (Fin n) => List String -> Maybe (Permutation n)
    readPositions names = do
      positions <- toVect n =<< traverse (cast {to = Maybe piece}) names
      let Yes distinct = decEq (isYes (isInjective (map (cast {to = Fin n}) positions))) True
        | No _ => Nothing
      Just (arrange positions)

    ||| 並んだ数字を、裏返りやひねりに直す。裏返りやひねりを表さない数字があるか、個数が違えば Nothing を返す
    readTurns : {n, m : Nat} -> List String -> Maybe (Vect n (Cyclic m))
    readTurns digits = toVect n =<< traverse (\digit => natToFin !(parsePositive digit) m) digits

||| 引数で渡されたファイルからルービックキューブを読み、それを solved にする回転の列を出力する
partial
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
