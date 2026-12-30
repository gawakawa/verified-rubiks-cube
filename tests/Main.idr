module Main

import Test.Golden

||| solve と reject のすべてのテストを実行する
main : IO ()
main = (runner =<<) $ sequence [testsInDir "solve" "solve", testsInDir "reject" "reject"]
