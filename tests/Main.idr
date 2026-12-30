module Main

import Test.Golden

%default total

||| solve と reject のすべてのテストを実行する
partial
main : IO ()
main = (runner =<<) $ sequence [testsInDir "solve" "solve", testsInDir "reject" "reject"]
