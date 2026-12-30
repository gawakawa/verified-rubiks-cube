module WellFormedIffSolvable

import public WellFormed
import public Solvable
import Progress
import Data.Fin.Extra
import Data.List
import Data.Nat

%default total

------------------------------------------------------------
-- WellFormed ならば Solvable
------------------------------------------------------------

||| 2 つの回転の列をつないで行った Configuration は、前の列、後ろの列の順に行った Configuration と等しい
joinTurns : (first, second : List Move) -> (config : Configuration) ->
            turnAll (first ++ second) config = turnAll second (turnAll first config)
joinTurns []              second config = Refl
joinTurns (move :: first) second config = joinTurns first second (turn move config)

||| 20 以下のどの n についても、WellFormed な Configuration には、先頭から n 個のピースを aligned にする回転の列がある
solveUpTo : (n : Nat) -> (0 atMost20 : LTE n (Configuration.edgeCount + Configuration.cornerCount)) ->
            (config : Configuration) -> (0 wellFormed : WellFormed config) ->
            (moves : List Move ** AlignedUpTo n (turnAll moves config))
solveUpTo Z     _        config wellFormed = ([] ** Refl)
solveUpTo (S n) atMost20 config wellFormed =
  let (first ** yes) = solveUpTo n (lteSuccLeft atMost20) config wellFormed
      0 same : (finToNat (natToFinLTE n atMost20) = n)
             = natToFinToNat n atMost20
      (next ** more) = solveNext (natToFinLTE n atMost20) (turnAll first config)
                         (turnAllKeepsWellFormed first wellFormed) (rewrite same in yes)
  in (first ++ next ** rewrite joinTurns first next config in
        replace {p = \k => AlignedUpTo (S k) (turnAll next (turnAll first config))} (irrelevantEq same) more)

||| WellFormed な Configuration は Solvable である
export
wellFormedIsSolvable : {config : Configuration} -> (0 _ : WellFormed config) -> Solvable config
wellFormedIsSolvable wellFormed =
  let (moves ** yes) = solveUpTo (edgeCount + cornerCount) reflexive config wellFormed
  in (moves ** finishAll _ yes)

------------------------------------------------------------
-- Solvable ならば WellFormed
------------------------------------------------------------

||| 和と右の項がどちらも 0 なら、左の項も 0 である
leftIsZero : {n : Nat} -> (x, y : Cyclic (S n)) -> Cyclic.add x y = 0 -> y = 0 -> x = 0
leftIsZero x y sum zero = trans (sym (addZeroRight x)) (trans (cong (add x) (sym zero)) sum)

||| 同じ元を右から足した和が等しい 2 つの元は等しい
cancelRight : {n : Nat} -> (x, y, z : Cyclic (S n)) -> Cyclic.add x z = Cyclic.add y z -> x = y
cancelRight x y z same = trans (sym (undo x)) (trans (cong (\w => add w (inverse z)) same) (undo y))
  where
    ||| ある元を足してから、その逆元を足すと、もとに戻る
    undo : (w : Cyclic (S n)) -> Cyclic.add (Cyclic.add w z) (Cyclic.inverse z) = w
    undo w = trans (sym (addAssociative w z (inverse z))) (trans (cong (add w) (addInverseRight z)) (addZeroRight w))

||| 積と、その右の Configuration が WellFormed なら、左の Configuration も WellFormed である
leftIsWellFormed : (c, d : Configuration) -> WellFormed (c * d) -> WellFormed d -> WellFormed c
leftIsWellFormed c d (MkWellFormed flips twists parities) (MkWellFormed flips' twists' parities') = MkWellFormed
  (leftIsZero _ _ (trans (sym (sumOfTurns c.edgePositions c.edgeFlips d.edgeFlips)) flips) flips')
  (leftIsZero _ _ (trans (sym (sumOfTurns c.cornerPositions c.cornerTwists d.cornerTwists)) twists) twists')
  (cancelRight _ _ (parity d.edgePositions)
    (trans (sym (parityIsHomomorphism c.edgePositions d.edgePositions))
      (trans parities
        (trans (parityIsHomomorphism c.cornerPositions d.cornerPositions)
          (cong (add (parity c.cornerPositions)) (sym parities'))))))

||| Solvable な Configuration は WellFormed である。
||| WellFormed の条件が強すぎて、解ける Configuration まで除いていないかを確かめるために示す
export
solvableIsWellFormed : {config : Configuration} -> Solvable config -> WellFormed config
solvableIsWellFormed (moves ** same) =
  leftIsWellFormed config (turnAll moves solved)
    (rewrite sym (turnAllIsProduct moves config) in rewrite same in solvedIsWellFormed)
    (turnAllKeepsWellFormed moves solvedIsWellFormed)

------------------------------------------------------------
-- 同値
------------------------------------------------------------

||| Configuration が WellFormed であることと、Solvable であることは同値である
export
wellFormedIffSolvable : (config : Configuration) -> WellFormed config <=> Solvable config
wellFormedIffSolvable config = MkEquivalence (\wellFormed => wellFormedIsSolvable wellFormed) solvableIsWellFormed
