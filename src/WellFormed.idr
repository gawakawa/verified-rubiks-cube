module WellFormed

import public Configuration

%default total

------------------------------------------------------------
-- 3 つの条件
------------------------------------------------------------

||| 現実のルービックキューブとしてありえる Configuration であること
public export
record WellFormed (config : Configuration) where
  constructor MkWellFormed
  ||| エッジピースの裏返りの合計が、位数 2 の巡回群で 0 になる
  flipsSumToZero  : addAll config.edgeFlips = 0
  ||| コーナーピースのひねりの合計が、位数 3 の巡回群で 0 になる
  twistsSumToZero : addAll config.cornerTwists = 0
  ||| エッジピースの位置の置換と、コーナーピースの位置の置換は、parity が等しい
  paritiesAgree   : parity config.edgePositions = parity config.cornerPositions

||| Configuration が WellFormed であるかは決定可能である
export
isWellFormed : (config : Configuration) -> Dec (WellFormed config)
isWellFormed config =
  case ( decEq (addAll config.edgeFlips) 0
       , decEq (addAll config.cornerTwists) 0
       , decEq (parity config.edgePositions) (parity config.cornerPositions)) of
    (Yes flips, Yes twists, Yes parities) => Yes (MkWellFormed flips twists parities)
    (No differs, _, _) => No (\wellFormed => differs wellFormed.flipsSumToZero)
    (_, No differs, _) => No (\wellFormed => differs wellFormed.twistsSumToZero)
    (_, _, No differs) => No (\wellFormed => differs wellFormed.paritiesAgree)

||| solved は WellFormed である
export
solvedIsWellFormed : WellFormed Configuration.solved
solvedIsWellFormed = MkWellFormed Refl Refl Refl

------------------------------------------------------------
-- ルービックキューブは、面を回してもルービックキューブである
------------------------------------------------------------

||| 面を回したあとの裏返りやひねりの合計は、今の合計に、加わる分の合計を足したものである
sumOfTurns : {n, m : Nat} -> (positions : Permutation n) -> (current, added : Vect n (Cyclic (S m))) ->
             addAll (addTurns positions current added) = Cyclic.add (addAll current) (addAll added)
sumOfTurns positions current added =
  trans (addAllZip current _) (cong (add (addAll current)) (addAllPermuted positions added))

||| WellFormed な 2 つの Configuration の積は WellFormed である
productIsWellFormed : {c, d : Configuration} -> WellFormed c -> WellFormed d -> WellFormed (c * d)
productIsWellFormed (MkWellFormed flips twists parities) (MkWellFormed flips' twists' parities') = MkWellFormed
  (trans (sumOfTurns c.edgePositions c.edgeFlips d.edgeFlips) (cong2 Cyclic.add flips flips'))
  (trans (sumOfTurns c.cornerPositions c.cornerTwists d.cornerTwists) (cong2 Cyclic.add twists twists'))
  (trans (parityIsHomomorphism c.edgePositions d.edgePositions)
    (trans (cong2 Cyclic.add parities parities') (sym (parityIsHomomorphism c.cornerPositions d.cornerPositions))))

||| 積と、その右の Configuration が WellFormed なら、左の Configuration も WellFormed である
export
leftIsWellFormed : (c, d : Configuration) -> WellFormed (c * d) -> WellFormed d -> WellFormed c
leftIsWellFormed c d (MkWellFormed flips twists parities) (MkWellFormed flips' twists' parities') = MkWellFormed
  (irrelevantEq $ rightInjective cyclicGroup.grp (trans (sym (sumOfTurns c.edgePositions c.edgeFlips d.edgeFlips)) (trans flips (sym flips'))))
  (irrelevantEq $ rightInjective cyclicGroup.grp (trans (sym (sumOfTurns c.cornerPositions c.cornerTwists d.cornerTwists)) (trans twists (sym twists'))))
  (irrelevantEq $ rightInjective cyclicGroup.grp
    (trans (sym (parityIsHomomorphism c.edgePositions d.edgePositions))
      (trans parities
        (trans (parityIsHomomorphism c.cornerPositions d.cornerPositions)
          (cong (add (parity c.cornerPositions)) (sym parities'))))))

||| solved からどの面を時計回りに 90 度回した Configuration も WellFormed である
quarterTurnIsWellFormed : (face : Face) -> WellFormed (quarterTurn face)
quarterTurnIsWellFormed U = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed D = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed R = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed L = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed F = MkWellFormed Refl Refl Refl
quarterTurnIsWellFormed B = MkWellFormed Refl Refl Refl

||| WellFormed な Configuration は、回転を 1 回行っても WellFormed である
turnKeepsWellFormed : (move : Move) -> {config : Configuration} -> WellFormed config -> WellFormed (turn move config)
turnKeepsWellFormed move wellFormed with (the (Face, Nat) (cast move))
  _ | (face, count) = go face count
  where
    ||| 90 度の回転を k 回続けても WellFormed である
    go : (side : Face) -> (k : Nat) -> WellFormed (Cyclic.iterate k (turnFace side) config)
    go side Z     = wellFormed
    go side (S k) = productIsWellFormed (go side k) (quarterTurnIsWellFormed side)

||| WellFormed な Configuration は、回転の列を先頭から順に行っても WellFormed である
export
turnAllKeepsWellFormed : (moves : List Move) -> {config : Configuration} -> WellFormed config -> WellFormed (turnAll moves config)
turnAllKeepsWellFormed []              wellFormed = wellFormed
turnAllKeepsWellFormed (move :: moves) wellFormed = turnAllKeepsWellFormed moves (turnKeepsWellFormed move wellFormed)

------------------------------------------------------------
-- 条件からわかること
------------------------------------------------------------

||| 1 個のエッジピースだけが裏返っているルービックキューブはない
export
lastEdgeIsNotFlipped :
  {config : Configuration} -> WellFormed config ->
  (last : Fin Configuration.edgeCount) ->
  ((other : Fin Configuration.edgeCount) ->  -- どのエッジピース other についても、
    Not (other = last) ->                    -- other が last でないなら、
    index other config.edgeFlips = 0) ->     -- other は裏返っていない
  index last config.edgeFlips = 0            -- このとき、last も裏返っていない
lastEdgeIsNotFlipped wellFormed last others =
  trans (sym (sumIsSingleTerm config.edgeFlips last others)) (flipsSumToZero wellFormed)

||| 1 個のコーナーピースだけがひねられているルービックキューブはない
export
lastCornerIsNotTwisted :
  {config : Configuration} -> WellFormed config ->
  (last : Fin Configuration.cornerCount) ->
  ((other : Fin Configuration.cornerCount) ->  -- どのコーナーピース other についても、
    Not (other = last) ->                      -- other が last でないなら、
    index other config.cornerTwists = 0) ->    -- other はひねられていない
  index last config.cornerTwists = 0           -- このとき、last もひねられていない
lastCornerIsNotTwisted wellFormed last others =
  trans (sym (sumIsSingleTerm config.cornerTwists last others)) (twistsSumToZero wellFormed)

||| 2 個のコーナーピースだけが入れ替わっているルービックキューブはない
export
lastTwoCornersAreNotSwapped :
  {config : Configuration} -> WellFormed config ->
  config.edgePositions = Permutation.identity ->           -- エッジピースは、どれも solved での位置にある
  (i, j : Fin Configuration.cornerCount) ->
  Not (i = j) ->
  ((other : Fin Configuration.cornerCount) ->              -- どのコーナーピース other についても、
    Not (other = i) -> Not (other = j) ->                  -- other が i でも j でもないなら、
    index other config.cornerPositions.images = other) ->  -- other は solved での位置にある
  Not ( index i config.cornerPositions.images = j          -- このとき、i と j は入れ替わっていない
      , index j config.cornerPositions.images = i )
lastTwoCornersAreNotSwapped wellFormed edgesHome i j differs others (toJ, toI) =
  let even : (parity config.edgePositions = 0) = cong parity edgesHome
      odd = swapIsOdd config.cornerPositions i j
              (fromYes (finiteDecAll (\a => finiteDecAll (isOddSwap {n = cornerCount} a))) Refl i j) differs toJ toI others
  in absurd (trans (sym even) (trans (paritiesAgree wellFormed) odd))
