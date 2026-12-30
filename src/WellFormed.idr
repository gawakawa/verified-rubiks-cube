module WellFormed

import public Configuration
import Data.Either
import Data.Vect.Properties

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

||| Configuration が WellFormed かどうかを判定する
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
export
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
-- 番号についての総当たり
------------------------------------------------------------

||| 0 から n - 1 までのどの番号も条件に合うか
public export
holdsOnEvery : {n : Nat} -> (Fin n -> Bool) -> Bool
holdsOnEvery {n = Z}   p = True
holdsOnEvery {n = S _} p = p FZ && holdsOnEvery (\i => p (FS i))

||| どの番号も条件に合うと確かめたなら、それぞれの番号も条件に合う
export
useEvery : {n : Nat} -> (p : Fin n -> Bool) -> holdsOnEvery p = True -> (i : Fin n) -> p i = True
useEvery p yes FZ     = andLeft (p FZ) (holdsOnEvery (\i => p (FS i))) yes
useEvery p yes (FS i) = useEvery (\j => p (FS j)) (andRight (p FZ) (holdsOnEvery (\j => p (FS j))) yes) i

------------------------------------------------------------
-- 条件からわかること
------------------------------------------------------------

||| ほかの成分がどれも 0 である列の総和は、残りの 1 つの成分に等しい
sumIsLastTerm : {m : Nat} -> (xs : Vect k (Cyclic (S m))) -> (last : Fin k) ->
                ((other : Fin k) -> Not (other = last) -> index other xs = 0) -> addAll xs = index last xs
sumIsLastTerm (x :: xs) FZ zeros = trans (cong (add x) (allZero xs (\i => zeros (FS i) absurd))) cyclicGroup.rightNeutral
  where
    ||| どの成分も 0 である列の総和は 0 である
    allZero : (ys : Vect j (Cyclic (S m))) -> ((i : Fin j) -> index i ys = 0) -> addAll ys = 0
    allZero []        _     = Refl
    allZero (y :: ys) every = rewrite the (y = 0) (every FZ) in allZero ys (\i => every (FS i))
sumIsLastTerm (x :: xs) (FS last) zeros =
  rewrite the (x = 0) (zeros FZ absurd) in
  sumIsLastTerm xs last (\i, differs => zeros (FS i) (\same => differs (injective same)))

||| 面を回して、ほかのエッジピースをすべて aligned にしたとき、最後の 1 個のエッジピースだけが裏返っていることはない
export
lastEdgeIsNotFlipped :
  {config : Configuration} -> (moves : List Move) -> WellFormed config -> (last : Fin Configuration.edgeCount) ->
  ((other : Fin Configuration.edgeCount) -> Not (other = last) ->
    isAligned (turnAll moves config).edgePositions (turnAll moves config).edgeFlips other = True) ->
  Not (index last (turnAll moves config).edgeFlips = Configuration.flipped)
lastEdgeIsNotFlipped moves wellFormed last others flipped =
  let sum   = sumIsLastTerm (turnAll moves config).edgeFlips last (\i, differs => snd (useAligned _ _ i (others i differs)))
  in absurd (trans (sym (flipsSumToZero (turnAllKeepsWellFormed moves wellFormed))) (trans sum flipped))

||| 面を回して、ほかのコーナーピースをすべて aligned にしたとき、最後の 1 個のコーナーピースだけがひねられていることはない
export
lastCornerIsNotTwisted :
  {config : Configuration} -> (moves : List Move) -> WellFormed config -> (last : Fin Configuration.cornerCount) ->
  ((other : Fin Configuration.cornerCount) -> Not (other = last) ->
    isAligned (turnAll moves config).cornerPositions (turnAll moves config).cornerTwists other = True) ->
  Not (Either (index last (turnAll moves config).cornerTwists = Configuration.twistedRight)
              (index last (turnAll moves config).cornerTwists = Configuration.twistedLeft))
lastCornerIsNotTwisted moves wellFormed last others twisted =
  let sum   = sumIsLastTerm (turnAll moves config).cornerTwists last (\i, differs => snd (useAligned _ _ i (others i differs)))
      zero  = trans (sym (twistsSumToZero (turnAllKeepsWellFormed moves wellFormed))) sum
  in case twisted of
       Left right => absurd (trans zero right)
       Right left => absurd (trans zero left)

||| ピースのある位置。Left はエッジピースと、その位置を表す。Right はコーナーピースと、その位置を表す
public export
positionOf : Configuration -> Either (Fin Configuration.edgeCount) (Fin Configuration.cornerCount) ->
             Either (Fin Configuration.edgeCount) (Fin Configuration.cornerCount)
positionOf config (Left edge)    = Left (index edge config.edgePositions.images)
positionOf config (Right corner) = Right (index corner config.cornerPositions.images)

||| i と j を入れ替え、ほかの元を動かさない写像による像
swapAt : (i, j, k : Fin n) -> Fin n
swapAt i j k = if k == i then j else if k == j then i else k

||| 2 つの異なる元の入れ替えが奇置換になるか
isOddSwap : {n : Nat} -> (i, j : Fin n) -> Bool
isOddSwap i j = i == j || cast {to = Cyclic 2} (multiplyPairs pairSign (map (swapAt i j) (allFins n))) == 1

||| 恒等置換は偶置換である
fixedIsEven : {n : Nat} -> (p : Permutation n) -> ((k : Fin n) -> index k p.images = k) -> parity p = 0
fixedIsEven p fixed =
  trans (cong parity (samePermutation p identity (vectorExtensionality _ _ (\k => trans (fixed k) (sym (indexAllFins k))))))
        (cong cast (signIdentity n))

||| 2 つの元だけを入れ替える置換は奇置換である
swapIsOdd : {n : Nat} -> (p : Permutation n) -> (i, j : Fin n) -> isOddSwap i j = True -> Not (i = j) ->
            index i p.images = j -> index j p.images = i ->
            ((k : Fin n) -> Not (k = i) -> Not (k = j) -> index k p.images = k) -> parity p = 1
swapIsOdd p i j odd differs toJ toI fixed with (i == j) proof compared
  _ | True  = absurd (differs (equalsMeansSame i j compared))
  _ | False = trans (cong (\xs => cast {to = Cyclic 2} (multiplyPairs pairSign xs)) (vectorExtensionality _ _ same)) (equalsMeansSame _ _ odd)
  where
    ||| どの元の像も、i と j の入れ替えによる像に等しい
    image : (k : Fin n) -> index k p.images = swapAt i j k
    image k with (k == i) proof first
      _ | True  = rewrite equalsMeansSame k i first in toJ
      _ | False with (k == j) proof second
        _ | True  = rewrite equalsMeansSame k j second in toI
        _ | False = fixed k (\eq => absurd (trans (sym first) (rewrite eq in equalsItself i)))
                            (\eq => absurd (trans (sym second) (rewrite eq in equalsItself j)))

    ||| 置換の像の列は、i と j の入れ替えの像の列に等しい
    same : (k : Fin n) -> index k p.images = index k (map (swapAt i j) (allFins n))
    same k = trans (image k) (sym (trans (indexNaturality k (swapAt i j) (allFins n)) (cong (swapAt i j) (indexAllFins k))))

||| 面を回して、ほかのピースをすべて solved での位置に戻したとき、最後の 2 個のピースだけが入れ替わっていることはない
export
lastTwoAreNotSwapped :
  {config : Configuration} -> (moves : List Move) -> WellFormed config ->
  (i, j : Either (Fin Configuration.edgeCount) (Fin Configuration.cornerCount)) -> Not (i = j) ->
  ((other : Either (Fin Configuration.edgeCount) (Fin Configuration.cornerCount)) -> Not (other = i) -> Not (other = j) ->
    positionOf (turnAll moves config) other = other) ->
  Not (positionOf (turnAll moves config) i = j, positionOf (turnAll moves config) j = i)
lastTwoAreNotSwapped moves wellFormed (Left i) (Left j) differs others (toJ, toI) =
  let even = fixedIsEven (turnAll moves config).cornerPositions
               (\k => injective (others (Right k) (\case Refl impossible) (\case Refl impossible)))
      odd  = swapIsOdd (turnAll moves config).edgePositions i j
               (useEvery (isOddSwap i) (useEvery (\a => holdsOnEvery (isOddSwap {n = edgeCount} a)) Refl i) j)
               (\same => differs (cong Left same)) (injective toJ) (injective toI)
               (\k, first, second => injective (others (Left k) (\same => first (injective same)) (\same => second (injective same))))
  in absurd (trans (sym odd) (trans (paritiesAgree (turnAllKeepsWellFormed moves wellFormed)) even))
lastTwoAreNotSwapped moves wellFormed (Right i) (Right j) differs others (toJ, toI) =
  let even = fixedIsEven (turnAll moves config).edgePositions
               (\k => injective (others (Left k) (\case Refl impossible) (\case Refl impossible)))
      odd  = swapIsOdd (turnAll moves config).cornerPositions i j
               (useEvery (isOddSwap i) (useEvery (\a => holdsOnEvery (isOddSwap {n = cornerCount} a)) Refl i) j)
               (\same => differs (cong Right same)) (injective toJ) (injective toI)
               (\k, first, second => injective (others (Right k) (\same => first (injective same)) (\same => second (injective same))))
  in absurd (trans (sym even) (trans (paritiesAgree (turnAllKeepsWellFormed moves wellFormed)) odd))
lastTwoAreNotSwapped _ _ (Left _)  (Right _) _ _ (toJ, _) = case toJ of Refl impossible
lastTwoAreNotSwapped _ _ (Right _) (Left _)  _ _ (toJ, _) = case toJ of Refl impossible
