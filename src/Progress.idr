module Progress

import public WellFormed
import public MoveTable
import Data.Bool.Decidable
import public Data.DPair
import Data.Fin.Extra
import Data.List.Elem
import Data.Nat

%default total

------------------------------------------------------------
-- 1. 面を回したあとも aligned であること
------------------------------------------------------------

||| 今の位置と裏返りやひねりが、回転の列で goal の位置に移り、裏返りもひねりもなくなるピースは、回したあとに aligned である
arrives : {m : Nat} -> (p, q : Permutation n) -> (xs, ys : Vect n (Cyclic (S m))) -> (i : Fin n) ->
          (index (index i p.images) q.images, Cyclic.add (index i xs) (index (index i p.images) ys)) = (i, 0) ->
          Aligned (compose p q) (addTurns p xs ys) i
arrives p q xs ys i same = trans (cong2 MkPair (indexCompose p q i) (indexTurns p xs ys i)) same

||| 今 aligned で、solved に回転の列を行っても aligned のままであるピースは、回したあとも aligned である
staysAligned : {m : Nat} -> (p, q : Permutation n) -> (xs, ys : Vect n (Cyclic (S m))) -> (i : Fin n) ->
               Aligned p xs i -> Aligned q ys i -> Aligned (compose p q) (addTurns p xs ys) i
staysAligned p q xs ys i before keeps = arrives p q xs ys i
  (trans (cong (\at => (index (fst at) q.images, Cyclic.add (snd at) (index (fst at) ys))) before) keeps)

------------------------------------------------------------
-- 2. 次のピースの位置と、裏返りやひねりは、どれも表に載っている
------------------------------------------------------------

||| 位置と、裏返りやひねりが指定したものである行であること
RowFor : Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
         {0 count : Nat} -> {0 goal : piece} -> Fin n -> Cyclic (S m) -> Row positions turns count goal -> Type
RowFor position turned row = (cast row.position, row.turned) = (position, turned)

||| 指定した位置と、裏返りやひねりの行が、表にあるかは決定可能である
hasRow : {m : Nat} -> Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
         {0 count : Nat} -> {0 goal : piece} -> (table : List (Row positions turns count goal)) ->
         (position : Fin n) -> (turned : Cyclic (S m)) -> Dec (Any (RowFor position turned) table)
hasRow table position turned = any (\row => decEq (cast row.position, row.turned) (position, turned)) table

||| 位置が earlier のどれとも違い、条件 possible にも合うなら、その位置と、裏返りやひねりの行が表にあること。
||| possible は、最後のエッジピースと最後の 2 個のコーナーピースで、WellFormed からわかることを加えるのに使う
Covered : Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
          {0 count : Nat} -> {0 goal : piece} -> (earlier : List (Fin n)) -> (possible : Fin n -> Cyclic (S m) -> Type) ->
          List (Row positions turns count goal) -> Fin n -> Cyclic (S m) -> Type
Covered earlier possible table position turned =
  Not (Elem position earlier) -> possible position turned -> Any (RowFor position turned) table

||| 次のピースとしてありえる位置と、裏返りやひねりのどの組にも、表に行があるかは決定可能である
coversAll : {n, m : Nat} -> Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} ->
            {0 turns : Configuration -> Vect n (Cyclic (S m))} -> {0 count : Nat} -> {0 goal : piece} ->
            {0 possible : Fin n -> Cyclic (S m) -> Type} ->
            (earlier : List (Fin n)) -> (isPossible : (position : Fin n) -> (turned : Cyclic (S m)) -> Dec (possible position turned)) ->
            (table : List (Row positions turns count goal)) ->
            Dec ((position : Fin n) -> (turned : Cyclic (S m)) -> Covered earlier possible table position turned)
coversAll earlier isPossible table = finiteDecAll $ \position => finiteDecAll $ \turned =>
  implies (negateDec (isElem position earlier)) (implies (isPossible position turned) (hasRow table position turned))

||| earlier のどのピースも aligned で、次のピース one が earlier にないなら、one の位置は earlier のどのピースとも違う
isElsewhere : {m : Nat} -> (positions : Permutation n) -> (turns : Vect n (Cyclic (S m))) -> (one : Fin n) ->
              All (Aligned positions turns) earlier -> Not (Elem one earlier) -> Not (Elem (index one positions.images) earlier)
isElsewhere positions turns one yes new listed =
  let 0 same : (index one positions.images = one)
        = injective @{indexInjective positions} (cong fst (indexAll listed yes))
  in void (new (rewrite sym same in listed))

||| 次のピース one の表から、今の位置と、裏返りやひねりに合う行を選ぶ。その行の回転を先頭から順に行うと、one は aligned になる
useTable : {n, m : Nat} -> Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} ->
           {0 turns : Configuration -> Vect n (Cyclic (S m))} -> {0 count : Nat} -> {one : piece} ->
           (table : List (Row positions turns count one)) -> (p : Permutation n) -> (xs : Vect n (Cyclic (S m))) ->
           (0 found : Any (RowFor (index (cast one) p.images) (index (cast one) xs)) table) ->
           Subset (Row positions turns count one) (\row =>
             Aligned (compose p (positions (turnAll row.moves Configuration.solved)))
                     (addTurns p xs (turns (turnAll row.moves Configuration.solved))) (cast one))
useTable table p xs found =
  let (row ** this) = toDPair (recompute (hasRow table (index (cast one) p.images) (index (cast one) xs)) found)
  in Element row (arrives p _ xs _ (cast one)
       (trans (cong (\at => ( index (fst at) (positions (turnAll row.moves Configuration.solved)).images
                            , Cyclic.add (snd at) (index (fst at) (turns (turnAll row.moves Configuration.solved))) )) (sym this))
         row.solves))

------------------------------------------------------------
-- 3. 次の 1 個を aligned にする
------------------------------------------------------------

||| 先頭から n 個のピースが aligned で、solved に回転の列 moves を行っても aligned のままなら、moves を行ったあとも aligned である
0 allStay : (n : Nat) -> (moves : List Move) -> (config : Configuration) -> AlignedUpTo n config ->
            AlignedUpTo n (turnAll moves Configuration.solved) -> AlignedUpTo n (turnAll moves config)
allStay n moves config (edges, corners) (edges', corners') =
  rewrite turnAllIsProduct moves config in
  ( zipPropertyWith (staysAligned _ _ _ _ _) edges edges'
  , zipPropertyWith (staysAligned _ _ _ _ _) corners corners' )

||| WellFormed で、先頭から n 個が aligned のどの Configuration にも、先頭から n + 1 個を aligned にする回転の列がある
SolvesNext : Nat -> Type
SolvesNext n = (config : Configuration) -> (0 wellFormed : WellFormed config) -> (0 yes : AlignedUpTo n config) ->
               Subset (List Move) (\moves => AlignedUpTo (S n) (turnAll moves config))

||| 順番の n + 1 個目がエッジピース edge のとき、そのピースの表から SolvesNext n を作る。
||| possible は、ありえる位置と裏返りを絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| edge の今の位置と裏返りがその条件に合うことの証明である
useEdgeTable : {n : Nat} -> {edge : EdgePiece} -> (table : List (Row (.edgePositions) (.edgeFlips) n edge)) ->
               {0 possible : Fin Configuration.edgeCount -> EdgeFlip -> Type} ->
               (0 isPossible : (position : Fin Configuration.edgeCount) -> (flip : EdgeFlip) -> Dec (possible position flip)) ->
               (0 holds : (config : Configuration) -> WellFormed config -> AlignedUpTo n config ->
                          possible (index (cast edge) config.edgePositions.images) (index (cast edge) config.edgeFlips)) ->
               {auto 0 isNext : map Prelude.cast (take (S n) MoveTable.edgeOrder) =
                         map Prelude.cast (take n MoveTable.edgeOrder) ++ [the (Fin Configuration.edgeCount) (cast edge)]} ->
               {auto 0 sameCorners : map (Prelude.cast {to = Fin Configuration.cornerCount}) (take (minus (S n) Configuration.edgeCount) MoveTable.cornerOrder) =
                         map Prelude.cast (take (minus n Configuration.edgeCount) MoveTable.cornerOrder)} ->
               {auto 0 isNew : isYes (negateDec (isElem (the (Fin Configuration.edgeCount) (cast edge)) (map Prelude.cast (take n MoveTable.edgeOrder)))) = True} ->
               {auto 0 covers : isYes (coversAll (map Prelude.cast (take n MoveTable.edgeOrder)) isPossible table) = True} -> SolvesNext n
useEdgeTable table isPossible holds config wellFormed yes =
  let 0 elsewhere = isElsewhere config.edgePositions config.edgeFlips (cast edge) (fst yes) (fromYes _ isNew)
      Element row arrived = useTable table config.edgePositions config.edgeFlips
                              (fromYes (coversAll _ isPossible table) covers _ _ elsewhere (holds config wellFormed yes))
      0 stay = allStay n row.moves config yes (fromYes _ row.keeps)
      0 new : Aligned (turnAll row.moves config).edgePositions (turnAll row.moves config).edgeFlips (cast edge)
        = rewrite turnAllIsProduct row.moves config in arrived
  in Element row.moves
       ( replace {p = All _} (sym isNext) (fst stay ++ [new])
       , replace {p = All _} (sym sameCorners) (snd stay) )

||| 順番の n + 1 個目がコーナーピース corner のとき、そのピースの表から SolvesNext n を作る。
||| possible は、ありえる位置とひねりを絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| corner の今の位置とひねりがその条件に合うことの証明である
useCornerTable : {n : Nat} -> {corner : CornerPiece} -> (table : List (Row (.cornerPositions) (.cornerTwists) n corner)) ->
                 {0 possible : Fin Configuration.cornerCount -> CornerTwist -> Type} ->
                 (0 isPossible : (position : Fin Configuration.cornerCount) -> (twist : CornerTwist) -> Dec (possible position twist)) ->
                 (0 holds : (config : Configuration) -> WellFormed config -> AlignedUpTo n config ->
                            possible (index (cast corner) config.cornerPositions.images) (index (cast corner) config.cornerTwists)) ->
                 {auto 0 sameEdges : map (Prelude.cast {to = Fin Configuration.edgeCount}) (take (S n) MoveTable.edgeOrder) =
                           map Prelude.cast (take n MoveTable.edgeOrder)} ->
                 {auto 0 isNext : map Prelude.cast (take (minus (S n) Configuration.edgeCount) MoveTable.cornerOrder) =
                           map Prelude.cast (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) ++
                             [the (Fin Configuration.cornerCount) (cast corner)]} ->
                 {auto 0 isNew : isYes (negateDec (isElem (the (Fin Configuration.cornerCount) (cast corner))
                           (map Prelude.cast (take (minus n Configuration.edgeCount) MoveTable.cornerOrder)))) = True} ->
                 {auto 0 covers : isYes (coversAll (map Prelude.cast (take (minus n Configuration.edgeCount) MoveTable.cornerOrder)) isPossible table) =
                           True} -> SolvesNext n
useCornerTable table isPossible holds config wellFormed yes =
  let 0 elsewhere = isElsewhere config.cornerPositions config.cornerTwists (cast corner) (snd yes) (fromYes _ isNew)
      Element row arrived = useTable table config.cornerPositions config.cornerTwists
                              (fromYes (coversAll _ isPossible table) covers _ _ elsewhere (holds config wellFormed yes))
      0 stay = allStay n row.moves config yes (fromYes _ row.keeps)
      0 new : Aligned (turnAll row.moves config).cornerPositions (turnAll row.moves config).cornerTwists (cast corner)
        = rewrite turnAllIsProduct row.moves config in arrived
  in Element row.moves
       ( replace {p = All _} (sym sameEdges) (fst stay)
       , replace {p = All _} (sym isNext) (snd stay ++ [new]) )

------------------------------------------------------------
-- 4. 最後の数個では、WellFormed からわかることを使う
------------------------------------------------------------

||| WellFormed で、先頭から 11 個が aligned なら、UL は裏返っていない
rejectFlip : (config : Configuration) -> WellFormed config -> AlignedUpTo 11 config -> index (cast UL) config.edgeFlips = 0
rejectFlip config wellFormed (edges, _) =
  notFlipped (index (cast UL) config.edgeFlips) (lastEdgeIsNotFlipped [] wellFormed (cast UL) others)
  where
    ||| UL のほかのエッジピースは、どれも先頭の 11 個のどれかなので、aligned である
    others : (other : Fin Configuration.edgeCount) -> Not (other = cast UL) -> Aligned config.edgePositions config.edgeFlips other
    others other differs = indexAll
      (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cast UL))) (isElem i (map cast (take 11 edgeOrder))))) Refl other differs) edges

    ||| 裏返りでなければ、裏返りなしである
    notFlipped : (flip : EdgeFlip) -> Not (flip = Configuration.flipped) -> flip = 0
    notFlipped FZ      _       = Refl
    notFlipped (FS FZ) differs = absurd (differs Refl)

||| WellFormed で、先頭から 19 個が aligned なら、UFL はひねられていない
rejectTwist : (config : Configuration) -> WellFormed config -> AlignedUpTo 19 config -> index (cast UFL) config.cornerTwists = 0
rejectTwist config wellFormed (_, corners) =
  notTwisted (index (cast UFL) config.cornerTwists) (lastCornerIsNotTwisted [] wellFormed (cast UFL) others)
  where
    ||| UFL のほかのコーナーピースは、どれも先頭の 7 個のどれかなので、aligned である
    others : (other : Fin Configuration.cornerCount) -> Not (other = cast UFL) -> Aligned config.cornerPositions config.cornerTwists other
    others other differs = indexAll
      (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cast UFL))) (isElem i (map cast (take 7 cornerOrder))))) Refl other differs) corners

    ||| 右ひねりでも左ひねりでもなければ、ひねりなしである
    notTwisted : (twist : CornerTwist) -> Not (Either (twist = Configuration.twistedRight) (twist = Configuration.twistedLeft)) -> twist = 0
    notTwisted FZ           _       = Refl
    notTwisted (FS FZ)      differs = absurd (differs (Left Refl))
    notTwisted (FS (FS FZ)) differs = absurd (differs (Right Refl))

||| WellFormed で、先頭から 18 個が aligned なら、ULB は UFL の位置にない
rejectSwap : (config : Configuration) -> WellFormed config -> AlignedUpTo 18 config ->
             Not (index (cast ULB) config.cornerPositions.images = cast UFL)
rejectSwap config wellFormed (edges, corners) atUFL =
  lastTwoAreNotSwapped [] wellFormed (Right (cast ULB)) (Right (cast UFL)) (\case Refl impossible) others
    (cong Right atUFL, cong Right atULB)
  where
    ||| ULB と UFL のほかのピースは、どれも solved での位置にある
    others : (other : Either (Fin Configuration.edgeCount) (Fin Configuration.cornerCount)) ->
             Not (other = Right (cast ULB)) -> Not (other = Right (cast UFL)) -> positionOf config other = other
    others (Left edge) _ _ = cong Left (cong fst (indexAll (fromYes (finiteDecAll (\i => isElem i (map cast edgeOrder))) Refl edge) edges))
    others (Right corner) notULB notUFL = cong Right (cong fst (indexAll
      (fromYes (finiteDecAll (\i => implies (negateDec (decEq i (cast ULB))) (implies (negateDec (decEq i (cast UFL)))
                 (isElem i (map cast (take 6 cornerOrder)))))) Refl corner (\same => notULB (cong Right same)) (\same => notUFL (cong Right same)))
      corners))

    ||| UFL の位置は、先頭の 6 個のコーナーピースのどれとも違う
    elsewhere : Not (Elem (index (cast UFL) config.cornerPositions.images) (map Prelude.cast (take 6 MoveTable.cornerOrder)))
    elsewhere = isElsewhere config.cornerPositions config.cornerTwists (cast UFL) corners (fromYes (negateDec (isElem _ _)) Refl)

    ||| UFL は UFL の位置にはない
    apart : Not (index (cast UFL) config.cornerPositions.images = cast UFL)
    apart home = absurd (inj (\i => index i config.cornerPositions.images) @{indexInjective config.cornerPositions} {x = cast ULB, y = cast UFL} (trans atUFL (sym home)))

    ||| 先頭の 6 個の位置でも UFL の位置でもないので、UFL は ULB の位置にある
    atULB : index (cast UFL) config.cornerPositions.images = cast ULB
    atULB = fromYes (finiteDecAll (\i => implies (negateDec (isElem i (map cast (take 6 cornerOrder))))
              (implies (negateDec (decEq i (cast UFL))) (decEq i (cast ULB))))) Refl _ elsewhere apart

||| WellFormed で、先頭から n 個が aligned の Configuration について、n + 1 個目も aligned にする回転の列を、そのピースの表から求める
solveNext : (n : Fin (Configuration.edgeCount + Configuration.cornerCount)) -> SolvesNext (finToNat n)
solveNext 0  = useEdgeTable downFrontEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 1  = useEdgeTable downRightEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 2  = useEdgeTable downBackEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 3  = useEdgeTable downLeftEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 4  = useEdgeTable frontRightEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 5  = useEdgeTable backRightEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 6  = useEdgeTable backLeftEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 7  = useEdgeTable frontLeftEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 8  = useEdgeTable upFrontEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 9  = useEdgeTable upRightEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 10 = useEdgeTable upBackEdge (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 11 = useEdgeTable upLeftEdge (\_, flip => decEq flip oriented) rejectFlip
solveNext 12 = useCornerTable downFrontRightCorner (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 13 = useCornerTable downRightBackCorner (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 14 = useCornerTable downBackLeftCorner (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 15 = useCornerTable downLeftFrontCorner (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 16 = useCornerTable upRightFrontCorner (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 17 = useCornerTable upBackRightCorner (\_, _ => Yes ()) (\_, _, _ => ())
solveNext 18 = useCornerTable upLeftBackCorner (\position, _ => negateDec (decEq position (cast UFL))) rejectSwap
solveNext 19 = useCornerTable upFrontLeftCorner (\_, twist => decEq twist oriented) rejectTwist

||| 20 個のピースがどれも aligned なら、その Configuration は solved である
export
finishAll : (config : Configuration) -> AlignedUpTo (Configuration.edgeCount + Configuration.cornerCount) config -> config = Configuration.solved
finishAll config (edges, corners) = allAlignedImpliesSolved config
  (\i => indexAll (fromYes (finiteDecAll (\j => isElem j (map cast edgeOrder))) Refl i) edges)
  (\i => indexAll (fromYes (finiteDecAll (\j => isElem j (map cast cornerOrder))) Refl i) corners)

------------------------------------------------------------
-- 5. 先頭から 1 個ずつ aligned にする
------------------------------------------------------------

||| 20 以下のどの n についても、WellFormed な Configuration には、先頭から n 個のピースを aligned にする回転の列がある
export
solveUpTo : (n : Nat) -> (0 atMost20 : LTE n (Configuration.edgeCount + Configuration.cornerCount)) ->
            (config : Configuration) -> (0 wellFormed : WellFormed config) ->
            Subset (List Move) (\moves => AlignedUpTo n (turnAll moves config))
solveUpTo Z     _        config wellFormed = Element [] ([], [])
solveUpTo (S n) atMost20 config wellFormed =
  let Element first yes = solveUpTo n (lteSuccLeft atMost20) config wellFormed
      0 same : (finToNat (natToFinLTE n atMost20) = n)
             = natToFinToNat n atMost20
      Element next more = solveNext (natToFinLTE n atMost20) (turnAll first config)
                         (turnAllKeepsWellFormed first wellFormed) (rewrite same in yes)
  in Element (first ++ next) (rewrite foldlAppend (flip turn) config first next in
        replace {p = \k => AlignedUpTo (S k) (turnAll next (turnAll first config))} same more)
