module Progress

import public WellFormed
import public MoveTable
import Data.Fin.Extra
import Data.List
import Data.Nat

%default total

------------------------------------------------------------
-- 1. リストの要素についての条件
------------------------------------------------------------

||| 指定した番号のピースが、リストにあるか
isListed : Cast piece (Fin n) => List piece -> Fin n -> Bool
isListed []            i = False
isListed (one :: ones) i = cast one == i || isListed ones i

||| リストのどのピースも条件に合うなら、リストにある番号のピースも条件に合う
useListed : Cast piece (Fin n) => (p : Fin n -> Bool) -> (ones : List piece) ->
            holdsOnAll (\one => p (cast one)) ones = True -> (i : Fin n) -> isListed ones i = True -> p i = True
useListed p []            _   i listed = absurd listed
useListed p (one :: ones) yes i listed with (the (Fin n) (cast one) == i) proof same
  _ | True  = rewrite sym (equalsMeansSame (cast one) i same) in
              andLeft (p (cast one)) (holdsOnAll (\other => p (cast other)) ones) yes
  _ | False = useListed p ones (andRight (p (cast one)) (holdsOnAll (\other => p (cast other)) ones) yes) i listed

||| どのピースでも、条件 p と q から条件 r が導けるとする。リストのどのピースも p と q に合うなら、どのピースも r に合う
combineAll : (p, q, r : a -> Bool) -> ((x : a) -> p x = True -> q x = True -> r x = True) ->
             (xs : List a) -> holdsOnAll p xs = True -> holdsOnAll q xs = True -> holdsOnAll r xs = True
combineAll p q r combine []        _  _  = Refl
combineAll p q r combine (x :: xs) ps qs =
  rewrite combine x (andLeft (p x) (holdsOnAll p xs) ps) (andLeft (q x) (holdsOnAll q xs) qs) in
  combineAll p q r combine xs (andRight (p x) (holdsOnAll p xs) ps) (andRight (q x) (holdsOnAll q xs) qs)

||| リストのどの要素も条件に合い、x も合うなら、後ろに x を加えたリストのどの要素も条件に合う
addLast : (p : a -> Bool) -> (xs : List a) -> (x : a) -> holdsOnAll p xs = True -> p x = True -> holdsOnAll p (xs ++ [x]) = True
addLast p []        x _   new = rewrite new in Refl
addLast p (y :: ys) x yes new =
  rewrite andLeft (p y) (holdsOnAll p ys) yes in addLast p ys x (andRight (p y) (holdsOnAll p ys) yes) new

------------------------------------------------------------
-- 2. 面を回したあとも aligned であること
------------------------------------------------------------

||| 今の位置と裏返りやひねりが、回転の列で goal の位置に移り、裏返りもひねりもなくなるピースは、回したあとに aligned である
arrives : {m : Nat} -> (p, q : Permutation n) -> (xs, ys : Vect n (Cyclic (S m))) -> (i : Fin n) ->
          (index (index i p.images) q.images, Cyclic.add (index i xs) (index (index i p.images) ys)) = (i, 0) ->
          isAligned (compose p q) (addTurns p xs ys) i = True
arrives p q xs ys i same = makeAligned (compose p q) (addTurns p xs ys) i
  (trans (indexCompose p q i) (cong fst same))
  (trans (indexTurns p xs ys i) (cong snd same))

||| 今 aligned で、solved に回転の列を行っても aligned のままであるピースは、回したあとも aligned である
staysAligned : {m : Nat} -> (p, q : Permutation n) -> (xs, ys : Vect n (Cyclic (S m))) -> (i : Fin n) ->
               isAligned p xs i = True -> isAligned q ys i = True -> isAligned (compose p q) (addTurns p xs ys) i = True
staysAligned p q xs ys i before keeps =
  let (home, oriented)   = useAligned p xs i before
      (home', oriented') = useAligned q ys i keeps
  in arrives p q xs ys i (rewrite home in rewrite oriented in rewrite home' in rewrite oriented' in Refl)

------------------------------------------------------------
-- 3. 次のピースの位置と、裏返りやひねりは、どれも表に載っている
------------------------------------------------------------

||| earlier のどのピースも aligned のとき、次のピースの位置と、裏返りやひねりとしてありえるか。
||| 位置が earlier のどのピースとも違い、条件 extra にも合うことを調べる。
||| extra は、最後のエッジピースと最後の 2 個のコーナーピースで、WellFormed からわかることを加えるのに使う
isPossible : Cast piece (Fin n) => (earlier : List piece) -> (extra : Fin n -> Cyclic (S m) -> Bool) ->
             Fin n -> Cyclic (S m) -> Bool
isPossible earlier extra position turned = not (isListed earlier position) && extra position turned

||| 位置と、裏返りやひねりが指定したものである行か
isRowFor : Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
           {0 count : Nat} -> {0 goal : piece} -> Fin n -> Cyclic (S m) -> Row positions turns count goal -> Bool
isRowFor position turned row = cast row.position == position && row.turned == turned

||| 指定した位置と、裏返りやひねりの行が、表にあるか
hasRow : Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
         {0 count : Nat} -> {0 goal : piece} -> List (Row positions turns count goal) -> Fin n -> Cyclic (S m) -> Bool
hasRow []            position turned = False
hasRow (row :: rows) position turned = isRowFor position turned row || hasRow rows position turned

||| ありえない位置と、裏返りやひねりの組であるか、表にその行があるか
isCovered : Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
            {0 count : Nat} -> {0 goal : piece} -> (earlier : List piece) -> (extra : Fin n -> Cyclic (S m) -> Bool) ->
            List (Row positions turns count goal) -> Fin n -> Cyclic (S m) -> Bool
isCovered earlier extra table position turned = not (isPossible earlier extra position turned) || hasRow table position turned

||| 次のピースとしてありえる位置と、裏返りやひねりのどの組にも、表に行があるか
coversAll : {n, m : Nat} -> Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} ->
            {0 turns : Configuration -> Vect n (Cyclic (S m))} -> {0 count : Nat} -> {0 goal : piece} ->
            (earlier : List piece) -> (extra : Fin n -> Cyclic (S m) -> Bool) -> List (Row positions turns count goal) -> Bool
coversAll earlier extra table = holdsOnEvery (\position => holdsOnEvery (isCovered earlier extra table position))

||| p が True で、not p || q も True なら、q は True である
useImplied : (p, q : Bool) -> p = True -> (not p || q) = True -> q = True
useImplied True  _ _  yes = yes
useImplied False _ no _   = absurd no

||| earlier のどのピースも aligned で、次のピース one が earlier にないなら、one の位置は earlier のどのピースとも違う
isElsewhere : {m : Nat} -> Cast piece (Fin n) => (positions : Permutation n) -> (turns : Vect n (Cyclic (S m))) ->
              (earlier : List piece) -> (one : Fin n) ->
              holdsOnAll (\other => isAligned positions turns (cast other)) earlier = True ->
              isListed earlier one = False -> isListed earlier (index one positions.images) = False
isElsewhere positions turns earlier one yes new with (isListed earlier (index one positions.images)) proof listed
  _ | False = Refl
  _ | True  =
    let home = fst (useAligned positions turns _ (useListed (isAligned positions turns) earlier yes _ listed))
        0 same : (index one positions.images = one)
          = indexInjective positions.images positions.injective _ _ home
    in absurd (irrelevantEq (trans (sym listed) (trans (cong (isListed earlier) same) new)))

||| 位置と、裏返りやひねりが指定したものである行が表にあるとき、その行を、指定したものであることの証明と一緒に取り出す
pickRow : Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} -> {0 turns : Configuration -> Vect n (Cyclic (S m))} ->
          {0 count : Nat} -> {0 goal : piece} -> (table : List (Row positions turns count goal)) -> (position : Fin n) -> (turned : Cyclic (S m)) ->
          (0 found : hasRow table position turned = True) ->
          (row : Row positions turns count goal ** (cast row.position = position, row.turned = turned))
pickRow []            position turned found = void (absurd found)
pickRow (row :: rows) position turned found with (isRowFor position turned row) proof this
  _ | True  = (row ** ( equalsMeansSame _ _ (andLeft (cast row.position == position) (row.turned == turned) this)
                      , equalsMeansSame _ _ (andRight (cast row.position == position) (row.turned == turned) this)))
  _ | False = pickRow rows position turned found

||| 次のピース one の表から、今の位置と、裏返りやひねりに合う行を選ぶ。その行の回転を先頭から順に行うと、one は aligned になる
useTable : {n, m : Nat} -> Cast piece (Fin n) => {0 positions : Configuration -> Permutation n} ->
           {0 turns : Configuration -> Vect n (Cyclic (S m))} -> {0 count : Nat} -> {one : piece} ->
           (table : List (Row positions turns count one)) -> (p : Permutation n) -> (xs : Vect n (Cyclic (S m))) ->
           {0 earlier : List piece} -> {0 extra : Fin n -> Cyclic (S m) -> Bool} ->
           (0 covers : coversAll earlier extra table = True) ->
           (0 possible : isPossible earlier extra (index (cast one) p.images) (index (cast one) xs) = True) ->
           (row : Row positions turns count one **
             isAligned (compose p (positions (turnAll row.moves Configuration.solved)))
                       (addTurns p xs (turns (turnAll row.moves Configuration.solved))) (cast one) = True)
useTable table p xs covers possible =
  let 0 found = useImplied _ _ possible
                  (useEvery (isCovered earlier extra table (index (cast one) p.images))
                    (useEvery (\i => holdsOnEvery (isCovered earlier extra table i)) covers (index (cast one) p.images)) (index (cast one) xs))
      (row ** (samePosition, sameTurn)) = pickRow table (index (cast one) p.images) (index (cast one) xs) found
  in (row ** irrelevantEq (arrives p _ xs _ (cast one)
       (trans (cong2 (\i, t => ( index i (positions (turnAll row.moves Configuration.solved)).images
                              , Cyclic.add t (index i (turns (turnAll row.moves Configuration.solved))) )) (sym samePosition) (sym sameTurn))
         row.solves)))

------------------------------------------------------------
-- 4. 次の 1 個を aligned にする
------------------------------------------------------------

||| エッジピース edge が aligned である
edgeIsAligned : Configuration -> EdgePiece -> Bool
edgeIsAligned config edge = isAligned config.edgePositions config.edgeFlips (cast edge)

||| コーナーピース corner が aligned である
cornerIsAligned : Configuration -> CornerPiece -> Bool
cornerIsAligned config corner = isAligned config.cornerPositions config.cornerTwists (cast corner)

||| 先頭から n 個のピースが aligned なら、そのうちのエッジピースはどれも aligned である
alignedEdges : (n : Nat) -> (config : Configuration) -> AlignedUpTo n config ->
               holdsOnAll (edgeIsAligned config) (take n MoveTable.edgeOrder) = True
alignedEdges n config =
  andLeft (holdsOnAll (edgeIsAligned config) (take n edgeOrder)) (holdsOnAll (cornerIsAligned config) (take (minus n edgeCount) cornerOrder))

||| 先頭から n 個のピースが aligned なら、そのうちのコーナーピースはどれも aligned である
alignedCorners : (n : Nat) -> (config : Configuration) -> AlignedUpTo n config ->
                 holdsOnAll (cornerIsAligned config) (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) = True
alignedCorners n config =
  andRight (holdsOnAll (edgeIsAligned config) (take n edgeOrder)) (holdsOnAll (cornerIsAligned config) (take (minus n edgeCount) cornerOrder))

||| 先頭から n 個のうち、エッジピースもコーナーピースもどれも aligned なら、先頭から n 個のピースが aligned である
alignedBoth : (n : Nat) -> (config : Configuration) ->
              holdsOnAll (edgeIsAligned config) (take n MoveTable.edgeOrder) = True ->
              holdsOnAll (cornerIsAligned config) (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) = True -> AlignedUpTo n config
alignedBoth n config edges corners = rewrite edges in corners

||| 先頭から n 個のエッジピースは、回転の列 moves を行ったあとも aligned である
edgesStay : (n : Nat) -> (moves : List Move) -> (config : Configuration) -> AlignedUpTo n config ->
            AlignedUpTo n (turnAll moves Configuration.solved) ->
            holdsOnAll (edgeIsAligned (turnAll moves config)) (take n MoveTable.edgeOrder) = True
edgesStay n moves config yes keeps =
  rewrite turnAllIsProduct moves config in
  combineAll _ _ _ (\edge => staysAligned _ _ _ _ (cast edge)) (take n edgeOrder) (alignedEdges n config yes) (alignedEdges n _ keeps)

||| 先頭から n 個のうちのコーナーピースは、回転の列 moves を行ったあとも aligned である
cornersStay : (n : Nat) -> (moves : List Move) -> (config : Configuration) -> AlignedUpTo n config ->
              AlignedUpTo n (turnAll moves Configuration.solved) ->
              holdsOnAll (cornerIsAligned (turnAll moves config)) (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) = True
cornersStay n moves config yes keeps =
  rewrite turnAllIsProduct moves config in
  combineAll _ _ _ (\corner => staysAligned _ _ _ _ (cast corner)) (take (minus n edgeCount) cornerOrder)
    (alignedCorners n config yes) (alignedCorners n _ keeps)

||| WellFormed で、先頭から n 個が aligned のどの Configuration にも、先頭から n + 1 個を aligned にする回転の列がある
public export
SolvesNext : Nat -> Type
SolvesNext n = (config : Configuration) -> (0 wellFormed : WellFormed config) -> (0 yes : AlignedUpTo n config) ->
               (moves : List Move ** AlignedUpTo (S n) (turnAll moves config))

||| 順番の n + 1 個目がエッジピース edge のとき、そのピースの表から SolvesNext n を作る。
||| extra は、ありえる位置と裏返りを絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| edge の今の位置と裏返りがその条件に合うことの証明である
useEdgeTable : {n : Nat} -> {edge : EdgePiece} -> (table : List (Row (.edgePositions) (.edgeFlips) n edge)) ->
               (extra : Fin Configuration.edgeCount -> EdgeFlip -> Bool) ->
               (0 holds : (config : Configuration) -> WellFormed config -> AlignedUpTo n config ->
                          extra (index (cast edge) config.edgePositions.images) (index (cast edge) config.edgeFlips) = True) ->
               {auto 0 isNext : take (S n) MoveTable.edgeOrder = take n MoveTable.edgeOrder ++ [edge]} ->
               {auto 0 sameCorners : take (minus (S n) Configuration.edgeCount) MoveTable.cornerOrder =
                         take (minus n Configuration.edgeCount) MoveTable.cornerOrder} ->
               {auto 0 isNew : isListed (take n MoveTable.edgeOrder) (the (Fin Configuration.edgeCount) (cast edge)) = False} ->
               {auto 0 covers : coversAll (take n MoveTable.edgeOrder) extra table = True} -> SolvesNext n
useEdgeTable table extra holds config wellFormed yes =
  let 0 elsewhere = isElsewhere config.edgePositions config.edgeFlips (take n MoveTable.edgeOrder) (cast edge) (alignedEdges n config yes) isNew
      0 possible : (isPossible (take n MoveTable.edgeOrder) extra
                      (index (cast edge) config.edgePositions.images) (index (cast edge) config.edgeFlips) = True)
        = rewrite elsewhere in holds config wellFormed yes
      (row ** new) = useTable {extra} table config.edgePositions config.edgeFlips covers possible
      0 arrived : (edgeIsAligned (turnAll row.moves config) edge = True)
        = rewrite turnAllIsProduct row.moves config in new
      0 edges : (holdsOnAll (edgeIsAligned (turnAll row.moves config)) (take (S n) MoveTable.edgeOrder) = True)
        = trans (cong (holdsOnAll (edgeIsAligned (turnAll row.moves config))) isNext)
            (addLast _ _ edge (edgesStay n row.moves config yes row.keeps) arrived)
      0 corners : (holdsOnAll (cornerIsAligned (turnAll row.moves config)) (take (minus (S n) Configuration.edgeCount) MoveTable.cornerOrder) = True)
        = trans (cong (holdsOnAll (cornerIsAligned (turnAll row.moves config))) sameCorners) (cornersStay n row.moves config yes row.keeps)
  in (row.moves ** irrelevantEq (alignedBoth (S n) _ edges corners))

||| 順番の n + 1 個目がコーナーピース corner のとき、そのピースの表から SolvesNext n を作る。
||| extra は、ありえる位置とひねりを絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| corner の今の位置とひねりがその条件に合うことの証明である
useCornerTable : {n : Nat} -> {corner : CornerPiece} -> (table : List (Row (.cornerPositions) (.cornerTwists) n corner)) ->
                 (extra : Fin Configuration.cornerCount -> CornerTwist -> Bool) ->
                 (0 holds : (config : Configuration) -> WellFormed config -> AlignedUpTo n config ->
                            extra (index (cast corner) config.cornerPositions.images) (index (cast corner) config.cornerTwists) = True) ->
                 {auto 0 sameEdges : take (S n) MoveTable.edgeOrder = take n MoveTable.edgeOrder} ->
                 {auto 0 isNext : take (minus (S n) Configuration.edgeCount) MoveTable.cornerOrder =
                           take (minus n Configuration.edgeCount) MoveTable.cornerOrder ++ [corner]} ->
                 {auto 0 isNew : isListed (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) (the (Fin Configuration.cornerCount) (cast corner)) =
                           False} ->
                 {auto 0 covers : coversAll (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) extra table = True} -> SolvesNext n
useCornerTable table extra holds config wellFormed yes =
  let 0 elsewhere = isElsewhere config.cornerPositions config.cornerTwists (take (minus n edgeCount) MoveTable.cornerOrder) (cast corner)
                      (alignedCorners n config yes) isNew
      0 possible : (isPossible (take (minus n Configuration.edgeCount) MoveTable.cornerOrder) extra
                      (index (cast corner) config.cornerPositions.images) (index (cast corner) config.cornerTwists) = True)
        = rewrite elsewhere in holds config wellFormed yes
      (row ** new) = useTable {extra} table config.cornerPositions config.cornerTwists covers possible
      0 arrived : (cornerIsAligned (turnAll row.moves config) corner = True)
        = rewrite turnAllIsProduct row.moves config in new
      0 edges : (holdsOnAll (edgeIsAligned (turnAll row.moves config)) (take (S n) MoveTable.edgeOrder) = True)
        = trans (cong (holdsOnAll (edgeIsAligned (turnAll row.moves config))) sameEdges) (edgesStay n row.moves config yes row.keeps)
      0 corners : (holdsOnAll (cornerIsAligned (turnAll row.moves config)) (take (minus (S n) Configuration.edgeCount) MoveTable.cornerOrder) = True)
        = trans (cong (holdsOnAll (cornerIsAligned (turnAll row.moves config))) isNext)
            (addLast _ _ corner (cornersStay n row.moves config yes row.keeps) arrived)
  in (row.moves ** irrelevantEq (alignedBoth (S n) _ edges corners))

------------------------------------------------------------
-- 5. 最後の数個では、WellFormed からわかることを使う
------------------------------------------------------------

||| 異なる 2 つの番号は、比べると False になる
isDifferent : (i, j : Fin n) -> Not (i = j) -> (i == j) = False
isDifferent i j differs with (i == j) proof same
  _ | True  = absurd (differs (equalsMeansSame i j same))
  _ | False = Refl

||| p が False で、p || q が True なら、q は True である
skipFalse : (p, q : Bool) -> p = False -> (p || q) = True -> q = True
skipFalse False _ _  yes = yes
skipFalse True  _ no _   = absurd no

||| WellFormed で、先頭から 11 個が aligned なら、UL は裏返っていない
rejectFlip : (config : Configuration) -> WellFormed config -> AlignedUpTo 11 config -> index (cast UL) config.edgeFlips == 0 = True
rejectFlip config wellFormed yes =
  notFlipped (index (cast UL) config.edgeFlips) (lastEdgeIsNotFlipped [] wellFormed (cast UL) (\other, differs =>
    useListed (isAligned config.edgePositions config.edgeFlips) (take 11 edgeOrder) (alignedEdges 11 config yes) other
      (skipFalse _ _ (isDifferent other (cast UL) differs) (useEvery (\i => i == cast UL || isListed (take 11 edgeOrder) i) Refl other))))
  where
    ||| 裏返りでなければ、裏返りなしである
    notFlipped : (flip : EdgeFlip) -> Not (flip = Configuration.flipped) -> flip == 0 = True
    notFlipped FZ      _       = Refl
    notFlipped (FS FZ) differs = absurd (differs Refl)

||| WellFormed で、先頭から 19 個が aligned なら、UFL はひねられていない
rejectTwist : (config : Configuration) -> WellFormed config -> AlignedUpTo 19 config -> index (cast UFL) config.cornerTwists == 0 = True
rejectTwist config wellFormed yes =
  notTwisted (index (cast UFL) config.cornerTwists) (lastCornerIsNotTwisted [] wellFormed (cast UFL) (\other, differs =>
    useListed (isAligned config.cornerPositions config.cornerTwists) (take 7 cornerOrder) (alignedCorners 19 config yes) other
      (skipFalse _ _ (isDifferent other (cast UFL) differs) (useEvery (\i => i == cast UFL || isListed (take 7 cornerOrder) i) Refl other))))
  where
    ||| 右ひねりでも左ひねりでもなければ、ひねりなしである
    notTwisted : (twist : CornerTwist) -> Not (Either (twist = Configuration.twistedRight) (twist = Configuration.twistedLeft)) -> twist == 0 = True
    notTwisted FZ           _       = Refl
    notTwisted (FS FZ)      differs = absurd (differs (Left Refl))
    notTwisted (FS (FS FZ)) differs = absurd (differs (Right Refl))

||| WellFormed で、先頭から 18 個が aligned なら、ULB は UFL の位置にない
rejectSwap : (config : Configuration) -> WellFormed config -> AlignedUpTo 18 config ->
             not (index (cast ULB) config.cornerPositions.images == cast UFL) = True
rejectSwap config wellFormed yes with (index (cast ULB) config.cornerPositions.images == cast UFL) proof same
  _ | False = Refl
  _ | True  = absurd (lastTwoAreNotSwapped [] wellFormed (Right (cast ULB)) (Right (cast UFL)) (\case Refl impossible) others
                       (cong Right atUFL, cong Right (remaining _ elsewhere apart)))
  where
    ||| ULB は UFL の位置にある
    atUFL : index (cast ULB) config.cornerPositions.images = cast UFL
    atUFL = equalsMeansSame _ _ same

    ||| ULB と UFL のほかのピースは、どれも solved での位置にある
    others : (other : Either (Fin Configuration.edgeCount) (Fin Configuration.cornerCount)) ->
             Not (other = Right (cast ULB)) -> Not (other = Right (cast UFL)) -> positionOf config other = other
    others (Left edge) _ _ = cong Left (fst (useAligned _ _ edge
      (useListed (isAligned config.edgePositions config.edgeFlips) edgeOrder (alignedEdges 18 config yes) edge
        (useEvery (isListed edgeOrder) Refl edge))))
    others (Right corner) notULB notUFL = cong Right (fst (useAligned _ _ corner
      (useListed (isAligned config.cornerPositions config.cornerTwists) (take 6 cornerOrder) (alignedCorners 18 config yes) corner
        (skipFalse _ _ (isDifferent corner (cast ULB) (\eq => notULB (cong Right eq)))
          (skipFalse _ _ (isDifferent corner (cast UFL) (\eq => notUFL (cong Right eq)))
            (useEvery (\i => i == cast UFL || (i == cast ULB || isListed (take 6 cornerOrder) i)) Refl corner))))))

    ||| UFL の位置は、先頭の 6 個のコーナーピースのどれとも違う
    elsewhere : isListed (take 6 MoveTable.cornerOrder) (index (cast UFL) config.cornerPositions.images) = False
    elsewhere = isElsewhere config.cornerPositions config.cornerTwists (take 6 cornerOrder) (cast UFL) (alignedCorners 18 config yes) Refl

    ||| UFL は UFL の位置にはない
    apart : Not (index (cast UFL) config.cornerPositions.images = cast UFL)
    apart home = absurd (irrelevantEq (indexInjective config.cornerPositions.images config.cornerPositions.injective (cast ULB) (cast UFL) (trans atUFL (sym home))))

    ||| 先頭の 6 個の位置でも UFL の位置でもなければ、ULB の位置である
    remaining : (i : Fin Configuration.cornerCount) -> isListed (take 6 MoveTable.cornerOrder) i = False -> Not (i = cast UFL) -> i = cast ULB
    remaining i free notUFL = equalsMeansSame i (cast ULB)
      (skipFalse _ _ (isDifferent i (cast UFL) notUFL) (skipFalse _ _ free
        (useEvery (\j => isListed (take 6 cornerOrder) j || (j == cast UFL || j == cast ULB)) Refl i)))

||| WellFormed で、先頭から n 個が aligned の Configuration について、n + 1 個目も aligned にする回転の列を、そのピースの表から求める
export
solveNext : (n : Fin (Configuration.edgeCount + Configuration.cornerCount)) -> SolvesNext (finToNat n)
solveNext 0  = useEdgeTable downFrontEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 1  = useEdgeTable downRightEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 2  = useEdgeTable downBackEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 3  = useEdgeTable downLeftEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 4  = useEdgeTable frontRightEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 5  = useEdgeTable backRightEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 6  = useEdgeTable backLeftEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 7  = useEdgeTable frontLeftEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 8  = useEdgeTable upFrontEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 9  = useEdgeTable upRightEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 10 = useEdgeTable upBackEdge (\_, _ => True) (\_, _, _ => Refl)
solveNext 11 = useEdgeTable upLeftEdge (\_, flip => flip == 0) rejectFlip
solveNext 12 = useCornerTable downFrontRightCorner (\_, _ => True) (\_, _, _ => Refl)
solveNext 13 = useCornerTable downRightBackCorner (\_, _ => True) (\_, _, _ => Refl)
solveNext 14 = useCornerTable downBackLeftCorner (\_, _ => True) (\_, _, _ => Refl)
solveNext 15 = useCornerTable downLeftFrontCorner (\_, _ => True) (\_, _, _ => Refl)
solveNext 16 = useCornerTable upRightFrontCorner (\_, _ => True) (\_, _, _ => Refl)
solveNext 17 = useCornerTable upBackRightCorner (\_, _ => True) (\_, _, _ => Refl)
solveNext 18 = useCornerTable upLeftBackCorner (\position, _ => not (position == cast UFL)) rejectSwap
solveNext 19 = useCornerTable upFrontLeftCorner (\_, twist => twist == 0) rejectTwist

||| 20 個のピースがどれも aligned なら、その Configuration は solved である
export
finishAll : (config : Configuration) -> AlignedUpTo (Configuration.edgeCount + Configuration.cornerCount) config -> config = Configuration.solved
finishAll config yes = allAlignedImpliesSolved config
  (\i => useListed (isAligned config.edgePositions config.edgeFlips) edgeOrder (alignedEdges (edgeCount + cornerCount) config yes) i
          (useEvery (isListed edgeOrder) Refl i))
  (\i => useListed (isAligned config.cornerPositions config.cornerTwists) cornerOrder (alignedCorners (edgeCount + cornerCount) config yes) i
          (useEvery (isListed cornerOrder) Refl i))

------------------------------------------------------------
-- 6. 先頭から 1 個ずつ aligned にする
------------------------------------------------------------

||| 20 以下のどの n についても、WellFormed な Configuration には、先頭から n 個のピースを aligned にする回転の列がある
export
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
  in (first ++ next ** rewrite foldlAppend (flip turn) config first next in
        replace {p = \k => AlignedUpTo (S k) (turnAll next (turnAll first config))} (irrelevantEq same) more)
