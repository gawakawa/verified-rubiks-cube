||| 先頭から n 個のピースがそろっているとき、次の 1 個もそろえる手順を MoveTable から選ぶ。
module Progress

import public Configuration
import public MoveTable
import Preservation
import Data.Bool.Xor
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect.Properties.Index
import Data.Vect.Properties.Tabulate

%default total

------------------------------------------------------------
-- 1. どこまでそろったか
------------------------------------------------------------

||| そのピースの状態が、完成形での状態と等しい
public export
isSolved : Configuration -> Piece -> Bool
isSolved config (Edge i)   = index i config.edges == index i solved.edges
isSolved config (Corner i) = index i config.corners == index i solved.corners

||| solvingOrder の先頭から n 個のピースの状態が、完成形での状態と等しい
public export
SolvedUpTo : Nat -> Configuration -> Type
SolvedUpTo n config = all (isSolved config) (take n MoveTable.solvingOrder) = True

||| all の結果が True なら、どの要素も条件を満たす
fromAll : (p : a -> Bool) -> (xs : List a) -> all p xs = True -> All (\x => p x = True) xs
fromAll p xs yes = snd (go True xs yes)
  where
    ||| all の計算を途中から続けた結果が True なら、それまでの結果は True で、ys のどの要素も p を満たす
    go : (before : Lazy Bool) -> (ys : List a) -> force (foldl (\done, y => force done && p y) before ys) = True ->
         (force before = True, All (\y => p y = True) ys)
    go before []        yes = (yes, [])
    go before (y :: ys) yes =
      let (both, rest) = go (force before && p y) ys yes
      in (andLeft both, andRight {p = force before} both :: rest)

||| どの要素も条件を満たすなら、all の結果は True である
toAll : (p : a -> Bool) -> (xs : List a) -> All (\x => p x = True) xs -> all p xs = True
toAll p xs holds = go True xs Refl holds
  where
    ||| それまでの結果が True で、ys のどの要素も p を満たすなら、all の計算を続けた結果も True である
    go : (before : Lazy Bool) -> (ys : List a) -> force before = True -> All (\y => p y = True) ys ->
         force (foldl (\done, y => force done && p y) before ys) = True
    go before []        yes []              = yes
    go before (y :: ys) yes (holds :: rest) = go (force before && p y) ys (rewrite yes in holds) rest

||| i 番のエッジピースがそろっているなら、その状態は完成形での状態と等しい
useSolvedEdge : {config : Configuration} -> (i : Fin 12) -> isSolved config (Edge i) = True ->
                index i config.edges = index i Configuration.solved.edges
useSolvedEdge i yes with (Vect.index i config.edges) | (Vect.index i Configuration.solved.edges)
  _ | (a, b) | (x, y) = useEqualPair a b x y yes

||| i 番のコーナーピースがそろっているなら、その状態は完成形での状態と等しい
useSolvedCorner : {config : Configuration} -> (i : Fin 8) -> isSolved config (Corner i) = True ->
                  index i config.corners = index i Configuration.solved.corners
useSolvedCorner i yes with (Vect.index i config.corners) | (Vect.index i Configuration.solved.corners)
  _ | (a, b, c) | (x, y, z) = useEqualTriple a b c x y z yes

------------------------------------------------------------
-- 2. 表の行の手順で回すと、そろっているピースが 1 個増える
------------------------------------------------------------

||| turnAll で回した後の i 番のエッジピースの状態は、runEdge で求めた状態である
turnAllRunsEdge : (moves : List Move) -> (config : Configuration) -> (i : Fin 12) ->
                  index i (turnAll moves config).edges = runEdge moves (index i config.edges)
turnAllRunsEdge []              config i = Refl
turnAllRunsEdge (move :: moves) config i =
  trans (turnAllRunsEdge moves (turn move config) i)
        (cong (runEdge moves) (indexNaturality i (turnBy rotateEdge move) config.edges))

||| turnAll で回した後の i 番のコーナーピースの状態は、runCorner で求めた状態である
turnAllRunsCorner : (moves : List Move) -> (config : Configuration) -> (i : Fin 8) ->
                    index i (turnAll moves config).corners = runCorner moves (index i config.corners)
turnAllRunsCorner []              config i = Refl
turnAllRunsCorner (move :: moves) config i =
  trans (turnAllRunsCorner moves (turn move config) i)
        (cong (runCorner moves) (indexNaturality i (turnBy rotateCorner move) config.corners))

||| そろっているピースは、keepsSolved を満たす手順で回しても、そろっている
staySolved : {moves : List Move} -> {config : Configuration} -> (piece : Piece) ->
             isSolved config piece = True -> keepsSolved moves piece = True -> isSolved (turnAll moves config) piece = True
staySolved (Edge i)   yes keeps = rewrite turnAllRunsEdge moves config i   in rewrite useSolvedEdge {config} i yes   in keeps
staySolved (Corner i) yes keeps = rewrite turnAllRunsCorner moves config i in rewrite useSolvedCorner {config} i yes in keeps

||| 先頭から n 個がそろったままで、次の piece もそろえば、n + 1 個がそろっている
addSolved : {n : Nat} -> {moves : List Move} -> {config : Configuration} -> {piece : Piece} ->
            take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [piece] ->
            SolvedUpTo n config -> all (keepsSolved moves) (take n MoveTable.solvingOrder) = True ->
            isSolved (turnAll moves config) piece = True -> SolvedUpTo (S n) (turnAll moves config)
addSolved next before keeps new =
  replace {p = \pieces => all (isSolved (turnAll moves config)) pieces = True} (sym next)
    (toAll _ _ (stay (take n MoveTable.solvingOrder) (fromAll _ _ before) (fromAll _ _ keeps)))
  where
    ||| pieces のどのピースもそろっていて keepsSolved を満たすなら、回した後は、
    ||| pieces の後ろに piece を加えた列のどのピースもそろっている
    stay : (pieces : List Piece) -> All (\p => isSolved config p = True) pieces -> All (\p => keepsSolved moves p = True) pieces ->
           All (\p => isSolved (turnAll moves config) p = True) (pieces ++ [piece])
    stay []        []           []            = [new]
    stay (p :: ps) (yes :: more) (kept :: rest) = staySolved {moves, config} p yes kept :: stay ps more rest

------------------------------------------------------------
-- 3. 次のピースが取りうる状態は、すべて表に載っている
------------------------------------------------------------

||| 状態が state である行が、表にある
hasEdgeRow : {0 n : Nat} -> {0 goal : EdgeState} -> List (EdgeRow n goal) -> EdgeState -> Bool
hasEdgeRow table state = any (\row => row.state == state) table

||| 状態が state である行が、表にある
hasCornerRow : {0 n : Nat} -> {0 goal : CornerState} -> List (CornerRow n goal) -> CornerState -> Bool
hasCornerRow table state = any (\row => row.state == state) table

||| そろった piece の場所が、state の場所と違う
isAwayFromEdge : EdgeState -> Piece -> Bool
isAwayFromEdge state (Edge j)   = not (MkEdgePlace (Vect.index j Configuration.solved.edges) == MkEdgePlace state)
isAwayFromEdge state (Corner _) = True

||| そろった piece の場所が、state の場所と違う
isAwayFromCorner : CornerState -> Piece -> Bool
isAwayFromCorner state (Edge _)   = True
isAwayFromCorner state (Corner j) = not (MkCornerPlace (Vect.index j Configuration.solved.corners) == MkCornerPlace state)

||| 先頭から n 個がそろっているときに、次のエッジピースが取りうる状態である。
||| extra は、最後のエッジピースにだけ加える条件
isPossibleEdge : Nat -> (extra : EdgeState -> Bool) -> EdgeState -> Bool
isPossibleEdge n extra state = shareEdge state && (all (isAwayFromEdge state) (take n MoveTable.solvingOrder) && extra state)

||| 先頭から n 個がそろっているときに、次のコーナーピースが取りうる状態である。
||| extra は、最後の 2 個のコーナーピースにだけ加える条件
isPossibleCorner : Nat -> (extra : CornerState -> Bool) -> CornerState -> Bool
isPossibleCorner n extra state = isClockwise state && (all (isAwayFromCorner state) (take n MoveTable.solvingOrder) && extra state)

||| すべての状態が条件を満たす
checkEdges : (EdgeState -> Bool) -> Bool
checkEdges p = checkFaces (\a => checkFaces (\b => p (a, b)))

||| コーナーピースのすべての状態が条件を満たす
checkCorners : (CornerState -> Bool) -> Bool
checkCorners p = checkFaces (\a => checkFaces (\b => checkFaces (\c => p (a, b, c))))

||| checkEdges p が True なら、エッジピースのどの状態も p を満たす
useEdges : (p : EdgeState -> Bool) -> checkEdges p = True -> (state : EdgeState) -> p state = True
useEdges p yes (a, b) = useFaces (\y => p (a, y)) (useFaces (\x => checkFaces (\y => p (x, y))) yes a) b

||| checkCorners p が True なら、コーナーピースのどの状態も p を満たす
useCorners : (p : CornerState -> Bool) -> checkCorners p = True -> (state : CornerState) -> p state = True
useCorners p yes (a, b, c) =
  useFaces (\z => p (a, b, z))
    (useFaces (\y => checkFaces (\z => p (a, y, z)))
      (useFaces (\x => checkFaces (\y => checkFaces (\z => p (x, y, z)))) yes a) b) c

||| 取りうる状態の行が、すべて表にある
coversEdges : {n : Nat} -> {0 goal : EdgeState} -> (extra : EdgeState -> Bool) -> List (EdgeRow n goal) -> Bool
coversEdges extra table = checkEdges (\state => not (isPossibleEdge n extra state) || hasEdgeRow table state)

||| 取りうる状態の行が、すべて表にある
coversCorners : {n : Nat} -> {0 goal : CornerState} -> (extra : CornerState -> Bool) -> List (CornerRow n goal) -> Bool
coversCorners extra table = checkCorners (\state => not (isPossibleCorner n extra state) || hasCornerRow table state)

||| piece がエッジピースなら、その番号は i より小さい
isBeforeEdge : Fin 12 -> Piece -> Bool
isBeforeEdge i (Edge j)   = finToNat j < finToNat i
isBeforeEdge i (Corner _) = True

||| piece がコーナーピースなら、その番号は i より小さい
isBeforeCorner : Fin 8 -> Piece -> Bool
isBeforeCorner i (Edge _)   = True
isBeforeCorner i (Corner j) = finToNat j < finToNat i

||| p と q がどちらも True なら、p && q も True である
joinAnd : {p, q : Bool} -> p = True -> q = True -> (p && q) = True
joinAnd Refl Refl = Refl

||| 2 つの条件から 3 つ目の条件が出るなら、列全体でもそうである
combineAll : {0 a : Type} -> {p, q, r : a -> Bool} -> ((x : a) -> p x = True -> q x = True -> r x = True) ->
             (xs : List a) -> all p xs = True -> all q xs = True -> all r xs = True
combineAll combine xs ps qs = toAll r xs (go xs (fromAll p xs ps) (fromAll q xs qs))
  where
    ||| ys のどの要素も p と q を満たすなら、どの要素も r を満たす
    go : (ys : List a) -> All (\y => p y = True) ys -> All (\y => q y = True) ys -> All (\y => r y = True) ys
    go []        []        []        = []
    go (y :: ys) (py :: ps) (qy :: qs) = combine y py qy :: go ys ps qs

||| 正しい形のキューブでは、次のエッジピースの状態は、取りうる状態の 1 つである
nextEdgeIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> SolvedUpTo n config ->
                     (i : Fin 12) -> all (isBeforeEdge i) (take n MoveTable.solvingOrder) = True ->
                     (extra : EdgeState -> Bool) -> extra (Vect.index i config.edges) = True ->
                     isPossibleEdge n extra (Vect.index i config.edges) = True
nextEdgeIsPossible wellFormed yes i before extra holds =
  joinAnd (lookupShared wellFormed i) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| piece がそろっていて isBeforeEdge i を満たすなら、その場所は i 番のエッジピースの場所と違う
    away : (piece : Piece) -> isSolved config piece = True -> isBeforeEdge i piece = True ->
           isAwayFromEdge (Vect.index i config.edges) piece = True
    away (Edge j)   yes less = rewrite sym (useSolvedEdge {config} j yes) in cong not (separateEdges wellFormed j i less)
    away (Corner _) _   _    = Refl

||| 正しい形のキューブでは、次のコーナーピースの状態は、取りうる状態の 1 つである
nextCornerIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> SolvedUpTo n config ->
                       (i : Fin 8) -> all (isBeforeCorner i) (take n MoveTable.solvingOrder) = True ->
                       (extra : CornerState -> Bool) -> extra (Vect.index i config.corners) = True ->
                       isPossibleCorner n extra (Vect.index i config.corners) = True
nextCornerIsPossible wellFormed yes i before extra holds =
  joinAnd (lookupClockwise wellFormed i) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| piece がそろっていて isBeforeCorner i を満たすなら、その場所は i 番のコーナーピースの場所と違う
    away : (piece : Piece) -> isSolved config piece = True -> isBeforeCorner i piece = True ->
           isAwayFromCorner (Vect.index i config.corners) piece = True
    away (Edge _)   _   _    = Refl
    away (Corner j) yes less = rewrite sym (useSolvedCorner {config} j yes) in cong not (separateCorners wellFormed j i less)

------------------------------------------------------------
-- 4. 最後の数個では、WellFormed の残りの条件で状態を除く
------------------------------------------------------------

||| そろっている列に含まれるエッジピースの状態は、完成形での状態に等しい
lookupSolvedEdge : {config : Configuration} -> {0 pieces : List Piece} -> All (\piece => isSolved config piece = True) pieces ->
                   (i : Fin 12) -> {auto at : Elem (Edge i) pieces} -> index i config.edges = index i Configuration.solved.edges
lookupSolvedEdge known i = useSolvedEdge {config} i (indexAll at known)

||| そろっている列に含まれるコーナーピースの状態は、完成形での状態に等しい
lookupSolvedCorner : {config : Configuration} -> {0 pieces : List Piece} -> All (\piece => isSolved config piece = True) pieces ->
                     (i : Fin 8) -> {auto at : Elem (Corner i) pieces} -> index i config.corners = index i Configuration.solved.corners
lookupSolvedCorner known i = useSolvedCorner {config} i (indexAll at known)

||| 15 個そろっていれば、エッジピースで完成形と違いうるのは 11 番だけである
leaveOneEdge : {config : Configuration} -> All (\piece => isSolved config piece = True) (take 15 MoveTable.solvingOrder) ->
               config.edges = replaceAt 11 (Vect.index 11 config.edges) Configuration.solved.edges
leaveOneEdge known = vectorExtensionality _ _ same
  where
    ||| i 番のエッジピースの状態は、完成形の 11 番だけを今の状態に置き換えた列の i 番と等しい
    same : (i : Fin 12) -> Vect.index i config.edges = Vect.index i (replaceAt 11 (Vect.index 11 config.edges) Configuration.solved.edges)
    same 0  = lookupSolvedEdge known 0
    same 1  = lookupSolvedEdge known 1
    same 2  = lookupSolvedEdge known 2
    same 3  = lookupSolvedEdge known 3
    same 4  = lookupSolvedEdge known 4
    same 5  = lookupSolvedEdge known 5
    same 6  = lookupSolvedEdge known 6
    same 7  = lookupSolvedEdge known 7
    same 8  = lookupSolvedEdge known 8
    same 9  = lookupSolvedEdge known 9
    same 10 = lookupSolvedEdge known 10
    same 11 = Refl

||| 16 個そろっていれば、エッジピースはすべて完成形と同じである
leaveNoEdge : {config : Configuration} -> All (\piece => isSolved config piece = True) (take 16 MoveTable.solvingOrder) ->
              config.edges = Configuration.solved.edges
leaveNoEdge known =
  trans (leaveOneEdge {config} (take (take 15 MoveTable.solvingOrder) known))
        (cong (\e => replaceAt 11 e Configuration.solved.edges) (lookupSolvedEdge {config} known 11))

||| 18 個そろっていれば、コーナーピースで完成形と違いうるのは 6 番と 7 番だけである
leaveTwoCorners : {config : Configuration} -> All (\piece => isSolved config piece = True) (take 18 MoveTable.solvingOrder) ->
                  config.corners = replaceAt 6 (Vect.index 6 config.corners) (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners)
leaveTwoCorners known = vectorExtensionality _ _ same
  where
    ||| i 番のコーナーピースの状態は、完成形の 6 番と 7 番だけを今の状態に置き換えた列の i 番と等しい
    same : (i : Fin 8) -> Vect.index i config.corners
             = Vect.index i (replaceAt 6 (Vect.index 6 config.corners) (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners))
    same 0 = lookupSolvedCorner known 0
    same 1 = lookupSolvedCorner known 1
    same 2 = lookupSolvedCorner known 2
    same 3 = lookupSolvedCorner known 3
    same 4 = lookupSolvedCorner known 4
    same 5 = lookupSolvedCorner known 5
    same 6 = Refl
    same 7 = Refl

||| 19 個そろっていれば、コーナーピースで完成形と違いうるのは 7 番だけである
leaveOneCorner : {config : Configuration} -> All (\piece => isSolved config piece = True) (take 19 MoveTable.solvingOrder) ->
                 config.corners = replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners
leaveOneCorner known =
  trans (leaveTwoCorners {config} (take (take 18 MoveTable.solvingOrder) known))
        (cong (\c => replaceAt 6 c (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners))
              (lookupSolvedCorner {config} known 6))

||| 最後のエッジピースが state なら、シールの位置の交換の回数は偶数である
requireEvenEdge : EdgeState -> Bool
requireEvenEdge state =
  not (needsOddEdgeSwaps (MkConfiguration (replaceAt 11 state Configuration.solved.edges) Configuration.solved.corners))

||| 最後のエッジピースだけが裏返っていることはない
rejectFlip : {config : Configuration} -> WellFormed config -> SolvedUpTo 15 config -> requireEvenEdge (Vect.index 11 config.edges) = True
rejectFlip wellFormed yes = cong not (trans
  (cong (\edges => needsOddEdgeSwaps (MkConfiguration edges Configuration.solved.corners)) (sym (leaveOneEdge {config} (fromAll _ _ yes))))
  wellFormed.evenEdgeSwaps)

||| 6 番が state のとき、7 番のコーナーピースは last の状態を取りうる
allowsLast : (state, last : CornerState) -> Bool
allowsLast state last =
  isPossibleCorner 18 (const True) last
    && (not (MkCornerPlace state == MkCornerPlace last)
    && not (needsOddPieceSwaps (MkConfiguration Configuration.solved.edges (replaceAt 6 state (replaceAt 7 last Configuration.solved.corners)))))

||| 6 番が state のとき、7 番のコーナーピースが取りうる状態が残っている
leaveCorner : CornerState -> Bool
leaveCorner state = not (checkCorners (\last => not (allowsLast state last)))

||| 最後の 2 個のコーナーピースの場所だけが入れ替わっていることはない
rejectSwap : {config : Configuration} -> WellFormed config -> SolvedUpTo 18 config -> leaveCorner (Vect.index 6 config.corners) = True
rejectSwap wellFormed yes = go (Vect.index 6 config.corners) (Vect.index 7 config.corners)
    (joinAnd (nextCornerIsPossible {n = 18} wellFormed yes 7 Refl (const True) Refl)
    (joinAnd (cong not (separateCorners wellFormed 6 7 Refl)) (cong not even)))
  where
    ||| solvingOrder の先頭から 18 個のピースは、どれもそろっている
    known : All (\piece => isSolved config piece = True) (take 18 MoveTable.solvingOrder)
    known = fromAll _ _ yes
    ||| エッジピースを完成形のままにし、コーナーピースの 6 番と 7 番だけを今の状態にした配置では、
    ||| needsOddPieceSwaps の結果は False である
    even : needsOddPieceSwaps (MkConfiguration Configuration.solved.edges
             (replaceAt 6 (Vect.index 6 config.corners) (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners))) = False
    even = trans
      (cong2 (\edges, corners => needsOddPieceSwaps (MkConfiguration edges corners))
             (sym (leaveNoEdge {config} (take (take 16 MoveTable.solvingOrder) known))) (sym (leaveTwoCorners {config} known)))
      wellFormed.evenPieceSwaps
    ||| 6 番が state のとき、7 番のコーナーピースが last の状態を取りうるなら、取りうる状態が残っている
    go : (state, last : CornerState) -> allowsLast state last = True -> leaveCorner state = True
    go state last allowed with (checkCorners (\other => not (allowsLast state other))) proof none
      _ | False = Refl
      _ | True  = absurd (trans (sym (cong not allowed)) (useCorners (\other => not (allowsLast state other)) none last))

||| 最後のコーナーピースが state なら、ひねりの数の合計は 3 の倍数である
requireNoTwist : CornerState -> Bool
requireNoTwist state = sumTwists (MkConfiguration Configuration.solved.edges (replaceAt 7 state Configuration.solved.corners)) == 0

||| 最後のコーナーピースだけがひねられていることはない
rejectTwist : {config : Configuration} -> WellFormed config -> SolvedUpTo 19 config -> requireNoTwist (Vect.index 7 config.corners) = True
rejectTwist wellFormed yes = cong (== 0) (trans
  (cong (\corners => sumTwists (MkConfiguration Configuration.solved.edges corners)) (sym (leaveOneCorner {config} (fromAll _ _ yes))))
  wellFormed.twistsDivisible)

------------------------------------------------------------
-- 5. 次の 1 個をそろえる
------------------------------------------------------------

||| 先頭から n 個のピースがそろった配置から、次の 1 個もそろえる手順を返す関数の型
public export
SolvesNext : Nat -> Type
SolvesNext n = (config : Configuration) -> (0 wellFormed : WellFormed config) -> (0 yes : SolvedUpTo n config) ->
               (moves : List Move ** SolvedUpTo (S n) (turnAll moves config))

||| 状態が wanted の行を取り出す
pickRow : {0 row, state : Type} -> (getState : row -> state) -> (same : state -> state -> Bool) ->
          (useSame : (d, e : state) -> same d e = True -> d = e) ->
          (wanted : state) -> (rows : List row) -> (0 found : any (\r => same (getState r) wanted) rows = True) ->
          (r : row ** getState r = wanted)
pickRow getState same useSame wanted []        found = void (absurd found)
pickRow getState same useSame wanted (r :: rs) found with (same (getState r) wanted) proof this
  _ | True  = (r ** useSame _ _ this)
  _ | False = pickRow getState same useSame wanted rs found

||| 表から i 番のエッジピースの状態の行を選び、その手順を返す。extra は、取りうる状態をさらに絞る条件
useEdgeTableWith : {n : Nat} -> (i : Fin 12) -> (table : List (EdgeRow n (Vect.index i Configuration.solved.edges))) ->
                   (extra : EdgeState -> Bool) ->
                   (0 holds : {config : Configuration} -> WellFormed config -> SolvedUpTo n config -> extra (Vect.index i config.edges) = True) ->
                   {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge i]} ->
                   {auto 0 before : all (isBeforeEdge i) (take n MoveTable.solvingOrder) = True} ->
                   {auto 0 covers : coversEdges {n} extra table = True} -> SolvesNext n
useEdgeTableWith i table extra holds config wellFormed yes =
  let 0 possible = nextEdgeIsPossible {n} wellFormed yes i before extra (holds wellFormed yes)
      0 found    = useImplied possible (useEdges (\state => not (isPossibleEdge n extra state) || hasEdgeRow table state) covers _)
      (row ** same) = pickRow (.state) (==) (\(a, b), (x, y) => useEqualPair a b x y) (Vect.index i config.edges) table found
      0 arrives : (Vect.index i (turnAll row.moves config).edges = Vect.index i Configuration.solved.edges)
                = trans (turnAllRunsEdge row.moves config i) (trans (cong (runEdge row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addSolved {n, config, moves = row.moves, piece = Edge i} isNext yes row.keeps (rewrite arrives in self _)))
  where
    ||| エッジピースのどの状態も、自分自身と == で比べると True になる
    self : (e : EdgeState) -> (e == e) = True
    self (a, b) = pairSelf a b

||| 表から i 番のコーナーピースの状態の行を選び、その手順を返す。extra は、取りうる状態をさらに絞る条件
useCornerTableWith : {n : Nat} -> (i : Fin 8) -> (table : List (CornerRow n (Vect.index i Configuration.solved.corners))) ->
                     (extra : CornerState -> Bool) ->
                     (0 holds : {config : Configuration} -> WellFormed config -> SolvedUpTo n config -> extra (Vect.index i config.corners) = True) ->
                     {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner i]} ->
                     {auto 0 before : all (isBeforeCorner i) (take n MoveTable.solvingOrder) = True} ->
                     {auto 0 covers : coversCorners {n} extra table = True} -> SolvesNext n
useCornerTableWith i table extra holds config wellFormed yes =
  let 0 possible = nextCornerIsPossible {n} wellFormed yes i before extra (holds wellFormed yes)
      0 found    = useImplied possible (useCorners (\state => not (isPossibleCorner n extra state) || hasCornerRow table state) covers _)
      (row ** same) = pickRow (.state) (==) (\(a, b, c), (x, y, z) => useEqualTriple a b c x y z) (Vect.index i config.corners) table found
      0 arrives : (Vect.index i (turnAll row.moves config).corners = Vect.index i Configuration.solved.corners)
                = trans (turnAllRunsCorner row.moves config i) (trans (cong (runCorner row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addSolved {n, config, moves = row.moves, piece = Corner i} isNext yes row.keeps (rewrite arrives in self _)))
  where
    ||| コーナーピースのどの状態も、自分自身と == で比べると True になる
    self : (c : CornerState) -> (c == c) = True
    self (a, b, c) = tripleSelf a b c

||| 表から i 番のエッジピースの状態の行を選び、先頭から n 個がそろったまま、そのピースもそろえる。
||| 取りうる状態を絞る条件は加えない
useEdgeTable : {n : Nat} -> (i : Fin 12) -> (table : List (EdgeRow n (Vect.index i Configuration.solved.edges))) ->
               {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge i]} ->
               {auto 0 before : all (isBeforeEdge i) (take n MoveTable.solvingOrder) = True} ->
               {auto 0 covers : coversEdges {n} (const True) table = True} -> SolvesNext n
useEdgeTable i table = useEdgeTableWith i table (const True) (\_, _ => Refl)

||| 表から i 番のコーナーピースの状態の行を選び、先頭から n 個がそろったまま、そのピースもそろえる。
||| 取りうる状態を絞る条件は加えない
useCornerTable : {n : Nat} -> (i : Fin 8) -> (table : List (CornerRow n (Vect.index i Configuration.solved.corners))) ->
                 {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner i]} ->
                 {auto 0 before : all (isBeforeCorner i) (take n MoveTable.solvingOrder) = True} ->
                 {auto 0 covers : coversCorners {n} (const True) table = True} -> SolvesNext n
useCornerTable i table = useCornerTableWith i table (const True) (\_, _ => Refl)

||| 先頭から n 個のピースがそろった正しい形のキューブについて、次の 1 個もそろえる手順
export
solveNext : (n : Fin 20) -> SolvesNext (finToNat n)
solveNext 0  = useEdgeTable 0 downFrontEdge
solveNext 1  = useEdgeTable 1 downRightEdge
solveNext 2  = useEdgeTable 2 downBackEdge
solveNext 3  = useEdgeTable 3 downLeftEdge
solveNext 4  = useCornerTable 0 downFrontRightCorner
solveNext 5  = useCornerTable 1 downRightBackCorner
solveNext 6  = useCornerTable 2 downBackLeftCorner
solveNext 7  = useCornerTable 3 downLeftFrontCorner
solveNext 8  = useEdgeTable 4 frontRightEdge
solveNext 9  = useEdgeTable 5 backRightEdge
solveNext 10 = useEdgeTable 6 backLeftEdge
solveNext 11 = useEdgeTable 7 frontLeftEdge
solveNext 12 = useEdgeTable 8 upFrontEdge
solveNext 13 = useEdgeTable 9 upRightEdge
solveNext 14 = useEdgeTable 10 upBackEdge
solveNext 15 = useEdgeTableWith 11 upLeftEdge requireEvenEdge rejectFlip
solveNext 16 = useCornerTable 4 upRightFrontCorner
solveNext 17 = useCornerTable 5 upBackRightCorner
solveNext 18 = useCornerTableWith 6 upLeftBackCorner leaveCorner rejectSwap
solveNext 19 = useCornerTableWith 7 upFrontLeftCorner requireNoTwist rejectTwist

||| 20 個すべてがそろっていれば、完成形である
export
finishAll : {config : Configuration} -> SolvedUpTo 20 config -> config = Configuration.solved
finishAll {config = MkConfiguration edges corners} yes =
  cong2 MkConfiguration
    (leaveNoEdge {config = MkConfiguration edges corners} (take (take 16 MoveTable.solvingOrder) known))
    (trans (leaveOneCorner {config = MkConfiguration edges corners} (take (take 19 MoveTable.solvingOrder) known))
           (cong (\c => replaceAt 7 c Configuration.solved.corners) (lookupSolvedCorner {config = MkConfiguration edges corners} known 7)))
  where
    ||| solvingOrder の先頭から 20 個のピースは、どれもそろっている
    known : All (\piece => isSolved (MkConfiguration edges corners) piece = True) (take 20 MoveTable.solvingOrder)
    known = fromAll _ _ yes
