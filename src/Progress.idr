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

||| config で piece がそろっている
public export
isAligned : Configuration -> Piece -> Bool
isAligned config (Edge i)   = index i config.edges == index i solved.edges
isAligned config (Corner i) = index i config.corners == index i solved.corners

||| config で、solvingOrder の先頭から n 個のピースがそろっている
public export
AlignedUpTo : Nat -> Configuration -> Type
AlignedUpTo n config = all (isAligned config) (take n MoveTable.solvingOrder) = True

||| all p xs が True なら、xs のどの要素 x でも p x は True である
fromAll : (p : a -> Bool) -> (xs : List a) -> all p xs = True -> All (\x => p x = True) xs
fromAll p xs yes = snd (go True xs yes)
  where
    ||| before から始めて ys について all を計算した結果が True なら、before は True で、ys のどの要素 y でも p y は True である
    go : (before : Lazy Bool) -> (ys : List a) -> force (foldl (\done, y => force done && p y) before ys) = True ->
         (force before = True, All (\y => p y = True) ys)
    go before []        yes = (yes, [])
    go before (y :: ys) yes =
      let (both, rest) = go (force before && p y) ys yes
      in (andLeft both, andRight {p = force before} both :: rest)

||| xs のどの要素 x でも p x が True なら、all p xs は True である
toAll : (p : a -> Bool) -> (xs : List a) -> All (\x => p x = True) xs -> all p xs = True
toAll p xs holds = go True xs Refl holds
  where
    ||| before が True で、ys のどの要素 y でも p y が True なら、before から始めて ys について all を計算した結果も True である
    go : (before : Lazy Bool) -> (ys : List a) -> force before = True -> All (\y => p y = True) ys ->
         force (foldl (\done, y => force done && p y) before ys) = True
    go before []        yes []              = yes
    go before (y :: ys) yes (holds :: rest) = go (force before && p y) ys (rewrite yes in holds) rest

||| i 番目のエッジピースがそろっているなら、その状態は完成形での状態と等しい。isSolved の Bool の結果を等式に直す
useAlignedEdge : {config : Configuration} -> (i : Fin 12) -> isAligned config (Edge i) = True ->
                 index i config.edges = index i Configuration.solved.edges
useAlignedEdge i yes with (Vect.index i config.edges) | (Vect.index i Configuration.solved.edges)
  _ | (a, b) | (x, y) = useEqualPair a b x y yes

||| i 番目のコーナーピースがそろっているなら、その状態は完成形での状態と等しい。isSolved の Bool の結果を等式に直す
useAlignedCorner : {config : Configuration} -> (i : Fin 8) -> isAligned config (Corner i) = True ->
                   index i config.corners = index i Configuration.solved.corners
useAlignedCorner i yes with (Vect.index i config.corners) | (Vect.index i Configuration.solved.corners)
  _ | (a, b, c) | (x, y, z) = useEqualTriple a b c x y z yes

------------------------------------------------------------
-- 2. 表の行の手を回すと、そろっているピースが 1 個増える
------------------------------------------------------------

||| moves の手を先頭から順にキューブ全体に回したあとの i 番目のエッジピースの状態は、そのピースだけを run で回した状態と等しい
turnAllRunsEdge : (moves : List Move) -> (config : Configuration) -> (i : Fin 12) ->
                  index i (turnAll moves config).edges = run moves (index i config.edges)
turnAllRunsEdge []              config i = Refl
turnAllRunsEdge (move :: moves) config i =
  trans (turnAllRunsEdge moves (turn move config) i)
        (cong (run moves) (indexNaturality i (turnBy move) config.edges))

||| moves の手を先頭から順にキューブ全体に回したあとの i 番目のコーナーピースの状態は、そのピースだけを run で回した状態と等しい
turnAllRunsCorner : (moves : List Move) -> (config : Configuration) -> (i : Fin 8) ->
                    index i (turnAll moves config).corners = run moves (index i config.corners)
turnAllRunsCorner []              config i = Refl
turnAllRunsCorner (move :: moves) config i =
  trans (turnAllRunsCorner moves (turn move config) i)
        (cong (run moves) (indexNaturality i (turnBy move) config.corners))

||| そろっている piece は、keepsSolved moves piece が True なら、moves の手を先頭から順に回したあともそろっている
stayAligned : {moves : List Move} -> {config : Configuration} -> (piece : Piece) ->
              isAligned config piece = True -> keepsAligned moves piece = True -> isAligned (turnAll moves config) piece = True
stayAligned (Edge i)   yes keeps = rewrite turnAllRunsEdge moves config i   in rewrite useAlignedEdge {config} i yes   in keeps
stayAligned (Corner i) yes keeps = rewrite turnAllRunsCorner moves config i in rewrite useAlignedCorner {config} i yes in keeps

||| solvingOrder の n + 1 個目を piece とする。moves の手を先頭から順に回しても先頭から n 個がそろったままで、
||| piece もそろうなら、回したあとは先頭から n + 1 個がそろっている
addAligned : {n : Nat} -> {moves : List Move} -> {config : Configuration} -> {piece : Piece} ->
             take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [piece] ->
             AlignedUpTo n config -> all (keepsAligned moves) (take n MoveTable.solvingOrder) = True ->
             isAligned (turnAll moves config) piece = True -> AlignedUpTo (S n) (turnAll moves config)
addAligned next before keeps new =
  replace {p = \pieces => all (isAligned (turnAll moves config)) pieces = True} (sym next)
    (toAll _ _ (stay (take n MoveTable.solvingOrder) (fromAll _ _ before) (fromAll _ _ keeps)))
  where
    ||| pieces のどのピースもそろっていて keepsSolved moves を満たすとする。moves の手を先頭から順に回したあとは、
    ||| pieces の後ろに piece を加えた列のどのピースもそろっている
    stay : (pieces : List Piece) -> All (\p => isAligned config p = True) pieces -> All (\p => keepsAligned moves p = True) pieces ->
           All (\p => isAligned (turnAll moves config) p = True) (pieces ++ [piece])
    stay []        []           []            = [new]
    stay (p :: ps) (yes :: more) (kept :: rest) = stayAligned {moves, config} p yes kept :: stay ps more rest

------------------------------------------------------------
-- 3. 次のピースが取りうる状態は、すべて表に載っている
------------------------------------------------------------

||| 状態が state の行が table にある
hasEdgeRow : {0 n : Nat} -> {0 goal : EdgeState} -> List (EdgeRow n goal) -> EdgeState -> Bool
hasEdgeRow table state = any (\row => row.state == state) table

||| 状態が state の行が table にある
hasCornerRow : {0 n : Nat} -> {0 goal : CornerState} -> List (CornerRow n goal) -> CornerState -> Bool
hasCornerRow table state = any (\row => row.state == state) table

||| piece がそろったときの場所は、状態が state のエッジピースの場所と違う。piece がコーナーピースなら True
isAwayFromEdge : EdgeState -> Piece -> Bool
isAwayFromEdge state (Edge j)   = not (MkEdgePlace (Vect.index j Configuration.solved.edges) == MkEdgePlace state)
isAwayFromEdge state (Corner _) = True

||| piece がそろったときの場所は、状態が state のコーナーピースの場所と違う。piece がエッジピースなら True
isAwayFromCorner : CornerState -> Piece -> Bool
isAwayFromCorner state (Edge _)   = True
isAwayFromCorner state (Corner j) = not (MkCornerPlace (Vect.index j Configuration.solved.corners) == MkCornerPlace state)

||| solvingOrder の先頭から n 個がそろっているとき、次のエッジピースは state の状態を取りうる。
||| state の 2 つの面が同じ辺を共有し、そろった n 個と場所が重ならず、extra state が True であることを言う。
||| extra は、最後のエッジピースで WellFormed の条件を加えるのに使う
isPossibleEdge : Nat -> (extra : EdgeState -> Bool) -> EdgeState -> Bool
isPossibleEdge n extra state = shareEdge state && (all (isAwayFromEdge state) (take n MoveTable.solvingOrder) && extra state)

||| solvingOrder の先頭から n 個がそろっているとき、次のコーナーピースは state の状態を取りうる。
||| state の 3 つの面が同じ頂点を共有して時計回りに並び、そろった n 個と場所が重ならず、extra state が True であることを言う。
||| extra は、最後の 2 個のコーナーピースで WellFormed の条件を加えるのに使う
isPossibleCorner : Nat -> (extra : CornerState -> Bool) -> CornerState -> Bool
isPossibleCorner n extra state = isClockwise state && (all (isAwayFromCorner state) (take n MoveTable.solvingOrder) && extra state)

||| 面の組 (a, b) のどれでも、p (a, b) は True である。型検査のときに計算して確かめる
checkEdges : (EdgeState -> Bool) -> Bool
checkEdges p = checkFaces (\a => checkFaces (\b => p (a, b)))

||| 面の組 (a, b, c) のどれでも、p (a, b, c) は True である。型検査のときに計算して確かめる
checkCorners : (CornerState -> Bool) -> Bool
checkCorners p = checkFaces (\a => checkFaces (\b => checkFaces (\c => p (a, b, c))))

||| checkEdges p が True なら、どの state でも p state は True である
useEdges : (p : EdgeState -> Bool) -> checkEdges p = True -> (state : EdgeState) -> p state = True
useEdges p yes (a, b) = useFaces (\y => p (a, y)) (useFaces (\x => checkFaces (\y => p (x, y))) yes a) b

||| checkCorners p が True なら、どの state でも p state は True である
useCorners : (p : CornerState -> Bool) -> checkCorners p = True -> (state : CornerState) -> p state = True
useCorners p yes (a, b, c) =
  useFaces (\z => p (a, b, z))
    (useFaces (\y => checkFaces (\z => p (a, y, z)))
      (useFaces (\x => checkFaces (\y => checkFaces (\z => p (x, y, z)))) yes a) b) c

||| solvingOrder の先頭から n 個がそろっているとき、次のエッジピースが取りうる状態は、どれも table に行がある
coversEdges : {n : Nat} -> {0 goal : EdgeState} -> (extra : EdgeState -> Bool) -> List (EdgeRow n goal) -> Bool
coversEdges extra table = checkEdges (\state => not (isPossibleEdge n extra state) || hasEdgeRow table state)

||| solvingOrder の先頭から n 個がそろっているとき、次のコーナーピースが取りうる状態は、どれも table に行がある
coversCorners : {n : Nat} -> {0 goal : CornerState} -> (extra : CornerState -> Bool) -> List (CornerRow n goal) -> Bool
coversCorners extra table = checkCorners (\state => not (isPossibleCorner n extra state) || hasCornerRow table state)

||| piece が Edge j なら、j は i より小さい。piece がコーナーピースなら True
isBeforeEdge : Fin 12 -> Piece -> Bool
isBeforeEdge i (Edge j)   = finToNat j < finToNat i
isBeforeEdge i (Corner _) = True

||| piece が Corner j なら、j は i より小さい。piece がエッジピースなら True
isBeforeCorner : Fin 8 -> Piece -> Bool
isBeforeCorner i (Edge _)   = True
isBeforeCorner i (Corner j) = finToNat j < finToNat i

||| p と q がどちらも True なら、p && q も True である
joinAnd : {p, q : Bool} -> p = True -> q = True -> (p && q) = True
joinAnd Refl Refl = Refl

||| どの x でも、p x と q x が True なら r x も True だとする。このとき、all p xs と all q xs が True なら、all r xs も True である
combineAll : {0 a : Type} -> {p, q, r : a -> Bool} -> ((x : a) -> p x = True -> q x = True -> r x = True) ->
             (xs : List a) -> all p xs = True -> all q xs = True -> all r xs = True
combineAll combine xs ps qs = toAll r xs (go xs (fromAll p xs ps) (fromAll q xs qs))
  where
    ||| ys のどの要素 y でも p y と q y が True なら、ys のどの要素 y でも r y は True である
    go : (ys : List a) -> All (\y => p y = True) ys -> All (\y => q y = True) ys -> All (\y => r y = True) ys
    go []        []        []        = []
    go (y :: ys) (py :: ps) (qy :: qs) = combine y py qy :: go ys ps qs

||| 正しい形のキューブで solvingOrder の先頭から n 個がそろっていれば、i 番目のエッジピースは次のエッジピースとして取りうる状態にある。
||| ただし、そろった n 個のエッジピースの番号はどれも i より小さく、そのピースの今の状態で extra が True とする
nextEdgeIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> AlignedUpTo n config ->
                     (i : Fin 12) -> all (isBeforeEdge i) (take n MoveTable.solvingOrder) = True ->
                     (extra : EdgeState -> Bool) -> extra (Vect.index i config.edges) = True ->
                     isPossibleEdge n extra (Vect.index i config.edges) = True
nextEdgeIsPossible wellFormed yes i before extra holds =
  joinAnd (lookupShared wellFormed i) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| そろっていて isBeforeEdge i を満たす piece は、i 番目のエッジピースと場所が違う
    away : (piece : Piece) -> isAligned config piece = True -> isBeforeEdge i piece = True ->
           isAwayFromEdge (Vect.index i config.edges) piece = True
    away (Edge j)   yes less = rewrite sym (useAlignedEdge {config} j yes) in cong not (separateEdges wellFormed j i less)
    away (Corner _) _   _    = Refl

||| 正しい形のキューブで solvingOrder の先頭から n 個がそろっていれば、i 番目のコーナーピースは次のコーナーピースとして取りうる状態にある。
||| ただし、そろった n 個のコーナーピースの番号はどれも i より小さく、そのピースの今の状態で extra が True とする
nextCornerIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> AlignedUpTo n config ->
                       (i : Fin 8) -> all (isBeforeCorner i) (take n MoveTable.solvingOrder) = True ->
                       (extra : CornerState -> Bool) -> extra (Vect.index i config.corners) = True ->
                       isPossibleCorner n extra (Vect.index i config.corners) = True
nextCornerIsPossible wellFormed yes i before extra holds =
  joinAnd (lookupClockwise wellFormed i) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| そろっていて isBeforeCorner i を満たす piece は、i 番目のコーナーピースと場所が違う
    away : (piece : Piece) -> isAligned config piece = True -> isBeforeCorner i piece = True ->
           isAwayFromCorner (Vect.index i config.corners) piece = True
    away (Edge _)   _   _    = Refl
    away (Corner j) yes less = rewrite sym (useAlignedCorner {config} j yes) in cong not (separateCorners wellFormed j i less)

------------------------------------------------------------
-- 4. 最後の数個では、WellFormed の残りの条件で状態を除く
------------------------------------------------------------

||| pieces のどのピースもそろっているなら、pieces に含まれる i 番目のエッジピースの状態は、完成形での状態と等しい
lookupAlignedEdge : {config : Configuration} -> {0 pieces : List Piece} -> All (\piece => isAligned config piece = True) pieces ->
                    (i : Fin 12) -> {auto at : Elem (Edge i) pieces} -> index i config.edges = index i Configuration.solved.edges
lookupAlignedEdge known i = useAlignedEdge {config} i (indexAll at known)

||| pieces のどのピースもそろっているなら、pieces に含まれる i 番目のコーナーピースの状態は、完成形での状態と等しい
lookupAlignedCorner : {config : Configuration} -> {0 pieces : List Piece} -> All (\piece => isAligned config piece = True) pieces ->
                      (i : Fin 8) -> {auto at : Elem (Corner i) pieces} -> index i config.corners = index i Configuration.solved.corners
lookupAlignedCorner known i = useAlignedCorner {config} i (indexAll at known)

||| solvingOrder の先頭から 15 個がそろっていれば、エッジピースの並びは、完成形の 11 番目だけを今の状態に置き換えた並びと等しい
leaveOneEdge : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 15 MoveTable.solvingOrder) ->
               config.edges = replaceAt 11 (Vect.index 11 config.edges) Configuration.solved.edges
leaveOneEdge known = vectorExtensionality _ _ same
  where
    ||| i 番目のエッジピースの状態は、完成形の 11 番目だけを今の状態に置き換えた並びの i 番目と等しい
    same : (i : Fin 12) -> Vect.index i config.edges = Vect.index i (replaceAt 11 (Vect.index 11 config.edges) Configuration.solved.edges)
    same 0  = lookupAlignedEdge known 0
    same 1  = lookupAlignedEdge known 1
    same 2  = lookupAlignedEdge known 2
    same 3  = lookupAlignedEdge known 3
    same 4  = lookupAlignedEdge known 4
    same 5  = lookupAlignedEdge known 5
    same 6  = lookupAlignedEdge known 6
    same 7  = lookupAlignedEdge known 7
    same 8  = lookupAlignedEdge known 8
    same 9  = lookupAlignedEdge known 9
    same 10 = lookupAlignedEdge known 10
    same 11 = Refl

||| solvingOrder の先頭から 16 個がそろっていれば、エッジピースの並びは完成形と等しい
leaveNoEdge : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 16 MoveTable.solvingOrder) ->
              config.edges = Configuration.solved.edges
leaveNoEdge known =
  trans (leaveOneEdge {config} (take (take 15 MoveTable.solvingOrder) known))
        (cong (\e => replaceAt 11 e Configuration.solved.edges) (lookupAlignedEdge {config} known 11))

||| solvingOrder の先頭から 18 個がそろっていれば、コーナーピースの並びは、完成形の 6 番目と 7 番目だけを今の状態に置き換えた並びと等しい
leaveTwoCorners : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 18 MoveTable.solvingOrder) ->
                  config.corners = replaceAt 6 (Vect.index 6 config.corners) (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners)
leaveTwoCorners known = vectorExtensionality _ _ same
  where
    ||| i 番目のコーナーピースの状態は、完成形の 6 番目と 7 番目だけを今の状態に置き換えた並びの i 番目と等しい
    same : (i : Fin 8) -> Vect.index i config.corners
             = Vect.index i (replaceAt 6 (Vect.index 6 config.corners) (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners))
    same 0 = lookupAlignedCorner known 0
    same 1 = lookupAlignedCorner known 1
    same 2 = lookupAlignedCorner known 2
    same 3 = lookupAlignedCorner known 3
    same 4 = lookupAlignedCorner known 4
    same 5 = lookupAlignedCorner known 5
    same 6 = Refl
    same 7 = Refl

||| solvingOrder の先頭から 19 個がそろっていれば、コーナーピースの並びは、完成形の 7 番目だけを今の状態に置き換えた並びと等しい
leaveOneCorner : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 19 MoveTable.solvingOrder) ->
                 config.corners = replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners
leaveOneCorner known =
  trans (leaveTwoCorners {config} (take (take 18 MoveTable.solvingOrder) known))
        (cong (\c => replaceAt 6 c (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners))
              (lookupAlignedCorner {config} known 6))

||| 完成形の 11 番目のエッジピースだけを state にしたキューブは、シールの交換を偶数回して完成形に戻せる。
||| 最後のエッジピースの表で、取りうる状態を絞る条件である
requireEvenEdge : EdgeState -> Bool
requireEvenEdge state =
  not (needsOddEdgeSwaps (MkConfiguration (replaceAt 11 state Configuration.solved.edges) Configuration.solved.corners))

||| 正しい形のキューブで solvingOrder の先頭から 15 個がそろっていれば、11 番目のエッジピースの状態は requireEvenEdge を満たす
rejectFlip : {config : Configuration} -> WellFormed config -> AlignedUpTo 15 config -> requireEvenEdge (Vect.index 11 config.edges) = True
rejectFlip wellFormed yes = cong not (trans
  (cong (\edges => needsOddEdgeSwaps (MkConfiguration edges Configuration.solved.corners)) (sym (leaveOneEdge {config} (fromAll _ _ yes))))
  wellFormed.evenEdgeSwaps)

||| 6 番目のコーナーピースが state のとき、7 番目のコーナーピースは last の状態を取りうる。
||| last が先頭から 18 個とも state とも場所が重ならず、エッジピースを完成形のままにして 6 番目を state、7 番目を last にした
||| キューブを、ピースの交換を偶数回して完成形に戻せることを言う
allowsLast : (state, last : CornerState) -> Bool
allowsLast state last =
  isPossibleCorner 18 (const True) last
    && (not (MkCornerPlace state == MkCornerPlace last)
    && not (needsOddPieceSwaps (MkConfiguration Configuration.solved.edges (replaceAt 6 state (replaceAt 7 last Configuration.solved.corners)))))

||| 6 番目のコーナーピースが state のとき、7 番目のコーナーピースが取りうる状態が 1 つ以上ある。
||| 6 番目のコーナーピースの表で、取りうる状態を絞る条件である
leaveCorner : CornerState -> Bool
leaveCorner state = not (checkCorners (\last => not (allowsLast state last)))

||| 正しい形のキューブで solvingOrder の先頭から 18 個がそろっていれば、6 番目のコーナーピースの状態は leaveCorner を満たす
rejectSwap : {config : Configuration} -> WellFormed config -> AlignedUpTo 18 config -> leaveCorner (Vect.index 6 config.corners) = True
rejectSwap wellFormed yes = go (Vect.index 6 config.corners) (Vect.index 7 config.corners)
    (joinAnd (nextCornerIsPossible {n = 18} wellFormed yes 7 Refl (const True) Refl)
    (joinAnd (cong not (separateCorners wellFormed 6 7 Refl)) (cong not even)))
  where
    ||| solvingOrder の先頭から 18 個のピースは、どれもそろっている
    known : All (\piece => isAligned config piece = True) (take 18 MoveTable.solvingOrder)
    known = fromAll _ _ yes
    ||| エッジピースを完成形のままにし、6 番目と 7 番目のコーナーピースだけを今の状態にしたキューブは、
    ||| ピースの交換を偶数回して完成形に戻せる
    even : needsOddPieceSwaps (MkConfiguration Configuration.solved.edges
             (replaceAt 6 (Vect.index 6 config.corners) (replaceAt 7 (Vect.index 7 config.corners) Configuration.solved.corners))) = False
    even = trans
      (cong2 (\edges, corners => needsOddPieceSwaps (MkConfiguration edges corners))
             (sym (leaveNoEdge {config} (take (take 16 MoveTable.solvingOrder) known))) (sym (leaveTwoCorners {config} known)))
      wellFormed.evenPieceSwaps
    ||| 6 番目のコーナーピースが state のとき、7 番目のコーナーピースが last の状態を取りうるなら、leaveCorner state は True である
    go : (state, last : CornerState) -> allowsLast state last = True -> leaveCorner state = True
    go state last allowed with (checkCorners (\other => not (allowsLast state other))) proof none
      _ | False = Refl
      _ | True  = absurd (trans (sym (cong not allowed)) (useCorners (\other => not (allowsLast state other)) none last))

||| 完成形の 7 番目のコーナーピースだけを state にしたキューブでは、ひねりの数の合計が 3 の倍数である。
||| 最後のコーナーピースの表で、取りうる状態を絞る条件である
requireNoTwist : CornerState -> Bool
requireNoTwist state = sumTwists (MkConfiguration Configuration.solved.edges (replaceAt 7 state Configuration.solved.corners)) == 0

||| 正しい形のキューブで solvingOrder の先頭から 19 個がそろっていれば、7 番目のコーナーピースの状態は requireNoTwist を満たす
rejectTwist : {config : Configuration} -> WellFormed config -> AlignedUpTo 19 config -> requireNoTwist (Vect.index 7 config.corners) = True
rejectTwist wellFormed yes = cong (== 0) (trans
  (cong (\corners => sumTwists (MkConfiguration Configuration.solved.edges corners)) (sym (leaveOneCorner {config} (fromAll _ _ yes))))
  wellFormed.twistsDivisible)

------------------------------------------------------------
-- 5. 次の 1 個をそろえる
------------------------------------------------------------

||| solvingOrder の先頭から n 個がそろった正しい形のキューブは、手を回して先頭から n + 1 個をそろえられる
public export
SolvesNext : Nat -> Type
SolvesNext n = (config : Configuration) -> (0 wellFormed : WellFormed config) -> (0 yes : AlignedUpTo n config) ->
               (moves : List Move ** AlignedUpTo (S n) (turnAll moves config))

||| 状態が wanted の行が rows にあるとき、その行を、状態が wanted であることの証明と一緒に取り出す
pickRow : {0 row, state : Type} -> (getState : row -> state) -> (same : state -> state -> Bool) ->
          (useSame : (d, e : state) -> same d e = True -> d = e) ->
          (wanted : state) -> (rows : List row) -> (0 found : any (\r => same (getState r) wanted) rows = True) ->
          (r : row ** getState r = wanted)
pickRow getState same useSame wanted []        found = void (absurd found)
pickRow getState same useSame wanted (r :: rs) found with (same (getState r) wanted) proof this
  _ | True  = (r ** useSame _ _ this)
  _ | False = pickRow getState same useSame wanted rs found

||| solvingOrder の n + 1 個目が i 番目のエッジピースのとき、そのピースの表 table から SolvesNext n を作る。
||| extra は取りうる状態を絞る条件で、holds は正しい形のキューブで extra が成り立つことの証明である
useEdgeTableWith : {n : Nat} -> (i : Fin 12) -> (table : List (EdgeRow n (Vect.index i Configuration.solved.edges))) ->
                   (extra : EdgeState -> Bool) ->
                   (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (Vect.index i config.edges) = True) ->
                   {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge i]} ->
                   {auto 0 before : all (isBeforeEdge i) (take n MoveTable.solvingOrder) = True} ->
                   {auto 0 covers : coversEdges {n} extra table = True} -> SolvesNext n
useEdgeTableWith i table extra holds config wellFormed yes =
  let 0 possible = nextEdgeIsPossible {n} wellFormed yes i before extra (holds wellFormed yes)
      0 found    = useImplied possible (useEdges (\state => not (isPossibleEdge n extra state) || hasEdgeRow table state) covers _)
      (row ** same) = pickRow (.state) (==) (\(a, b), (x, y) => useEqualPair a b x y) (Vect.index i config.edges) table found
      0 arrives : (Vect.index i (turnAll row.moves config).edges = Vect.index i Configuration.solved.edges)
                = trans (turnAllRunsEdge row.moves config i) (trans (cong (run row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addAligned {n, config, moves = row.moves, piece = Edge i} isNext yes row.keeps (rewrite arrives in self _)))
  where
    ||| どのエッジピースの状態 e でも、e == e は True である
    self : (e : EdgeState) -> (e == e) = True
    self (a, b) = pairSelf a b

||| solvingOrder の n + 1 個目が i 番目のコーナーピースのとき、そのピースの表 table から SolvesNext n を作る。
||| extra は取りうる状態を絞る条件で、holds は正しい形のキューブで extra が成り立つことの証明である
useCornerTableWith : {n : Nat} -> (i : Fin 8) -> (table : List (CornerRow n (Vect.index i Configuration.solved.corners))) ->
                     (extra : CornerState -> Bool) ->
                     (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (Vect.index i config.corners) = True) ->
                     {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner i]} ->
                     {auto 0 before : all (isBeforeCorner i) (take n MoveTable.solvingOrder) = True} ->
                     {auto 0 covers : coversCorners {n} extra table = True} -> SolvesNext n
useCornerTableWith i table extra holds config wellFormed yes =
  let 0 possible = nextCornerIsPossible {n} wellFormed yes i before extra (holds wellFormed yes)
      0 found    = useImplied possible (useCorners (\state => not (isPossibleCorner n extra state) || hasCornerRow table state) covers _)
      (row ** same) = pickRow (.state) (==) (\(a, b, c), (x, y, z) => useEqualTriple a b c x y z) (Vect.index i config.corners) table found
      0 arrives : (Vect.index i (turnAll row.moves config).corners = Vect.index i Configuration.solved.corners)
                = trans (turnAllRunsCorner row.moves config i) (trans (cong (run row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addAligned {n, config, moves = row.moves, piece = Corner i} isNext yes row.keeps (rewrite arrives in self _)))
  where
    ||| どのコーナーピースの状態 c でも、c == c は True である
    self : (c : CornerState) -> (c == c) = True
    self (a, b, c) = tripleSelf a b c

||| 取りうる状態を絞らずに、i 番目のエッジピースの表 table から SolvesNext n を作る
useEdgeTable : {n : Nat} -> (i : Fin 12) -> (table : List (EdgeRow n (Vect.index i Configuration.solved.edges))) ->
               {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge i]} ->
               {auto 0 before : all (isBeforeEdge i) (take n MoveTable.solvingOrder) = True} ->
               {auto 0 covers : coversEdges {n} (const True) table = True} -> SolvesNext n
useEdgeTable i table = useEdgeTableWith i table (const True) (\_, _ => Refl)

||| 取りうる状態を絞らずに、i 番目のコーナーピースの表 table から SolvesNext n を作る
useCornerTable : {n : Nat} -> (i : Fin 8) -> (table : List (CornerRow n (Vect.index i Configuration.solved.corners))) ->
                 {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner i]} ->
                 {auto 0 before : all (isBeforeCorner i) (take n MoveTable.solvingOrder) = True} ->
                 {auto 0 covers : coversCorners {n} (const True) table = True} -> SolvesNext n
useCornerTable i table = useCornerTableWith i table (const True) (\_, _ => Refl)

||| solvingOrder の先頭から n 個がそろった正しい形のキューブについて、n + 1 個目もそろえる手を、そのピースの表から求める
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

||| solvingOrder の 20 個のピースがどれもそろっていれば、キューブ全体の状態は完成形である
export
finishAll : {config : Configuration} -> AlignedUpTo 20 config -> config = Configuration.solved
finishAll {config = MkConfiguration edges corners} yes =
  cong2 MkConfiguration
    (leaveNoEdge {config = MkConfiguration edges corners} (take (take 16 MoveTable.solvingOrder) known))
    (trans (leaveOneCorner {config = MkConfiguration edges corners} (take (take 19 MoveTable.solvingOrder) known))
           (cong (\c => replaceAt 7 c Configuration.solved.corners) (lookupAlignedCorner {config = MkConfiguration edges corners} known 7)))
  where
    ||| solvingOrder の先頭から 20 個のピースは、どれもそろっている
    known : All (\piece => isAligned (MkConfiguration edges corners) piece = True) (take 20 MoveTable.solvingOrder)
    known = fromAll _ _ yes
