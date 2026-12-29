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
-- 1. 先頭から何個のピースが aligned か
------------------------------------------------------------

||| config で piece が aligned である
public export
isAligned : Configuration -> Piece -> Bool
isAligned config (Edge edge)     = index (edgeIndex edge) config.edges == index (edgeIndex edge) solved.edges
isAligned config (Corner corner) = index (cornerIndex corner) config.corners == index (cornerIndex corner) solved.corners

||| config で、solvingOrder の先頭から n 個のピースが aligned である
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

||| エッジピース edge が aligned なら、その状態は solved での状態と等しい。isAligned の Bool の結果を等式に直す
useAlignedEdge : {config : Configuration} -> (edge : EdgePiece) -> isAligned config (Edge edge) = True ->
                 index (edgeIndex edge) config.edges = index (edgeIndex edge) Configuration.solved.edges
useAlignedEdge edge yes with (Vect.index (edgeIndex edge) config.edges) | (Vect.index (edgeIndex edge) Configuration.solved.edges)
  _ | (a, b) | (x, y) = useEqualPair a b x y yes

||| コーナーピース corner が aligned なら、その状態は solved での状態と等しい。isAligned の Bool の結果を等式に直す
useAlignedCorner : {config : Configuration} -> (corner : CornerPiece) -> isAligned config (Corner corner) = True ->
                   index (cornerIndex corner) config.corners = index (cornerIndex corner) Configuration.solved.corners
useAlignedCorner corner yes with (Vect.index (cornerIndex corner) config.corners) | (Vect.index (cornerIndex corner) Configuration.solved.corners)
  _ | (a, b, c) | (x, y, z) = useEqualTriple a b c x y z yes

------------------------------------------------------------
-- 2. 表の行の手を回すと、aligned なピースが 1 個増える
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

||| aligned な piece は、keepsAligned moves piece が True なら、moves の手を先頭から順に回したあとも aligned である
stayAligned : {moves : List Move} -> {config : Configuration} -> (piece : Piece) ->
              isAligned config piece = True -> keepsAligned moves piece = True -> isAligned (turnAll moves config) piece = True
stayAligned (Edge edge)     yes keeps = rewrite turnAllRunsEdge moves config (edgeIndex edge)       in rewrite useAlignedEdge {config} edge yes     in keeps
stayAligned (Corner corner) yes keeps = rewrite turnAllRunsCorner moves config (cornerIndex corner) in rewrite useAlignedCorner {config} corner yes in keeps

||| solvingOrder の n + 1 個目を piece とする。moves の手を先頭から順に回しても先頭から n 個が aligned のままで、
||| piece も aligned になるなら、回したあとは先頭から n + 1 個が aligned である
addAligned : {n : Nat} -> {moves : List Move} -> {config : Configuration} -> {piece : Piece} ->
             take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [piece] ->
             AlignedUpTo n config -> all (keepsAligned moves) (take n MoveTable.solvingOrder) = True ->
             isAligned (turnAll moves config) piece = True -> AlignedUpTo (S n) (turnAll moves config)
addAligned next before keeps new =
  replace {p = \pieces => all (isAligned (turnAll moves config)) pieces = True} (sym next)
    (toAll _ _ (stay (take n MoveTable.solvingOrder) (fromAll _ _ before) (fromAll _ _ keeps)))
  where
    ||| pieces のどのピースも aligned で、keepsAligned moves を満たすとする。moves の手を先頭から順に回したあとは、
    ||| pieces の後ろに piece を加えた列のどのピースも aligned である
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

||| piece が aligned のときの場所は、状態が state のエッジピースの場所と違う。piece がコーナーピースなら True
isAwayFromEdge : EdgeState -> Piece -> Bool
isAwayFromEdge state (Edge other) = not (MkEdgePlace (Vect.index (edgeIndex other) Configuration.solved.edges) == MkEdgePlace state)
isAwayFromEdge state (Corner _)   = True

||| piece が aligned のときの場所は、状態が state のコーナーピースの場所と違う。piece がエッジピースなら True
isAwayFromCorner : CornerState -> Piece -> Bool
isAwayFromCorner state (Edge _)       = True
isAwayFromCorner state (Corner other) = not (MkCornerPlace (Vect.index (cornerIndex other) Configuration.solved.corners) == MkCornerPlace state)

||| solvingOrder の先頭から n 個が aligned のとき、次のエッジピースは state の状態を取りうる。
||| state の 2 つの面が同じ辺を共有し、state の場所が aligned な n 個の場所と重ならず、extra state が True であることを言う。
||| extra は、最後のエッジピースで WellFormed の条件を加えるのに使う
isPossibleEdge : Nat -> (extra : EdgeState -> Bool) -> EdgeState -> Bool
isPossibleEdge n extra state = shareEdge state && (all (isAwayFromEdge state) (take n MoveTable.solvingOrder) && extra state)

||| solvingOrder の先頭から n 個が aligned のとき、次のコーナーピースは state の状態を取りうる。
||| state の 3 つの面が同じ頂点を共有して時計回りに並び、state の場所が aligned な n 個の場所と重ならず、
||| extra state が True であることを言う。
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

||| solvingOrder の先頭から n 個が aligned のとき、次のエッジピースが取りうる状態は、どれも table に行がある
coversEdges : {n : Nat} -> {0 goal : EdgeState} -> (extra : EdgeState -> Bool) -> List (EdgeRow n goal) -> Bool
coversEdges extra table = checkEdges (\state => not (isPossibleEdge n extra state) || hasEdgeRow table state)

||| solvingOrder の先頭から n 個が aligned のとき、次のコーナーピースが取りうる状態は、どれも table に行がある
coversCorners : {n : Nat} -> {0 goal : CornerState} -> (extra : CornerState -> Bool) -> List (CornerRow n goal) -> Bool
coversCorners extra table = checkCorners (\state => not (isPossibleCorner n extra state) || hasCornerRow table state)

||| piece が Edge other なら、other の番号は edge の番号より小さい。piece がコーナーピースなら True
isBeforeEdge : EdgePiece -> Piece -> Bool
isBeforeEdge edge (Edge other) = finToNat (edgeIndex other) < finToNat (edgeIndex edge)
isBeforeEdge edge (Corner _)   = True

||| piece が Corner other なら、other の番号は corner の番号より小さい。piece がエッジピースなら True
isBeforeCorner : CornerPiece -> Piece -> Bool
isBeforeCorner corner (Edge _)       = True
isBeforeCorner corner (Corner other) = finToNat (cornerIndex other) < finToNat (cornerIndex corner)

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

||| config が WellFormed で、solvingOrder の先頭から n 個が aligned なら、エッジピース edge は次のエッジピースとして取りうる状態にある。
||| ただし、先頭から n 個にあるエッジピースの番号はどれも edge の番号より小さく、エッジピース edge の今の状態で extra が True とする
nextEdgeIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> AlignedUpTo n config ->
                     (edge : EdgePiece) -> all (isBeforeEdge edge) (take n MoveTable.solvingOrder) = True ->
                     (extra : EdgeState -> Bool) -> extra (Vect.index (edgeIndex edge) config.edges) = True ->
                     isPossibleEdge n extra (Vect.index (edgeIndex edge) config.edges) = True
nextEdgeIsPossible wellFormed yes edge before extra holds =
  joinAnd (lookupShared wellFormed (edgeIndex edge)) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| aligned で isBeforeEdge edge を満たす piece は、エッジピース edge と場所が違う
    away : (piece : Piece) -> isAligned config piece = True -> isBeforeEdge edge piece = True ->
           isAwayFromEdge (Vect.index (edgeIndex edge) config.edges) piece = True
    away (Edge other) yes less = rewrite sym (useAlignedEdge {config} other yes) in cong not (separateEdges wellFormed (edgeIndex other) (edgeIndex edge) less)
    away (Corner _)   _   _    = Refl

||| config が WellFormed で、solvingOrder の先頭から n 個が aligned なら、コーナーピース corner は次のコーナーピースとして取りうる状態にある。
||| ただし、先頭から n 個にあるコーナーピースの番号はどれも corner の番号より小さく、コーナーピース corner の今の状態で extra が True とする
nextCornerIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> AlignedUpTo n config ->
                       (corner : CornerPiece) -> all (isBeforeCorner corner) (take n MoveTable.solvingOrder) = True ->
                       (extra : CornerState -> Bool) -> extra (Vect.index (cornerIndex corner) config.corners) = True ->
                       isPossibleCorner n extra (Vect.index (cornerIndex corner) config.corners) = True
nextCornerIsPossible wellFormed yes corner before extra holds =
  joinAnd (lookupClockwise wellFormed (cornerIndex corner)) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| aligned で isBeforeCorner corner を満たす piece は、コーナーピース corner と場所が違う
    away : (piece : Piece) -> isAligned config piece = True -> isBeforeCorner corner piece = True ->
           isAwayFromCorner (Vect.index (cornerIndex corner) config.corners) piece = True
    away (Edge _)       _   _    = Refl
    away (Corner other) yes less = rewrite sym (useAlignedCorner {config} other yes) in cong not (separateCorners wellFormed (cornerIndex other) (cornerIndex corner) less)

------------------------------------------------------------
-- 4. 最後の数個では、WellFormed の残りの条件で状態を除く
------------------------------------------------------------

||| pieces のどのピースも aligned なら、pieces に含まれるエッジピース edge の状態は、solved での状態と等しい
lookupAlignedEdge : {config : Configuration} -> {0 pieces : List Piece} -> All (\piece => isAligned config piece = True) pieces ->
                    (edge : EdgePiece) -> {auto at : Elem (Edge edge) pieces} -> index (edgeIndex edge) config.edges = index (edgeIndex edge) Configuration.solved.edges
lookupAlignedEdge known edge = useAlignedEdge {config} edge (indexAll at known)

||| pieces のどのピースも aligned なら、pieces に含まれるコーナーピース corner の状態は、solved での状態と等しい
lookupAlignedCorner : {config : Configuration} -> {0 pieces : List Piece} -> All (\piece => isAligned config piece = True) pieces ->
                      (corner : CornerPiece) -> {auto at : Elem (Corner corner) pieces} -> index (cornerIndex corner) config.corners = index (cornerIndex corner) Configuration.solved.corners
lookupAlignedCorner known corner = useAlignedCorner {config} corner (indexAll at known)

||| solvingOrder の先頭から 15 個が aligned なら、config.edges は、solved.edges の UL だけを今の状態に置き換えた列と等しい
leaveOneEdge : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 15 MoveTable.solvingOrder) ->
               config.edges = replaceAt (edgeIndex UL) (Vect.index (edgeIndex UL) config.edges) Configuration.solved.edges
leaveOneEdge known = vectorExtensionality _ _ same
  where
    ||| config.edges の i 番目は、solved.edges の UL だけを今の状態に置き換えた列の i 番目と等しい
    same : (i : Fin 12) -> Vect.index i config.edges = Vect.index i (replaceAt (edgeIndex UL) (Vect.index (edgeIndex UL) config.edges) Configuration.solved.edges)
    same 0  = lookupAlignedEdge known DF
    same 1  = lookupAlignedEdge known DR
    same 2  = lookupAlignedEdge known DB
    same 3  = lookupAlignedEdge known DL
    same 4  = lookupAlignedEdge known FR
    same 5  = lookupAlignedEdge known BR
    same 6  = lookupAlignedEdge known BL
    same 7  = lookupAlignedEdge known FL
    same 8  = lookupAlignedEdge known UF
    same 9  = lookupAlignedEdge known UR
    same 10 = lookupAlignedEdge known UB
    same 11 = Refl

||| solvingOrder の先頭から 16 個が aligned なら、config.edges は solved.edges と等しい
leaveNoEdge : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 16 MoveTable.solvingOrder) ->
              config.edges = Configuration.solved.edges
leaveNoEdge known =
  trans (leaveOneEdge {config} (take (take 15 MoveTable.solvingOrder) known))
        (cong (\e => replaceAt (edgeIndex UL) e Configuration.solved.edges) (lookupAlignedEdge {config} known UL))

||| solvingOrder の先頭から 18 個が aligned なら、config.corners は、solved.corners の ULB と UFL だけを今の状態に置き換えた列と等しい
leaveTwoCorners : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 18 MoveTable.solvingOrder) ->
                  config.corners = replaceAt (cornerIndex ULB) (Vect.index (cornerIndex ULB) config.corners) (replaceAt (cornerIndex UFL) (Vect.index (cornerIndex UFL) config.corners) Configuration.solved.corners)
leaveTwoCorners known = vectorExtensionality _ _ same
  where
    ||| config.corners の i 番目は、solved.corners の ULB と UFL だけを今の状態に置き換えた列の i 番目と等しい
    same : (i : Fin 8) -> Vect.index i config.corners
             = Vect.index i (replaceAt (cornerIndex ULB) (Vect.index (cornerIndex ULB) config.corners) (replaceAt (cornerIndex UFL) (Vect.index (cornerIndex UFL) config.corners) Configuration.solved.corners))
    same 0 = lookupAlignedCorner known DFR
    same 1 = lookupAlignedCorner known DRB
    same 2 = lookupAlignedCorner known DBL
    same 3 = lookupAlignedCorner known DLF
    same 4 = lookupAlignedCorner known URF
    same 5 = lookupAlignedCorner known UBR
    same 6 = Refl
    same 7 = Refl

||| solvingOrder の先頭から 19 個が aligned なら、config.corners は、solved.corners の UFL だけを今の状態に置き換えた列と等しい
leaveOneCorner : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 19 MoveTable.solvingOrder) ->
                 config.corners = replaceAt (cornerIndex UFL) (Vect.index (cornerIndex UFL) config.corners) Configuration.solved.corners
leaveOneCorner known =
  trans (leaveTwoCorners {config} (take (take 18 MoveTable.solvingOrder) known))
        (cong (\c => replaceAt (cornerIndex ULB) c (replaceAt (cornerIndex UFL) (Vect.index (cornerIndex UFL) config.corners) Configuration.solved.corners))
              (lookupAlignedCorner {config} known ULB))

||| solved のエッジピース UL だけを state にしたキューブは、エッジピースのシール 2 枚の位置の交換を偶数回して solved に戻せる。
||| エッジピース UL の表で、取りうる状態を絞る条件である
requireEvenEdge : EdgeState -> Bool
requireEvenEdge state =
  not (needsOddEdgeSwaps (MkConfiguration (replaceAt (edgeIndex UL) state Configuration.solved.edges) Configuration.solved.corners))

||| config が WellFormed で、solvingOrder の先頭から 15 個が aligned なら、エッジピース UL の状態は requireEvenEdge を満たす
rejectFlip : {config : Configuration} -> WellFormed config -> AlignedUpTo 15 config -> requireEvenEdge (Vect.index (edgeIndex UL) config.edges) = True
rejectFlip wellFormed yes = cong not (trans
  (cong (\edges => needsOddEdgeSwaps (MkConfiguration edges Configuration.solved.corners)) (sym (leaveOneEdge {config} (fromAll _ _ yes))))
  wellFormed.evenEdgeSwaps)

||| コーナーピース ULB の状態が state のとき、コーナーピース UFL は last の状態を取りうる。
||| last の 3 つの面が同じ頂点を共有して時計回りに並び、last の場所が solvingOrder の先頭から 18 個の場所とも state の場所とも
||| 重ならず、solved の ULB を state、UFL を last にしたキューブを、ピースの交換を偶数回して solved に戻せることを言う
allowsLast : (state, last : CornerState) -> Bool
allowsLast state last =
  isPossibleCorner 18 (const True) last
    && (not (MkCornerPlace state == MkCornerPlace last)
    && not (needsOddPieceSwaps (MkConfiguration Configuration.solved.edges (replaceAt (cornerIndex ULB) state (replaceAt (cornerIndex UFL) last Configuration.solved.corners)))))

||| コーナーピース ULB の状態が state のとき、コーナーピース UFL が取りうる状態が 1 つ以上ある。
||| コーナーピース ULB の表で、取りうる状態を絞る条件である
leaveCorner : CornerState -> Bool
leaveCorner state = not (checkCorners (\last => not (allowsLast state last)))

||| config が WellFormed で、solvingOrder の先頭から 18 個が aligned なら、コーナーピース ULB の状態は leaveCorner を満たす
rejectSwap : {config : Configuration} -> WellFormed config -> AlignedUpTo 18 config -> leaveCorner (Vect.index (cornerIndex ULB) config.corners) = True
rejectSwap wellFormed yes = go (Vect.index (cornerIndex ULB) config.corners) (Vect.index (cornerIndex UFL) config.corners)
    (joinAnd (nextCornerIsPossible {n = 18} wellFormed yes UFL Refl (const True) Refl)
    (joinAnd (cong not (separateCorners wellFormed (cornerIndex ULB) (cornerIndex UFL) Refl)) (cong not even)))
  where
    ||| solvingOrder の先頭から 18 個のピースは、どれも aligned である
    known : All (\piece => isAligned config piece = True) (take 18 MoveTable.solvingOrder)
    known = fromAll _ _ yes
    ||| solved のコーナーピース ULB と UFL だけを今の状態にしたキューブは、ピースの交換を偶数回して solved に戻せる
    even : needsOddPieceSwaps (MkConfiguration Configuration.solved.edges
             (replaceAt (cornerIndex ULB) (Vect.index (cornerIndex ULB) config.corners) (replaceAt (cornerIndex UFL) (Vect.index (cornerIndex UFL) config.corners) Configuration.solved.corners))) = False
    even = trans
      (cong2 (\edges, corners => needsOddPieceSwaps (MkConfiguration edges corners))
             (sym (leaveNoEdge {config} (take (take 16 MoveTable.solvingOrder) known))) (sym (leaveTwoCorners {config} known)))
      wellFormed.evenPieceSwaps
    ||| コーナーピース ULB の状態が state のとき、コーナーピース UFL が last の状態を取りうるなら、leaveCorner state は True である
    go : (state, last : CornerState) -> allowsLast state last = True -> leaveCorner state = True
    go state last allowed with (checkCorners (\other => not (allowsLast state other))) proof none
      _ | False = Refl
      _ | True  = absurd (trans (sym (cong not allowed)) (useCorners (\other => not (allowsLast state other)) none last))

||| solved のコーナーピース UFL だけを state にしたキューブでは、ひねりの数の合計が 3 の倍数である。
||| コーナーピース UFL の表で、取りうる状態を絞る条件である
requireNoTwist : CornerState -> Bool
requireNoTwist state = sumTwists (MkConfiguration Configuration.solved.edges (replaceAt (cornerIndex UFL) state Configuration.solved.corners)) == 0

||| config が WellFormed で、solvingOrder の先頭から 19 個が aligned なら、コーナーピース UFL の状態は requireNoTwist を満たす
rejectTwist : {config : Configuration} -> WellFormed config -> AlignedUpTo 19 config -> requireNoTwist (Vect.index (cornerIndex UFL) config.corners) = True
rejectTwist wellFormed yes = cong (== 0) (trans
  (cong (\corners => sumTwists (MkConfiguration Configuration.solved.edges corners)) (sym (leaveOneCorner {config} (fromAll _ _ yes))))
  wellFormed.twistsDivisible)

------------------------------------------------------------
-- 5. 次の 1 個を aligned にする
------------------------------------------------------------

||| WellFormed で、solvingOrder の先頭から n 個が aligned のどのキューブにも、先頭から n + 1 個を aligned にする手の列がある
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

||| solvingOrder の n + 1 個目がエッジピース edge のとき、そのピースの表 table から SolvesNext n を作る。
||| extra は取りうる状態を絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| エッジピース edge の今の状態で extra が True であることの証明である
useEdgeTableWith : {n : Nat} -> (edge : EdgePiece) -> (table : List (EdgeRow n (Vect.index (edgeIndex edge) Configuration.solved.edges))) ->
                   (extra : EdgeState -> Bool) ->
                   (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (Vect.index (edgeIndex edge) config.edges) = True) ->
                   {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge edge]} ->
                   {auto 0 before : all (isBeforeEdge edge) (take n MoveTable.solvingOrder) = True} ->
                   {auto 0 covers : coversEdges {n} extra table = True} -> SolvesNext n
useEdgeTableWith edge table extra holds config wellFormed yes =
  let 0 possible = nextEdgeIsPossible {n} wellFormed yes edge before extra (holds wellFormed yes)
      0 found    = useImplied possible (useEdges (\state => not (isPossibleEdge n extra state) || hasEdgeRow table state) covers _)
      (row ** same) = pickRow (.state) (==) (\(a, b), (x, y) => useEqualPair a b x y) (Vect.index (edgeIndex edge) config.edges) table found
      0 arrives : (Vect.index (edgeIndex edge) (turnAll row.moves config).edges = Vect.index (edgeIndex edge) Configuration.solved.edges)
                = trans (turnAllRunsEdge row.moves config (edgeIndex edge)) (trans (cong (run row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addAligned {n, config, moves = row.moves, piece = Edge edge} isNext yes row.keeps (rewrite arrives in self _)))
  where
    ||| どのエッジピースの状態 e でも、e == e は True である
    self : (e : EdgeState) -> (e == e) = True
    self (a, b) = pairSelf a b

||| solvingOrder の n + 1 個目がコーナーピース corner のとき、そのピースの表 table から SolvesNext n を作る。
||| extra は取りうる状態を絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| コーナーピース corner の今の状態で extra が True であることの証明である
useCornerTableWith : {n : Nat} -> (corner : CornerPiece) -> (table : List (CornerRow n (Vect.index (cornerIndex corner) Configuration.solved.corners))) ->
                     (extra : CornerState -> Bool) ->
                     (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (Vect.index (cornerIndex corner) config.corners) = True) ->
                     {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner corner]} ->
                     {auto 0 before : all (isBeforeCorner corner) (take n MoveTable.solvingOrder) = True} ->
                     {auto 0 covers : coversCorners {n} extra table = True} -> SolvesNext n
useCornerTableWith corner table extra holds config wellFormed yes =
  let 0 possible = nextCornerIsPossible {n} wellFormed yes corner before extra (holds wellFormed yes)
      0 found    = useImplied possible (useCorners (\state => not (isPossibleCorner n extra state) || hasCornerRow table state) covers _)
      (row ** same) = pickRow (.state) (==) (\(a, b, c), (x, y, z) => useEqualTriple a b c x y z) (Vect.index (cornerIndex corner) config.corners) table found
      0 arrives : (Vect.index (cornerIndex corner) (turnAll row.moves config).corners = Vect.index (cornerIndex corner) Configuration.solved.corners)
                = trans (turnAllRunsCorner row.moves config (cornerIndex corner)) (trans (cong (run row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addAligned {n, config, moves = row.moves, piece = Corner corner} isNext yes row.keeps (rewrite arrives in self _)))
  where
    ||| どのコーナーピースの状態 c でも、c == c は True である
    self : (c : CornerState) -> (c == c) = True
    self (a, b, c) = tripleSelf a b c

||| 取りうる状態を絞らずに、エッジピース edge の表 table から SolvesNext n を作る
useEdgeTable : {n : Nat} -> (edge : EdgePiece) -> (table : List (EdgeRow n (Vect.index (edgeIndex edge) Configuration.solved.edges))) ->
               {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge edge]} ->
               {auto 0 before : all (isBeforeEdge edge) (take n MoveTable.solvingOrder) = True} ->
               {auto 0 covers : coversEdges {n} (const True) table = True} -> SolvesNext n
useEdgeTable edge table = useEdgeTableWith edge table (const True) (\_, _ => Refl)

||| 取りうる状態を絞らずに、コーナーピース corner の表 table から SolvesNext n を作る
useCornerTable : {n : Nat} -> (corner : CornerPiece) -> (table : List (CornerRow n (Vect.index (cornerIndex corner) Configuration.solved.corners))) ->
                 {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner corner]} ->
                 {auto 0 before : all (isBeforeCorner corner) (take n MoveTable.solvingOrder) = True} ->
                 {auto 0 covers : coversCorners {n} (const True) table = True} -> SolvesNext n
useCornerTable corner table = useCornerTableWith corner table (const True) (\_, _ => Refl)

||| WellFormed で、solvingOrder の先頭から n 個が aligned のキューブについて、n + 1 個目も aligned にする手の列を、そのピースの表から求める
export
solveNext : (n : Fin 20) -> SolvesNext (finToNat n)
solveNext 0  = useEdgeTable DF downFrontEdge
solveNext 1  = useEdgeTable DR downRightEdge
solveNext 2  = useEdgeTable DB downBackEdge
solveNext 3  = useEdgeTable DL downLeftEdge
solveNext 4  = useCornerTable DFR downFrontRightCorner
solveNext 5  = useCornerTable DRB downRightBackCorner
solveNext 6  = useCornerTable DBL downBackLeftCorner
solveNext 7  = useCornerTable DLF downLeftFrontCorner
solveNext 8  = useEdgeTable FR frontRightEdge
solveNext 9  = useEdgeTable BR backRightEdge
solveNext 10 = useEdgeTable BL backLeftEdge
solveNext 11 = useEdgeTable FL frontLeftEdge
solveNext 12 = useEdgeTable UF upFrontEdge
solveNext 13 = useEdgeTable UR upRightEdge
solveNext 14 = useEdgeTable UB upBackEdge
solveNext 15 = useEdgeTableWith UL upLeftEdge requireEvenEdge rejectFlip
solveNext 16 = useCornerTable URF upRightFrontCorner
solveNext 17 = useCornerTable UBR upBackRightCorner
solveNext 18 = useCornerTableWith ULB upLeftBackCorner leaveCorner rejectSwap
solveNext 19 = useCornerTableWith UFL upFrontLeftCorner requireNoTwist rejectTwist

||| solvingOrder の 20 個のピースがどれも aligned なら、キューブ全体の状態は solved である
export
finishAll : {config : Configuration} -> AlignedUpTo 20 config -> config = Configuration.solved
finishAll {config = MkConfiguration edges corners} yes =
  cong2 MkConfiguration
    (leaveNoEdge {config = MkConfiguration edges corners} (take (take 16 MoveTable.solvingOrder) known))
    (trans (leaveOneCorner {config = MkConfiguration edges corners} (take (take 19 MoveTable.solvingOrder) known))
           (cong (\c => replaceAt (cornerIndex UFL) c Configuration.solved.corners) (lookupAlignedCorner {config = MkConfiguration edges corners} known UFL)))
  where
    ||| solvingOrder の先頭から 20 個のピースは、どれも aligned である
    known : All (\piece => isAligned (MkConfiguration edges corners) piece = True) (take 20 MoveTable.solvingOrder)
    known = fromAll _ _ yes
