module Progress

import public Configuration
import public MoveTable
import Preservation
import Data.Bool.Xor
import Data.List
import Data.List.Elem
import Data.List.Quantifiers

%default total

------------------------------------------------------------
-- 1. 先頭から何個のピースが aligned か
------------------------------------------------------------

||| config で piece が aligned である
public export
isAligned : Configuration -> TablePiece -> Bool
isAligned config (Edge edge)     = isSameFacing {piece = EdgePiece} (facingOf edge config) (facingOf edge solved)
isAligned config (Corner corner) = isSameFacing {piece = CornerPiece} (facingOf corner config) (facingOf corner solved)

||| config で、solvingOrder の先頭から n 個のピースが aligned である
public export
AlignedUpTo : Nat -> Configuration -> Type
AlignedUpTo n config = all (isAligned config) (take n MoveTable.solvingOrder) = True

------------------------------------------------------------
-- 2. 表の行の回転を行うと、aligned なピースが 1 個増える
------------------------------------------------------------

||| 回転の列を先頭から順に行ったあとのピースの Facing は、そのピースだけを run で動かした Facing と等しい
turnAllRuns : Piece piece => (moves : List Move) -> (config : Configuration) -> (one : piece) ->
              facingOf {piece} one (turnAll moves config) = run {piece} moves (facingOf {piece} one config)
turnAllRuns []              config one = Refl
turnAllRuns (move :: moves) config one =
  trans (turnAllRuns {piece} moves (turn move config) one) (cong (run {piece} moves) (go _ _ config))
  where
    ||| 面を反時計回りに 90 度回すことを n 回繰り返したあとのピースの Facing は、quarterTurn を n 回繰り返した Facing と等しい
    go : (n : Nat) -> (face : Face) -> (config : Configuration) ->
         facingOf {piece} one (repeatTurn n (turnFace face) config) = repeatTurn n (quarterTurn {piece} face) (facingOf {piece} one config)
    go Z     face config = Refl
    go (S n) face config = trans (go n face (turnFace face config)) (cong (repeatTurn n (quarterTurn {piece} face)) (facingAfterTurn {piece} face one config))

||| aligned な piece は、keepsAligned moves piece が True なら、moves の回転を先頭から順に行ったあとも aligned である
stayAligned : {moves : List Move} -> {config : Configuration} -> (piece : TablePiece) ->
              isAligned config piece = True -> keepsAligned moves piece = True -> isAligned (turnAll moves config) piece = True
stayAligned (Edge edge)     yes keeps = rewrite turnAllRuns {piece = EdgePiece} moves config edge     in rewrite useSameFacing {piece = EdgePiece} (facingOf edge config) (facingOf edge Configuration.solved) yes         in keeps
stayAligned (Corner corner) yes keeps = rewrite turnAllRuns {piece = CornerPiece} moves config corner in rewrite useSameFacing {piece = CornerPiece} (facingOf corner config) (facingOf corner Configuration.solved) yes in keeps

||| solvingOrder の n + 1 個目を piece とする。moves の回転を先頭から順に行っても先頭から n 個が aligned のままで、
||| piece も aligned になるなら、回したあとは先頭から n + 1 個が aligned である
addAligned : {n : Nat} -> {moves : List Move} -> {config : Configuration} -> {piece : TablePiece} ->
             take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [piece] ->
             AlignedUpTo n config -> all (keepsAligned moves) (take n MoveTable.solvingOrder) = True ->
             isAligned (turnAll moves config) piece = True -> AlignedUpTo (S n) (turnAll moves config)
addAligned next before keeps new =
  replace {p = \pieces => all (isAligned (turnAll moves config)) pieces = True} (sym next)
    (allBack _ _ (stay (take n MoveTable.solvingOrder) (useAll _ _ before) (useAll _ _ keeps)))
  where
    ||| pieces のどのピースも aligned で、keepsAligned moves を満たすとする。moves の回転を先頭から順に行ったあとは、
    ||| pieces の後ろに piece を加えた列のどのピースも aligned である
    stay : (pieces : List TablePiece) -> All (\p => isAligned config p = True) pieces -> All (\p => keepsAligned moves p = True) pieces ->
           All (\p => isAligned (turnAll moves config) p = True) (pieces ++ [piece])
    stay []        []           []            = [new]
    stay (p :: ps) (yes :: more) (kept :: rest) = stayAligned {moves, config} p yes kept :: stay ps more rest

------------------------------------------------------------
-- 3. 次のピースが取りうる Facing は、すべて表に載っている
------------------------------------------------------------

||| Facing が facing の行が table にある
hasEdgeRow : {0 n : Nat} -> {0 goal : EdgeFacing} -> List (EdgeRow n goal) -> EdgeFacing -> Bool
hasEdgeRow table facing = any (\row => row.facing == facing) table

||| Facing が facing の行が table にある
hasCornerRow : {0 n : Nat} -> {0 goal : CornerFacing} -> List (CornerRow n goal) -> CornerFacing -> Bool
hasCornerRow table facing = any (\row => row.facing == facing) table

||| piece が aligned のときの位置は、Facing が facing のエッジピースの位置と違う。piece がコーナーピースなら True
isAwayFromEdge : EdgeFacing -> TablePiece -> Bool
isAwayFromEdge facing (Edge other) = not (isSamePosition {piece = EdgePiece} (facingOf other Configuration.solved) facing)
isAwayFromEdge facing (Corner _)   = True

||| piece が aligned のときの位置は、Facing が facing のコーナーピースの位置と違う。piece がエッジピースなら True
isAwayFromCorner : CornerFacing -> TablePiece -> Bool
isAwayFromCorner facing (Edge _)       = True
isAwayFromCorner facing (Corner other) = not (isSamePosition {piece = CornerPiece} (facingOf other Configuration.solved) facing)

||| solvingOrder の先頭から n 個が aligned のとき、次のエッジピースは Facing として facing を取りうる。
||| facing でピースがルービックキューブにはまり、facing の位置が aligned な n 個の位置と重ならず、extra facing が True であることを言う。
||| extra は、最後のエッジピースで WellFormed の条件を加えるのに使う
isPossibleEdge : Nat -> (extra : EdgeFacing -> Bool) -> EdgeFacing -> Bool
isPossibleEdge n extra facing = isPlaceable {piece = EdgePiece} facing && (all (isAwayFromEdge facing) (take n MoveTable.solvingOrder) && extra facing)

||| solvingOrder の先頭から n 個が aligned のとき、次のコーナーピースは Facing として facing を取りうる。
||| facing でピースがルービックキューブにはまり、facing の位置が aligned な n 個の位置と重ならず、
||| extra facing が True であることを言う。
||| extra は、最後の 2 個のコーナーピースで WellFormed の条件を加えるのに使う
isPossibleCorner : Nat -> (extra : CornerFacing -> Bool) -> CornerFacing -> Bool
isPossibleCorner n extra facing = isPlaceable {piece = CornerPiece} facing && (all (isAwayFromCorner facing) (take n MoveTable.solvingOrder) && extra facing)

||| solvingOrder の先頭から n 個が aligned のとき、次のエッジピースが取りうる Facing は、どれも table に行がある
coversEdges : {n : Nat} -> {0 goal : EdgeFacing} -> (extra : EdgeFacing -> Bool) -> List (EdgeRow n goal) -> Bool
coversEdges extra table = holdsOnAllFacings {piece = EdgePiece} (\facing => not (isPossibleEdge n extra facing) || hasEdgeRow table facing)

||| solvingOrder の先頭から n 個が aligned のとき、次のコーナーピースが取りうる Facing は、どれも table に行がある
coversCorners : {n : Nat} -> {0 goal : CornerFacing} -> (extra : CornerFacing -> Bool) -> List (CornerRow n goal) -> Bool
coversCorners extra table = holdsOnAllFacings {piece = CornerPiece} (\facing => not (isPossibleCorner n extra facing) || hasCornerRow table facing)

||| piece が Edge other なら、allPieces で other は edge より前にある。piece がコーナーピースなら True
isBeforeEdge : EdgePiece -> TablePiece -> Bool
isBeforeEdge edge (Edge other) = isBefore other edge
isBeforeEdge edge (Corner _)   = True

||| piece が Corner other なら、allPieces で other は corner より前にある。piece がエッジピースなら True
isBeforeCorner : CornerPiece -> TablePiece -> Bool
isBeforeCorner corner (Edge _)       = True
isBeforeCorner corner (Corner other) = isBefore other corner

||| p と q がどちらも True なら、p && q も True である
joinAnd : {p, q : Bool} -> p = True -> q = True -> (p && q) = True
joinAnd Refl Refl = Refl

||| どの x でも、p x と q x が True なら r x も True だとする。このとき、all p xs と all q xs が True なら、all r xs も True である
combineAll : {0 a : Type} -> {p, q, r : a -> Bool} -> ((x : a) -> p x = True -> q x = True -> r x = True) ->
             (xs : List a) -> all p xs = True -> all q xs = True -> all r xs = True
combineAll combine xs ps qs = allBack r xs (go xs (useAll p xs ps) (useAll q xs qs))
  where
    ||| ys のどの要素 y でも p y と q y が True なら、ys のどの要素 y でも r y は True である
    go : (ys : List a) -> All (\y => p y = True) ys -> All (\y => q y = True) ys -> All (\y => r y = True) ys
    go []        []        []        = []
    go (y :: ys) (py :: ps) (qy :: qs) = combine y py qy :: go ys ps qs

||| config が WellFormed で、solvingOrder の先頭から n 個が aligned なら、エッジピース edge は次のエッジピースとして取りうる Facing をもつ。
||| ただし、先頭から n 個にあるエッジピースはどれも edge より前に並び、エッジピース edge の今の Facing で extra が True とする
nextEdgeIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> AlignedUpTo n config ->
                     (edge : EdgePiece) -> all (isBeforeEdge edge) (take n MoveTable.solvingOrder) = True ->
                     (extra : EdgeFacing -> Bool) -> extra (facingOf edge config) = True ->
                     isPossibleEdge n extra (facingOf edge config) = True
nextEdgeIsPossible wellFormed yes edge before extra holds =
  joinAnd (lookupPlaceable {piece = EdgePiece} wellFormed.edgesFit edge) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| aligned で isBeforeEdge edge を満たす piece は、エッジピース edge と位置が違う
    away : (piece : TablePiece) -> isAligned config piece = True -> isBeforeEdge edge piece = True ->
           isAwayFromEdge (facingOf edge config) piece = True
    away (Edge other) yes less = rewrite sym (useSameFacing {piece = EdgePiece} (facingOf other config) (facingOf other Configuration.solved) yes) in cong not (separatePieces {piece = EdgePiece} wellFormed.noDuplicateEdges other edge less)
    away (Corner _)   _   _    = Refl

||| config が WellFormed で、solvingOrder の先頭から n 個が aligned なら、コーナーピース corner は次のコーナーピースとして取りうる Facing をもつ。
||| ただし、先頭から n 個にあるコーナーピースはどれも corner より前に並び、コーナーピース corner の今の Facing で extra が True とする
nextCornerIsPossible : {n : Nat} -> {config : Configuration} -> WellFormed config -> AlignedUpTo n config ->
                       (corner : CornerPiece) -> all (isBeforeCorner corner) (take n MoveTable.solvingOrder) = True ->
                       (extra : CornerFacing -> Bool) -> extra (facingOf corner config) = True ->
                       isPossibleCorner n extra (facingOf corner config) = True
nextCornerIsPossible wellFormed yes corner before extra holds =
  joinAnd (lookupPlaceable {piece = CornerPiece} wellFormed.cornersFit corner) (joinAnd (combineAll away (take n MoveTable.solvingOrder) yes before) holds)
  where
    ||| aligned で isBeforeCorner corner を満たす piece は、コーナーピース corner と位置が違う
    away : (piece : TablePiece) -> isAligned config piece = True -> isBeforeCorner corner piece = True ->
           isAwayFromCorner (facingOf corner config) piece = True
    away (Edge _)       _   _    = Refl
    away (Corner other) yes less = rewrite sym (useSameFacing {piece = CornerPiece} (facingOf other config) (facingOf other Configuration.solved) yes) in cong not (separatePieces {piece = CornerPiece} wellFormed.noDuplicateCorners other corner less)

------------------------------------------------------------
-- 4. 最後の数個では、WellFormed の残りの条件で Facing を除く
------------------------------------------------------------

||| pieces のどのピースも aligned なら、pieces に含まれるエッジピース edge の Facing は、solved での Facing と等しい
lookupAlignedEdge : {config : Configuration} -> {0 pieces : List TablePiece} -> All (\piece => isAligned config piece = True) pieces ->
                    (edge : EdgePiece) -> {auto at : Elem (Edge edge) pieces} -> facingOf edge config = facingOf edge Configuration.solved
lookupAlignedEdge known edge = useSameFacing {piece = EdgePiece} (facingOf edge config) (facingOf edge Configuration.solved) (indexAll at known)

||| pieces のどのピースも aligned なら、pieces に含まれるコーナーピース corner の Facing は、solved での Facing と等しい
lookupAlignedCorner : {config : Configuration} -> {0 pieces : List TablePiece} -> All (\piece => isAligned config piece = True) pieces ->
                      (corner : CornerPiece) -> {auto at : Elem (Corner corner) pieces} -> facingOf corner config = facingOf corner Configuration.solved
lookupAlignedCorner known corner = useSameFacing {piece = CornerPiece} (facingOf corner config) (facingOf corner Configuration.solved) (indexAll at known)

||| ones のどのピースの Facing も solved と同じなら、ones の Facing を並べたリストも solved と同じである
sameFacings : Piece piece => {config : Configuration} -> {ones : List piece} ->
              All (\one => facingOf {piece} one config = facingOf {piece} one Configuration.solved) ones ->
              map (\one => facingOf {piece} one config) ones = map (\one => facingOf {piece} one Configuration.solved) ones
sameFacings {ones = []}     []             = Refl
sameFacings {ones = _ :: _} (same :: rest) = cong2 (::) same (sameFacings {piece} rest)

||| UL のほかのエッジピースがどれも aligned で、UL の Facing が指定したものであるときの、エッジピースの Facing のリスト
edgesWithLast : EdgeFacing -> List EdgeFacing
edgesWithLast last = map (\edge => facingOf edge Configuration.solved) [DF, DR, DB, DL, FR, BR, BL, FL, UF, UR, UB] ++ [last]

||| solvingOrder の先頭から 15 個が aligned なら、エッジピースの Facing は、UL を除いて solved と同じである
leaveOneEdge : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 15 MoveTable.solvingOrder) ->
               facings {piece = EdgePiece} config = edgesWithLast (facingOf UL config)
leaveOneEdge known = cong (++ [facingOf UL config]) (sameFacings {piece = EdgePiece, config, ones = [DF, DR, DB, DL, FR, BR, BL, FL, UF, UR, UB]}
  [ lookupAlignedEdge known DF, lookupAlignedEdge known DR, lookupAlignedEdge known DB, lookupAlignedEdge known DL
  , lookupAlignedEdge known FR, lookupAlignedEdge known BR, lookupAlignedEdge known BL, lookupAlignedEdge known FL
  , lookupAlignedEdge known UF, lookupAlignedEdge known UR, lookupAlignedEdge known UB
  ])

||| solvingOrder の先頭から 16 個が aligned なら、エッジピースの Facing は、どれも solved と同じである
leaveNoEdge : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 16 MoveTable.solvingOrder) ->
              facings {piece = EdgePiece} config = facings {piece = EdgePiece} Configuration.solved
leaveNoEdge known = trans (leaveOneEdge {config} (take (take 15 MoveTable.solvingOrder) known)) (cong edgesWithLast (lookupAlignedEdge {config} known UL))

||| ULB と UFL のほかのコーナーピースがどれも aligned で、ULB と UFL の Facing が指定したものであるときの、コーナーピースの Facing のリスト
cornersWithLast : (ulb, ufl : CornerFacing) -> List CornerFacing
cornersWithLast ulb ufl = map (\corner => facingOf corner Configuration.solved) [DFR, DRB, DBL, DLF, URF, UBR] ++ [ulb, ufl]

||| solvingOrder の先頭から 18 個が aligned なら、コーナーピースの Facing は、ULB と UFL を除いて solved と同じである
leaveTwoCorners : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 18 MoveTable.solvingOrder) ->
                  facings {piece = CornerPiece} config = cornersWithLast (facingOf ULB config) (facingOf UFL config)
leaveTwoCorners known = cong (++ [facingOf ULB config, facingOf UFL config]) (sameFacings {piece = CornerPiece, config, ones = [DFR, DRB, DBL, DLF, URF, UBR]}
  [ lookupAlignedCorner known DFR, lookupAlignedCorner known DRB, lookupAlignedCorner known DBL
  , lookupAlignedCorner known DLF, lookupAlignedCorner known URF, lookupAlignedCorner known UBR
  ])

||| solvingOrder の先頭から 19 個が aligned なら、コーナーピースの Facing は、UFL を除いて solved と同じである
leaveOneCorner : {config : Configuration} -> All (\piece => isAligned config piece = True) (take 19 MoveTable.solvingOrder) ->
                 facings {piece = CornerPiece} config = cornersWithLast (facingOf ULB Configuration.solved) (facingOf UFL config)
leaveOneCorner known =
  trans (leaveTwoCorners {config} (take (take 18 MoveTable.solvingOrder) known))
        (cong (\ulb => cornersWithLast ulb (facingOf UFL config)) (lookupAlignedCorner {config} known ULB))

||| ほかのエッジピースがどれも aligned のとき、UL の Facing が指定したものなら、エッジピースのシール 2 枚の位置の交換を
||| 偶数回行って solved に戻せる。エッジピース UL の表で、取りうる Facing を絞る条件である
requireEvenEdge : EdgeFacing -> Bool
requireEvenEdge ul = not (needsOddSwaps (numberStickers (edgesWithLast ul)))

||| config が WellFormed で、solvingOrder の先頭から 15 個が aligned なら、エッジピース UL の Facing は requireEvenEdge を満たす
rejectFlip : {config : Configuration} -> WellFormed config -> AlignedUpTo 15 config -> requireEvenEdge (facingOf UL config) = True
rejectFlip wellFormed yes = cong not (trans (cong (needsOddSwaps . numberStickers) (sym (leaveOneEdge {config} (useAll _ _ yes)))) wellFormed.evenEdgeSwaps)

||| コーナーピース ULB の Facing が ulb のとき、コーナーピース UFL は ufl の Facing を取りうる。
||| ufl で UFL がルービックキューブにはまり、solvingOrder の先頭から 18 個の位置とも ULB の位置とも重ならず、
||| ピースの交換を偶数回行って solved に戻せることを言う
allowsLast : (ulb, ufl : CornerFacing) -> Bool
allowsLast ulb ufl =
  isPossibleCorner 18 (const True) ufl
    && (not (isSamePosition {piece = CornerPiece} ulb ufl)
    && not (needsOddSwaps (numberPieces {piece = CornerPiece} (cornersWithLast ulb ufl))))

||| コーナーピース ULB の Facing が指定したもののとき、コーナーピース UFL が取りうる Facing が 1 つ以上ある。
||| コーナーピース ULB の表で、取りうる Facing を絞る条件である
leaveCorner : CornerFacing -> Bool
leaveCorner ulb = not (holdsOnAllFacings {piece = CornerPiece} (\ufl => not (allowsLast ulb ufl)))

||| p が False で、xor p q も False なら、q は False である
cancelEven : {p, q : Bool} -> p = False -> xor p q = False -> q = False
cancelEven Refl even = trans (sym (xorFalseNeutral q)) even

||| config が WellFormed で、solvingOrder の先頭から 18 個が aligned なら、コーナーピース ULB の Facing は leaveCorner を満たす
rejectSwap : {config : Configuration} -> WellFormed config -> AlignedUpTo 18 config -> leaveCorner (facingOf ULB config) = True
rejectSwap wellFormed yes = go (facingOf ULB config) (facingOf UFL config)
    (joinAnd (nextCornerIsPossible {n = 18} wellFormed yes UFL Refl (const True) Refl)
    (joinAnd (cong not (separatePieces {piece = CornerPiece} wellFormed.noDuplicateCorners ULB UFL Refl)) (cong not even)))
  where
    ||| solvingOrder の先頭から 18 個のピースは、どれも aligned である
    known : All (\piece => isAligned config piece = True) (take 18 MoveTable.solvingOrder)
    known = useAll _ _ yes
    ||| エッジピースはどれも aligned なので、交換は 0 回である
    edgesEven : needsOddSwaps (numberPieces {piece = EdgePiece} (facings {piece = EdgePiece} config)) = False
    edgesEven = cong (needsOddSwaps . numberPieces {piece = EdgePiece}) (leaveNoEdge {config} (take (take 16 MoveTable.solvingOrder) known))
    ||| ULB と UFL のほかがどれも aligned の今の Configuration から、コーナーピースの交換を偶数回行って solved に戻せる
    even : needsOddSwaps (numberPieces {piece = CornerPiece} (cornersWithLast (facingOf ULB config) (facingOf UFL config))) = False
    even = trans
      (cong (needsOddSwaps . numberPieces {piece = CornerPiece}) (sym (leaveTwoCorners {config} known)))
      (cancelEven edgesEven wellFormed.evenPieceSwaps)
    ||| コーナーピース ULB の Facing が ulb のとき、コーナーピース UFL が ufl の Facing を取りうるなら、leaveCorner ulb は True である
    go : (ulb, ufl : CornerFacing) -> allowsLast ulb ufl = True -> leaveCorner ulb = True
    go ulb ufl allowed with (holdsOnAllFacings {piece = CornerPiece} (\other => not (allowsLast ulb other))) proof none
      _ | False = Refl
      _ | True  = absurd (trans (sym (cong not allowed)) (useAllFacings {piece = CornerPiece} (\other => not (allowsLast ulb other)) none ufl))

||| ほかのコーナーピースがどれも aligned のとき、UFL の Facing が指定したものなら、ひねりの数の合計は 3 の倍数である。
||| コーナーピース UFL の表で、取りうる Facing を絞る条件である
requireNoTwist : CornerFacing -> Bool
requireNoTwist ufl = foldr addTwist 0 (map WellFormed.measureTwist (cornersWithLast (facingOf ULB Configuration.solved) ufl)) == 0

||| config が WellFormed で、solvingOrder の先頭から 19 個が aligned なら、コーナーピース UFL の Facing は requireNoTwist を満たす
rejectTwist : {config : Configuration} -> WellFormed config -> AlignedUpTo 19 config -> requireNoTwist (facingOf UFL config) = True
rejectTwist wellFormed yes = cong (== 0) (trans
  (cong (foldr addTwist 0 . map WellFormed.measureTwist) (sym (leaveOneCorner {config} (useAll _ _ yes))))
  wellFormed.twistsDivisible)

------------------------------------------------------------
-- 5. 次の 1 個を aligned にする
------------------------------------------------------------

||| WellFormed で、solvingOrder の先頭から n 個が aligned のどのキューブにも、先頭から n + 1 個を aligned にする回転の列がある
public export
SolvesNext : Nat -> Type
SolvesNext n = (config : Configuration) -> (0 wellFormed : WellFormed config) -> (0 yes : AlignedUpTo n config) ->
               (moves : List Move ** AlignedUpTo (S n) (turnAll moves config))

||| Facing が wanted の行が rows にあるとき、その行を、Facing が wanted であることの証明と一緒に取り出す
pickRow : {0 row, facing : Type} -> (getState : row -> facing) -> (same : facing -> facing -> Bool) ->
          (useSame : (d, e : facing) -> same d e = True -> d = e) ->
          (wanted : facing) -> (rows : List row) -> (0 found : any (\r => same (getState r) wanted) rows = True) ->
          (r : row ** getState r = wanted)
pickRow getState same useSame wanted []        found = void (absurd found)
pickRow getState same useSame wanted (r :: rs) found with (same (getState r) wanted) proof this
  _ | True  = (r ** useSame _ _ this)
  _ | False = pickRow getState same useSame wanted rs found

||| solvingOrder の n + 1 個目がエッジピース edge のとき、そのピースの表 table から SolvesNext n を作る。
||| extra は取りうる Facing を絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| エッジピース edge の今の Facing で extra が True であることの証明である
useEdgeTableWith : {n : Nat} -> (edge : EdgePiece) -> (table : List (EdgeRow n (facingOf edge Configuration.solved))) ->
                   (extra : EdgeFacing -> Bool) ->
                   (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (facingOf edge config) = True) ->
                   {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge edge]} ->
                   {auto 0 before : all (isBeforeEdge edge) (take n MoveTable.solvingOrder) = True} ->
                   {auto 0 covers : coversEdges {n} extra table = True} -> SolvesNext n
useEdgeTableWith edge table extra holds config wellFormed yes =
  let 0 possible = nextEdgeIsPossible {n} wellFormed yes edge before extra (holds wellFormed yes)
      0 found    = useImplied possible (useAllFacings {piece = EdgePiece} (\facing => not (isPossibleEdge n extra facing) || hasEdgeRow table facing) covers _)
      (row ** same) = pickRow (.facing) (==) (useSameFacing {piece = EdgePiece}) (facingOf edge config) table found
      0 arrives : (facingOf edge (turnAll row.moves config) = facingOf edge Configuration.solved)
                = trans (turnAllRuns {piece = EdgePiece} row.moves config edge) (trans (cong (run {piece = EdgePiece} row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addAligned {n, config, moves = row.moves, piece = Edge edge} isNext yes row.keeps (rewrite arrives in sameFacingSelf {piece = EdgePiece} _)))

||| solvingOrder の n + 1 個目がコーナーピース corner のとき、そのピースの表 table から SolvesNext n を作る。
||| extra は取りうる Facing を絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| コーナーピース corner の今の Facing で extra が True であることの証明である
useCornerTableWith : {n : Nat} -> (corner : CornerPiece) -> (table : List (CornerRow n (facingOf corner Configuration.solved))) ->
                     (extra : CornerFacing -> Bool) ->
                     (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (facingOf corner config) = True) ->
                     {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner corner]} ->
                     {auto 0 before : all (isBeforeCorner corner) (take n MoveTable.solvingOrder) = True} ->
                     {auto 0 covers : coversCorners {n} extra table = True} -> SolvesNext n
useCornerTableWith corner table extra holds config wellFormed yes =
  let 0 possible = nextCornerIsPossible {n} wellFormed yes corner before extra (holds wellFormed yes)
      0 found    = useImplied possible (useAllFacings {piece = CornerPiece} (\facing => not (isPossibleCorner n extra facing) || hasCornerRow table facing) covers _)
      (row ** same) = pickRow (.facing) (==) (useSameFacing {piece = CornerPiece}) (facingOf corner config) table found
      0 arrives : (facingOf corner (turnAll row.moves config) = facingOf corner Configuration.solved)
                = trans (turnAllRuns {piece = CornerPiece} row.moves config corner) (trans (cong (run {piece = CornerPiece} row.moves) (sym same)) row.solves)
  in (row.moves ** irrelevantEq (addAligned {n, config, moves = row.moves, piece = Corner corner} isNext yes row.keeps (rewrite arrives in sameFacingSelf {piece = CornerPiece} _)))

||| 取りうる Facing を絞らずに、エッジピース edge の表 table から SolvesNext n を作る
useEdgeTable : {n : Nat} -> (edge : EdgePiece) -> (table : List (EdgeRow n (facingOf edge Configuration.solved))) ->
               {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Edge edge]} ->
               {auto 0 before : all (isBeforeEdge edge) (take n MoveTable.solvingOrder) = True} ->
               {auto 0 covers : coversEdges {n} (const True) table = True} -> SolvesNext n
useEdgeTable edge table = useEdgeTableWith edge table (const True) (\_, _ => Refl)

||| 取りうる Facing を絞らずに、コーナーピース corner の表 table から SolvesNext n を作る
useCornerTable : {n : Nat} -> (corner : CornerPiece) -> (table : List (CornerRow n (facingOf corner Configuration.solved))) ->
                 {auto 0 isNext : take (S n) MoveTable.solvingOrder = take n MoveTable.solvingOrder ++ [Corner corner]} ->
                 {auto 0 before : all (isBeforeCorner corner) (take n MoveTable.solvingOrder) = True} ->
                 {auto 0 covers : coversCorners {n} (const True) table = True} -> SolvesNext n
useCornerTable corner table = useCornerTableWith corner table (const True) (\_, _ => Refl)

||| WellFormed で、solvingOrder の先頭から n 個が aligned のキューブについて、n + 1 個目も aligned にする回転の列を、そのピースの表から求める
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

||| solvingOrder の 20 個のピースがどれも aligned なら、config は solved である
export
finishAll : {config : Configuration} -> AlignedUpTo 20 config -> config = Configuration.solved
finishAll {config = MkConfiguration edges corners} yes =
  cong2 MkConfiguration
    (sameEdges edges (leaveNoEdge {config = MkConfiguration edges corners} (take (take 16 MoveTable.solvingOrder) known)))
    (sameCorners corners (trans (leaveOneCorner {config = MkConfiguration edges corners} (take (take 19 MoveTable.solvingOrder) known))
      (cong (cornersWithLast (facingOf ULB Configuration.solved)) (lookupAlignedCorner {config = MkConfiguration edges corners} known UFL))))
  where
    ||| solvingOrder の先頭から 20 個のピースは、どれも aligned である
    known : All (\piece => isAligned (MkConfiguration edges corners) piece = True) (take 20 MoveTable.solvingOrder)
    known = useAll _ _ yes
    ||| エッジピースの Facing がどれも solved と同じなら、edges も solved と同じである
    sameEdges : (es : Vect 12 EdgeFacing) -> facings {piece = EdgePiece} (MkConfiguration es corners) = facings {piece = EdgePiece} Configuration.solved ->
                es = Configuration.solved.edges
    sameEdges [_, _, _, _, _, _, _, _, _, _, _, _] Refl = Refl
    ||| コーナーピースの Facing がどれも solved と同じなら、corners も solved と同じである
    sameCorners : (cs : Vect 8 CornerFacing) -> facings {piece = CornerPiece} (MkConfiguration edges cs) = facings {piece = CornerPiece} Configuration.solved ->
                  cs = Configuration.solved.corners
    sameCorners [_, _, _, _, _, _, _, _] Refl = Refl
