module Progress

import public Configuration
import public MoveTable
import Preservation
import Data.Bool.Xor
import Data.List
import Data.List.Quantifiers

%default total

------------------------------------------------------------
-- 1. 先頭から何個のピースが aligned か
------------------------------------------------------------

||| config で、指定したピースが aligned であるか
public export
isAligned : Piece piece => Configuration -> piece -> Bool
isAligned config one = isSameFacing {piece} (facingOf one config) (facingOf one solved)

||| config で、先頭から n 個のピースが aligned である
public export
AlignedUpTo : Nat -> Configuration -> Type
AlignedUpTo n config = holdsOnFirst n (isAligned config) (isAligned config) = True

||| aligned なピースの Facing は、solved での Facing と等しい
useAligned : Piece piece => {config : Configuration} -> (one : piece) -> isAligned {piece} config one = True ->
             facingOf {piece} one config = facingOf {piece} one Configuration.solved
useAligned one = useSameFacing {piece} (facingOf one config) (facingOf one Configuration.solved)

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

||| ones のどのピースも aligned で、keepsAligned moves を満たすなら、moves の回転を先頭から順に行ったあとも aligned である
stayAligned : Piece piece => {moves : List Move} -> {config : Configuration} -> (ones : List piece) ->
              all (isAligned {piece} config) ones = True -> all (keepsAligned {piece} moves) ones = True ->
              all (isAligned {piece} (turnAll moves config)) ones = True
stayAligned = combineAll {r = isAligned {piece} (turnAll moves config)} (\one, yes, keeps =>
  rewrite turnAllRuns {piece} moves config one in rewrite useAligned {piece, config} one yes in keeps)

||| ones のどのピースも aligned で、one も aligned なら、ones の後ろに one を加えたリストのどのピースも aligned である
addAligned : Piece piece => {config : Configuration} -> {one : piece} -> (ones : List piece) ->
             all (isAligned {piece} config) ones = True -> isAligned {piece} config one = True -> all (isAligned {piece} config) (ones ++ [one]) = True
addAligned ones yes new = allBack _ _ (go ones (useAll _ _ yes))
  where
    ||| 後ろに one を加えても、どのピースも aligned である
    go : (others : List piece) -> All (\other => isAligned {piece} config other = True) others ->
         All (\other => isAligned {piece} config other = True) (others ++ [one])
    go []        []            = [new]
    go (_ :: os) (this :: later) = this :: go os later

------------------------------------------------------------
-- 3. 次のピースが取りうる Facing は、すべて表に載っている
------------------------------------------------------------

||| Facing が指定したものである行が、表にあるか
hasRow : Piece piece => {0 n : Nat} -> {0 goal : Facing {piece}} -> List (Row piece n goal) -> Facing {piece} -> Bool
hasRow table facing = any (\row => isSameFacing {piece} row.facing facing) table

||| earlier のどのピースも aligned のとき、次のピースが取りうる Facing であるか。
||| その Facing でピースがルービックキューブにはまり、位置が earlier のどのピースとも重ならず、条件 extra にも合うことを調べる。
||| extra は、最後のエッジピースと最後の 2 個のコーナーピースで、WellFormed の条件を加えるのに使う
isPossible : Piece piece => (earlier : List piece) -> (extra : Facing {piece} -> Bool) -> Facing {piece} -> Bool
isPossible earlier extra facing =
  isPlaceable {piece} facing && (all (\other => not (isSamePosition {piece} (facingOf other Configuration.solved) facing)) earlier && extra facing)

||| earlier のどのピースも aligned のとき、次のピースが取りうるどの Facing にも、表に行があるか
coversAll : Piece piece => {0 n : Nat} -> {0 goal : Facing {piece}} ->
            (earlier : List piece) -> (extra : Facing {piece} -> Bool) -> List (Row piece n goal) -> Bool
coversAll earlier extra table = holdsOnAllFacings {piece} (\facing => not (isPossible {piece} earlier extra facing) || hasRow {piece} table facing)

||| どのピースもはまり、位置に重複がなく、earlier のどのピースも aligned なら、次のピース one の Facing は isPossible を満たす。
||| ただし、earlier のどのピースも allPieces で one より前にあり、one の Facing は条件 extra に合うとする
nextIsPossible : Piece piece => {config : Configuration} ->
                 all (isPlaceable {piece}) (facings {piece} config) = True -> hasNoDuplicates {piece} (facings {piece} config) = True ->
                 (one : piece) -> (earlier : List piece) -> all (isAligned {piece} config) earlier = True ->
                 all (\other => isBefore {piece} other one) earlier = True ->
                 (extra : Facing {piece} -> Bool) -> extra (facingOf one config) = True ->
                 isPossible {piece} earlier extra (facingOf one config) = True
nextIsPossible fit once one earlier yes before extra holds =
  joinAnd (lookupPlaceable {piece} fit one) (joinAnd (combineAll away earlier yes before) holds)
  where
    ||| aligned で、allPieces で one より前にあるピースは、one と位置が違う
    away : (other : piece) -> isAligned {piece} config other = True -> isBefore {piece} other one = True ->
           not (isSamePosition {piece} (facingOf other Configuration.solved) (facingOf one config)) = True
    away other yes less = rewrite sym (useAligned {piece, config} other yes) in cong not (separatePieces {piece} once other one less)

------------------------------------------------------------
-- 4. 最後の数個では、WellFormed の残りの条件で Facing を除く
------------------------------------------------------------

||| ones のどのピースも aligned なら、ones の Facing を並べたリストは solved と同じである
sameFacings : Piece piece => {config : Configuration} -> (ones : List piece) -> all (isAligned {piece} config) ones = True ->
              map (\one => facingOf {piece} one config) ones = map (\one => facingOf {piece} one Configuration.solved) ones
sameFacings ones yes = go ones (useAll _ _ yes)
  where
    ||| ones のどのピースも aligned なら、Facing を並べたリストは solved と同じである
    go : (ones : List piece) -> All (\one => isAligned {piece} config one = True) ones ->
         map (\one => facingOf {piece} one config) ones = map (\one => facingOf {piece} one Configuration.solved) ones
    go []            []             = Refl
    go (one :: ones) (this :: later) = cong2 (::) (useAligned {piece, config} one this) (go ones later)

||| UL のほかのエッジピースがどれも aligned で、UL の Facing が指定したものであるときの、エッジピースの Facing のリスト
edgesWithLast : EdgeFacing -> List EdgeFacing
edgesWithLast ul = map (\edge => facingOf edge Configuration.solved) (take 11 MoveTable.edgeOrder) ++ [ul]

||| ULB と UFL のほかのコーナーピースがどれも aligned で、ULB と UFL の Facing が指定したものであるときの、コーナーピースの Facing のリスト
cornersWithLast : (ulb, ufl : CornerFacing) -> List CornerFacing
cornersWithLast ulb ufl = map (\corner => facingOf corner Configuration.solved) (take 6 MoveTable.cornerOrder) ++ [ulb, ufl]

||| ほかのエッジピースがどれも aligned のとき、最後のエッジピース UL が裏返っているか
isFlipped : EdgeFacing -> Bool
isFlipped ul = needsOddSwaps (numberStickers (edgesWithLast ul))

||| config が WellFormed で、先頭から 11 個が aligned なら、UL は裏返っていない
rejectFlip : {config : Configuration} -> WellFormed config -> AlignedUpTo 11 config -> not (isFlipped (facingOf UL config)) = True
rejectFlip wellFormed yes = cong not (trans
  (cong (\others => needsOddSwaps (numberStickers (others ++ [facingOf UL config]))) (sym (sameFacings {config} (take 11 MoveTable.edgeOrder) (andLeft yes))))
  wellFormed.evenEdgeSwaps)

||| ULB と UFL が入れ替わっているか。ULB が UFL の位置にあるかで調べる
isSwapped : CornerFacing -> Bool
isSwapped ulb = isSamePosition {piece = CornerPiece} ulb (facingOf UFL Configuration.solved)

||| p が False で、xor p q も False なら、q は False である
cancelEven : {p, q : Bool} -> p = False -> xor p q = False -> q = False
cancelEven Refl even = trans (sym (xorFalseNeutral q)) even

||| config が WellFormed で、先頭から 18 個が aligned なら、ULB と UFL は入れ替わっていない
rejectSwap : {config : Configuration} -> WellFormed config -> AlignedUpTo 18 config -> not (isSwapped (facingOf ULB config)) = True
rejectSwap wellFormed yes with (isSwapped (facingOf ULB config)) proof swapped
  _ | False = Refl
  _ | True  = absurd (falseNotTrue odd even)
  where
    ||| ULB と UFL のほかのコーナーピースは、どれも aligned である
    cornersYes : all (isAligned {piece = CornerPiece} config) (take 6 MoveTable.cornerOrder) = True
    cornersYes = andRight {p = all (isAligned {piece = EdgePiece} config) MoveTable.edgeOrder} yes
    ||| エッジピースはどれも aligned なので、交換は 0 回である
    edgesEven : needsOddSwaps (numberPieces {piece = EdgePiece} (facings {piece = EdgePiece} config)) = False
    edgesEven = cong (needsOddSwaps . numberPieces {piece = EdgePiece}) (sameFacings {config} MoveTable.edgeOrder (andLeft yes))
    ||| ULB が UFL の位置にあると見たとき、コーナーピースの交換を偶数回行って solved に戻せる
    even : needsOddSwaps (numberPieces {piece = CornerPiece} (cornersWithLast (facingOf UFL Configuration.solved) (facingOf UFL config))) = False
    even = trans
      (cong (\ulb => needsOddSwaps (numberPieces {piece = CornerPiece} (map (\corner => facingOf corner Configuration.solved) (take 6 MoveTable.cornerOrder))
                                      ++ [ulb, numberPiece {piece = CornerPiece} (facingOf UFL config)]))
            (sym (sameNumber {piece = CornerPiece} (facingOf ULB config) (facingOf UFL Configuration.solved) swapped)))
      (trans
        (cong (\others => needsOddSwaps (numberPieces {piece = CornerPiece} (others ++ [facingOf ULB config, facingOf UFL config])))
              (sym (sameFacings {config} (take 6 MoveTable.cornerOrder) cornersYes)))
        (cancelEven edgesEven wellFormed.evenPieceSwaps))
    ||| UFL は、ULB のある UFL の位置にはない
    apart : (same : Bool) -> isSamePosition {piece = CornerPiece} (facingOf UFL Configuration.solved) (facingOf UFL config) = same -> not same = True
    apart False _    = Refl
    apart True  same = absurd (falseNotTrue
      (joinPositions {piece = CornerPiece} (facingOf UFL Configuration.solved) (facingOf ULB config) (facingOf UFL config)
        (swapPositions {piece = CornerPiece} (facingOf ULB config) (facingOf UFL Configuration.solved) swapped) same)
      (separatePieces {piece = CornerPiece} wellFormed.noDuplicateCorners ULB UFL Refl))
    ||| UFL の Facing が指定したもののとき、残った ULB の位置にあるなら、コーナーピースの交換が奇数回必要であるか
    isOddWhenSwapped : CornerFacing -> Bool
    isOddWhenSwapped ufl =
      not (isPossible {piece = CornerPiece} (take 6 MoveTable.cornerOrder) (\other => not (isSamePosition {piece = CornerPiece} (facingOf UFL Configuration.solved) other)) ufl)
        || needsOddSwaps (numberPieces {piece = CornerPiece} (cornersWithLast (facingOf UFL Configuration.solved) ufl))
    ||| ULB が UFL の位置にあると見たとき、コーナーピースの交換が奇数回必要である
    odd : needsOddSwaps (numberPieces {piece = CornerPiece} (cornersWithLast (facingOf UFL Configuration.solved) (facingOf UFL config))) = True
    odd = useImplied
      (nextIsPossible {piece = CornerPiece, config} wellFormed.cornersFit wellFormed.noDuplicateCorners UFL (take 6 MoveTable.cornerOrder) cornersYes Refl
        (\other => not (isSamePosition {piece = CornerPiece} (facingOf UFL Configuration.solved) other)) (apart _ Refl))
      (useAllFacings {piece = CornerPiece} isOddWhenSwapped Refl (facingOf UFL config))

||| ほかのコーナーピースがどれも aligned のとき、最後のコーナーピース UFL がひねられているか
isTwisted : CornerFacing -> Bool
isTwisted ufl = foldr addTwist 0 (map WellFormed.measureTwist (cornersWithLast (facingOf ULB Configuration.solved) ufl)) /= 0

||| config が WellFormed で、先頭から 19 個が aligned なら、UFL はひねられていない
rejectTwist : {config : Configuration} -> WellFormed config -> AlignedUpTo 19 config -> not (isTwisted (facingOf UFL config)) = True
rejectTwist wellFormed yes = cong (\twists => not (twists /= 0)) (trans
  (cong (\others => foldr addTwist 0 (map WellFormed.measureTwist (others ++ [facingOf UFL config])))
        (sym (sameFacings {config} (take 7 MoveTable.cornerOrder) (andRight {p = all (isAligned {piece = EdgePiece} config) MoveTable.edgeOrder} yes))))
  wellFormed.twistsDivisible)

------------------------------------------------------------
-- 5. 次の 1 個を aligned にする
------------------------------------------------------------

||| WellFormed で、先頭から n 個が aligned のどの Configuration にも、先頭から n + 1 個を aligned にする回転の列がある
public export
SolvesNext : Nat -> Type
SolvesNext n = (config : Configuration) -> (0 wellFormed : WellFormed config) -> (0 yes : AlignedUpTo n config) ->
               (moves : List Move ** AlignedUpTo (S n) (turnAll moves config))

||| Facing が wanted の行が rows にあるとき、その行を、Facing が wanted であることの証明と一緒に取り出す
pickRow : {0 row, facing : Type} -> (getFacing : row -> facing) -> (same : facing -> facing -> Bool) ->
          (useSame : (d, e : facing) -> same d e = True -> d = e) ->
          (wanted : facing) -> (rows : List row) -> (0 found : any (\r => same (getFacing r) wanted) rows = True) ->
          (r : row ** getFacing r = wanted)
pickRow getFacing same useSame wanted []        found = void (absurd found)
pickRow getFacing same useSame wanted (r :: rs) found with (same (getFacing r) wanted) proof this
  _ | True  = (r ** useSame _ _ this)
  _ | False = pickRow getFacing same useSame wanted rs found

||| ピース one の表から、今の Facing に合う行を選ぶ。その行の回転を先頭から順に行うと、one は aligned になる
useTable : Piece piece => {0 n : Nat} -> (one : piece) -> (table : List (Row piece n (facingOf {piece} one Configuration.solved))) ->
           {0 earlier : List piece} -> {0 extra : Facing {piece} -> Bool} -> (config : Configuration) ->
           (0 possible : isPossible {piece} earlier extra (facingOf {piece} one config) = True) ->
           (0 covers : coversAll {piece} earlier extra table = True) ->
           (row : Row piece n (facingOf {piece} one Configuration.solved) ** isAligned {piece} (turnAll row.moves config) one = True)
useTable one table config possible covers =
  let 0 found = useImplied possible
                  (useAllFacings {piece} (\facing => not (isPossible {piece} earlier extra facing) || hasRow {piece} table facing) covers (facingOf {piece} one config))
      (row ** same) = pickRow (.facing) (isSameFacing {piece}) (useSameFacing {piece}) (facingOf {piece} one config) table found
      0 arrives : (facingOf {piece} one (turnAll row.moves config) = facingOf {piece} one Configuration.solved)
                = trans (turnAllRuns {piece} row.moves config one) (trans (cong (run {piece} row.moves) (sym same)) row.solves)
  in (row ** irrelevantEq (rewrite arrives in sameFacingSelf {piece} _))

||| 等しい 2 つのリストの一方で、どの要素も条件に合うなら、もう一方でもどの要素も条件に合う
sameAll : {0 p : a -> Bool} -> {0 xs, ys : List a} -> xs = ys -> all p ys = True -> all p xs = True
sameAll Refl yes = yes

||| 順番の n + 1 個目がエッジピース edge のとき、そのピースの表から SolvesNext n を作る。
||| extra は取りうる Facing を絞る条件である。holds は、config が WellFormed で先頭から n 個が aligned なら、
||| edge の今の Facing がその条件に合うことの証明である
useEdgeTable : {n : Nat} -> (edge : EdgePiece) -> (table : List (Row EdgePiece n (facingOf edge Configuration.solved))) ->
               (extra : EdgeFacing -> Bool) ->
               (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (facingOf edge config) = True) ->
               {auto 0 isNext : take (S n) MoveTable.edgeOrder = take n MoveTable.edgeOrder ++ [edge]} ->
               {auto 0 sameCorners : take (minus (S n) 12) MoveTable.cornerOrder = take (minus n 12) MoveTable.cornerOrder} ->
               {auto 0 before : all (\other => isBefore other edge) (take n MoveTable.edgeOrder) = True} ->
               {auto 0 covers : coversAll {piece = EdgePiece} (take n MoveTable.edgeOrder) extra table = True} -> SolvesNext n
useEdgeTable edge table extra holds config wellFormed yes =
  let 0 possible = nextIsPossible {piece = EdgePiece} wellFormed.edgesFit wellFormed.noDuplicateEdges edge _ (andLeft yes) before extra (holds wellFormed yes)
      (row ** new) = useTable {piece = EdgePiece, extra} edge table config possible covers
      0 edgesYes   = stayAligned _ (andLeft yes) (andLeft row.keeps)
      0 cornersYes = stayAligned _ (andRight {p = all (isAligned {piece = EdgePiece} config) (take n MoveTable.edgeOrder)} yes)
                                   (andRight {p = all (keepsAligned {piece = EdgePiece} row.moves) (take n MoveTable.edgeOrder)} row.keeps)
  in (row.moves ** irrelevantEq (joinAnd (sameAll isNext (addAligned _ edgesYes new)) (sameAll sameCorners cornersYes)))

||| 順番の n + 1 個目がコーナーピース corner のとき、そのピースの表から SolvesNext n を作る。
||| extra と holds の意味は useEdgeTable と同じである
useCornerTable : {n : Nat} -> (corner : CornerPiece) -> (table : List (Row CornerPiece n (facingOf corner Configuration.solved))) ->
                 (extra : CornerFacing -> Bool) ->
                 (0 holds : {config : Configuration} -> WellFormed config -> AlignedUpTo n config -> extra (facingOf corner config) = True) ->
                 {auto 0 sameEdges : take (S n) MoveTable.edgeOrder = take n MoveTable.edgeOrder} ->
                 {auto 0 isNext : take (minus (S n) 12) MoveTable.cornerOrder = take (minus n 12) MoveTable.cornerOrder ++ [corner]} ->
                 {auto 0 before : all (\other => isBefore other corner) (take (minus n 12) MoveTable.cornerOrder) = True} ->
                 {auto 0 covers : coversAll {piece = CornerPiece} (take (minus n 12) MoveTable.cornerOrder) extra table = True} -> SolvesNext n
useCornerTable corner table extra holds config wellFormed yes =
  let 0 cornersYes = andRight {p = all (isAligned {piece = EdgePiece} config) (take n MoveTable.edgeOrder)} yes
      0 possible = nextIsPossible {piece = CornerPiece} wellFormed.cornersFit wellFormed.noDuplicateCorners corner _ cornersYes before extra (holds wellFormed yes)
      (row ** new) = useTable {piece = CornerPiece, extra} corner table config possible covers
      0 edgesStay   = stayAligned _ (andLeft yes) (andLeft row.keeps)
      0 cornersStay = stayAligned _ cornersYes (andRight {p = all (keepsAligned {piece = EdgePiece} row.moves) (take n MoveTable.edgeOrder)} row.keeps)
  in (row.moves ** irrelevantEq (joinAnd (sameAll sameEdges edgesStay) (sameAll isNext (addAligned _ cornersStay new))))

||| WellFormed で、先頭から n 個が aligned の Configuration について、n + 1 個目も aligned にする回転の列を、そのピースの表から求める
export
solveNext : (n : Fin 20) -> SolvesNext (finToNat n)
solveNext 0  = useEdgeTable DF downFrontEdge (const True) (\_, _ => Refl)
solveNext 1  = useEdgeTable DR downRightEdge (const True) (\_, _ => Refl)
solveNext 2  = useEdgeTable DB downBackEdge (const True) (\_, _ => Refl)
solveNext 3  = useEdgeTable DL downLeftEdge (const True) (\_, _ => Refl)
solveNext 4  = useEdgeTable FR frontRightEdge (const True) (\_, _ => Refl)
solveNext 5  = useEdgeTable BR backRightEdge (const True) (\_, _ => Refl)
solveNext 6  = useEdgeTable BL backLeftEdge (const True) (\_, _ => Refl)
solveNext 7  = useEdgeTable FL frontLeftEdge (const True) (\_, _ => Refl)
solveNext 8  = useEdgeTable UF upFrontEdge (const True) (\_, _ => Refl)
solveNext 9  = useEdgeTable UR upRightEdge (const True) (\_, _ => Refl)
solveNext 10 = useEdgeTable UB upBackEdge (const True) (\_, _ => Refl)
solveNext 11 = useEdgeTable UL upLeftEdge (not . isFlipped) rejectFlip
solveNext 12 = useCornerTable DFR downFrontRightCorner (const True) (\_, _ => Refl)
solveNext 13 = useCornerTable DRB downRightBackCorner (const True) (\_, _ => Refl)
solveNext 14 = useCornerTable DBL downBackLeftCorner (const True) (\_, _ => Refl)
solveNext 15 = useCornerTable DLF downLeftFrontCorner (const True) (\_, _ => Refl)
solveNext 16 = useCornerTable URF upRightFrontCorner (const True) (\_, _ => Refl)
solveNext 17 = useCornerTable UBR upBackRightCorner (const True) (\_, _ => Refl)
solveNext 18 = useCornerTable ULB upLeftBackCorner (not . isSwapped) rejectSwap
solveNext 19 = useCornerTable UFL upFrontLeftCorner (not . isTwisted) rejectTwist

||| 20 個のピースがどれも aligned なら、config は solved である
export
finishAll : {config : Configuration} -> AlignedUpTo 20 config -> config = Configuration.solved
finishAll {config = MkConfiguration edges corners} yes =
  cong2 MkConfiguration
    (sameEdges edges (sameFacings {config = MkConfiguration edges corners} MoveTable.edgeOrder (andLeft yes)))
    (sameCorners corners (sameFacings {config = MkConfiguration edges corners} MoveTable.cornerOrder
      (andRight {p = all (isAligned {piece = EdgePiece} (MkConfiguration edges corners)) MoveTable.edgeOrder} yes)))
  where
    ||| エッジピースの Facing がどれも solved と同じなら、edges も solved と同じである
    sameEdges : (es : Vect 12 EdgeFacing) -> facings {piece = EdgePiece} (MkConfiguration es corners) = facings {piece = EdgePiece} Configuration.solved ->
                es = Configuration.solved.edges
    sameEdges [_, _, _, _, _, _, _, _, _, _, _, _] Refl = Refl
    ||| コーナーピースの Facing がどれも solved と同じなら、corners も solved と同じである
    sameCorners : (cs : Vect 8 CornerFacing) -> facings {piece = CornerPiece} (MkConfiguration edges cs) = facings {piece = CornerPiece} Configuration.solved ->
                  cs = Configuration.solved.corners
    sameCorners [_, _, _, _, _, _, _, _] Refl = Refl
