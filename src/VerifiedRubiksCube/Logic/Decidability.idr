module VerifiedRubiksCube.Logic.Decidability

import public Decidable.Decidable

%default total

||| p と q が決定可能なら、「p ならば q」も決定可能である
public export
implies : Dec p -> Dec q -> Dec (p -> q)
implies _            (Yes holds)  = Yes (\_ => holds)
implies (Yes given)  (No refuted) = No (\f => refuted (f given))
implies (No refuted) (No _)       = Yes (\given => absurd (refuted given))

||| 決定の結果が Yes なら、命題は成り立つ
export
fromYes : (decision : Dec p) -> isYes decision = True -> p
fromYes (Yes holds) _  = holds
fromYes (No _)      no = absurd no

||| 命題が成り立つなら、決定の結果は Yes である
export
toYes : (decision : Dec p) -> p -> isYes decision = True
toYes (Yes _)      _     = Refl
toYes (No refuted) holds = absurd (refuted holds)
