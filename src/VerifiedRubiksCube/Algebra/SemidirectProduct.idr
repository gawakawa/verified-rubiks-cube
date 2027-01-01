module VerifiedRubiksCube.Algebra.SemidirectProduct

import Algebra.Group
import public VerifiedRubiksCube.Algebra.Action

%default total

||| 半直積の元は、作用を受ける型の値と、作用するモノイドの元の組である
public export
record Semi (0 s, m : Type) where
  constructor MkSemi
  left : s
  right : m

||| 半直積の 2 つの元の積は、左の成分どうしを、後ろの元の左の成分を前の元の右の成分で動かしてから掛け、右の成分どうしをそのまま掛けた組である
public export
LActMorphism s m => Prelude.Semigroup (Semi s m) where
  MkSemi left1 right1 <+> MkSemi left2 right2 = MkSemi (left1 <+> lact right1 left2) (right1 <+> right2)

||| 半直積の単位元は、2 つの成分の単位元の組である
public export
LActMorphism s m => Prelude.Monoid (Semi s m) where
  neutral = MkSemi Prelude.neutral Prelude.neutral

||| 半直積の積は結合法則を満たす
0 productAssociative :
  LActMorphism s m =>
  Algebra.Group.Monoid s Prelude.neutral (<+>) ->  -- 作用を受ける型の積が結合法則を満たし、
  Algebra.Group.Monoid m Prelude.neutral (<+>) ->  -- 作用するモノイドの積も結合法則を満たすなら、
  (first, second, third : Semi s m) ->
  first <+> (second <+> third) = (first <+> second) <+> third -- 半直積の積は結合法則を満たす
productAssociative leftLaws rightLaws (MkSemi a g) (MkSemi b h) (MkSemi c k) =
  cong2 MkSemi
    (trans (cong (a <+>) (trans (lactProduct g b (lact h c)) (cong (lact g b <+>) (sym (lactCompose g h c)))))
      leftLaws.associative)
    rightLaws.associative

||| 半直積の単位元を右から掛けても、半直積の元は変わらない
0 productNeutral :
  LActMorphism s m =>
  Algebra.Group.Monoid s Prelude.neutral (<+>) ->  -- 作用を受ける型の積が単位元の法則を満たし、
  Algebra.Group.Monoid m Prelude.neutral (<+>) ->  -- 作用するモノイドの積も単位元の法則を満たすなら、
  (element : Semi s m) ->
  element <+> Prelude.neutral = element           -- 半直積の元に単位元を右から掛けても変わらない
productNeutral leftLaws rightLaws (MkSemi a g) =
  cong2 MkSemi
    (trans (cong (a <+>) (lactNeutralElement g)) leftLaws.rightNeutral)
    rightLaws.rightNeutral

||| 半直積の単位元を左から掛けても、半直積の元は変わらない
0 neutralProduct :
  LActMorphism s m =>
  Algebra.Group.Monoid s Prelude.neutral (<+>) ->  -- 作用を受ける型の積が単位元の法則を満たし、
  Algebra.Group.Monoid m Prelude.neutral (<+>) ->  -- 作用するモノイドの積も単位元の法則を満たすなら、
  (element : Semi s m) ->
  Prelude.neutral <+> element = element           -- 半直積の元に単位元を左から掛けても変わらない
neutralProduct leftLaws rightLaws (MkSemi a g) =
  cong2 MkSemi
    (trans (cong (Prelude.neutral <+>) (lactNeutral a)) leftLaws.leftNeutral)
    rightLaws.leftNeutral

||| 作用を受ける型と作用するモノイドがともにモノイドの法則を満たすなら、半直積もモノイドの法則を満たす
export
semidirectProductMonoid :
  LActMorphism s m =>
  Algebra.Group.Monoid s Prelude.neutral (<+>) ->  -- 作用を受ける型の積がモノイドの法則を満たし、
  Algebra.Group.Monoid m Prelude.neutral (<+>) ->  -- 作用するモノイドの積もモノイドの法則を満たすなら、
  Algebra.Group.Monoid (Semi s m) Prelude.neutral (<+>) -- 半直積の積もモノイドの法則を満たす
semidirectProductMonoid leftLaws rightLaws =
  MkMonoid
    (irrelevantEq (productAssociative leftLaws rightLaws _ _ _))
    (irrelevantEq (productNeutral leftLaws rightLaws _))
    (irrelevantEq (neutralProduct leftLaws rightLaws _))
