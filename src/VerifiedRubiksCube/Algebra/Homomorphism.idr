module VerifiedRubiksCube.Algebra.Homomorphism

import Algebra.Group

%default total

||| 写像が準同型であるとは、単位元を単位元に写し、2 つの元の積を、それぞれを写した結果の積に写すことである
public export
record Homomorphism {0 a, b : Type} {auto domainMonoid : Prelude.Monoid a} {auto codomainMonoid : Prelude.Monoid b} (0 f : a -> b) where
  constructor MkHomomorphism
  0 mapNeutral : f Prelude.neutral = Prelude.neutral
  0 mapProduct : (x, y : a) -> f (x <+> y) = f x <+> f y

||| 2 つの準同型を続けた写像も準同型である
export
composeHomomorphism :
  {0 a, b, c : Type} -> Prelude.Monoid a => Prelude.Monoid b => Prelude.Monoid c =>
  {0 g : b -> c} -> {0 f : a -> b} ->
  Homomorphism g -> Homomorphism f -> Homomorphism (g . f)
composeHomomorphism second first =
  MkHomomorphism
    (trans (cong g first.mapNeutral) second.mapNeutral)
    (\x, y => trans (cong g (first.mapProduct x y)) (second.mapProduct (f x) (f y)))

||| 準同型で単位元に写る 2 つの元の積も、単位元に写る
export
kernelProduct :
  {0 a, b : Type} -> Prelude.Monoid a => Prelude.Monoid b =>
  {0 f : a -> b} ->
  Algebra.Group.Monoid b Prelude.neutral (<+>) -> -- 写した先の型の積が単位元の法則を満たし、
  Homomorphism f ->                               -- 写像が準同型で、
  {0 x, y : a} ->
  f x = Prelude.neutral ->                        -- 1 つ目の元が単位元に写り、
  f y = Prelude.neutral ->                        -- 2 つ目の元も単位元に写るなら、
  f (x <+> y) = Prelude.neutral                   -- 2 つの元の積は単位元に写る
kernelProduct laws homomorphism firstNeutral secondNeutral =
  trans (homomorphism.mapProduct x y)
    (trans (cong2 (<+>) firstNeutral secondNeutral) laws.rightNeutral)
