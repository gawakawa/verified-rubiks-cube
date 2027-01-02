module VerifiedRubiksCube.Category.Applicative

import Algebra.Group
import public Data.Vect
import Data.Vect.Properties
import Syntax.PreorderReasoning

%default total

------------------------------------------------------------
-- 法則を持つ関手と Applicative
------------------------------------------------------------

||| 関手の法則を証明として持つ型クラス。Idris 1 の contrib の VerifiedFunctor にならう。
||| 関手の写像の定義を引数 functor にとる。こうすると、VerifiedApplicative で、
||| Applicative が持つ関手の写像の定義と同じものを渡せる
public export
interface VerifiedFunctor (0 f : Type -> Type) (functor : Functor f) | f where
  ||| どの値も変えない関数で写しても、関手の値は変わらない
  0 functorIdentity : (g : a -> a) -> ((v : a) -> g v = v) -> (x : f a) -> map @{functor} g x = x
  ||| 2 つの関数の合成で写すことは、2 つの関数で順に写すことと同じである
  0 functorComposition : (x : f a) -> (g1 : a -> b) -> (g2 : b -> c) ->
                         map @{functor} (g2 . g1) x = map @{functor} g2 (map @{functor} g1 x)

||| Applicative の法則を証明として持つ型クラス。Idris 1 の contrib の VerifiedApplicative にならう。
||| Haskell の 4 つの法則のほかに、Idris 1 の VerifiedApplicative の applicativeMap を持つ。
||| 関手の法則は、Applicative が持つ関手の写像の定義について求める
public export
interface (Applicative f, VerifiedFunctor f %search) => VerifiedApplicative (f : Type -> Type) where
  ||| 関数で写すことは、関数を pure で包んでから使うことと同じである
  0 applicativeMap : (x : f a) -> (g : a -> b) -> map g x = pure g <*> x
  ||| 恒等写像を pure で包んで使っても、値は変わらない
  0 applicativeIdentity : (x : f a) -> pure Prelude.id <*> x = x
  ||| 関数の合成を pure で包んで使うことは、関数を順に使うことと同じである
  0 applicativeComposition : (x : f a) -> (g1 : f (a -> b)) -> (g2 : f (b -> c)) ->
                             pure (.) <*> g2 <*> g1 <*> x = g2 <*> (g1 <*> x)
  ||| pure で包んだ関数を pure で包んだ値に使うことは、関数を値に使ってから pure で包むことと同じである
  0 applicativeHomomorphism : (x : a) -> (g : a -> b) ->
                              (<*>) {f} (pure g) (pure x) = pure {f} (g x)
  ||| 関数を pure で包んだ値に使うことは、値に関数を使う写像を pure で包んで関数に使うことと同じである
  0 applicativeInterchange : (x : a) -> (g : f (a -> b)) ->
                             g <*> pure x = pure (\h : (a -> b) => h x) <*> g

||| 2 つの引数をとる関数を、Applicative の 2 つの値に使う。Haskell の Control.Applicative の liftA2 と同じ定義である
export
liftA2 : Applicative f => (a -> b -> c) -> f a -> f b -> f c
liftA2 g x y = map g x <*> y

------------------------------------------------------------
-- 法則から導く補題
------------------------------------------------------------

||| 2 つの関数がどの値でも同じ値を返すなら、その 2 つの関数で写した関手の値も同じである
0 mapCongruence : VerifiedApplicative f =>
                  (g, h : a -> b) ->
                  ((v : a) -> g v = h v) ->  -- 2 つの関数がどの値でも同じ値を返すなら、
                  (x : f a) ->
                  map g x = map h x          -- 2 つの関数で写した関手の値も同じである
mapCongruence g h same x =
  Calc $
    |~ map g x
    ~~ map (\d => fst d.fst) (map inject x)
         ...(functorComposition x inject (\d => fst d.fst))
    ~~ map (\d => fst d.fst) (map collapse (map inject x))
         ...(cong (map (\d => fst d.fst)) (sym (functorIdentity collapse collapseKeeps (map inject x))))
    ~~ map (\d => snd d.fst) (map inject x)
         ...(sym (functorComposition (map inject x) collapse (\d => fst d.fst)))
    ~~ map h x
         ...(sym (functorComposition x inject (\d => snd d.fst)))
  where
    ||| 元の値を、2 つの関数の値の組と、その組の 2 つの成分が等しいことの証明に写す
    inject : a -> (p : (b, b) ** fst p = snd p)
    inject v = ((g v, h v) ** same v)

    ||| 組の 2 つの成分を、どちらも 2 つ目の成分にする
    collapse : (p : (b, b) ** fst p = snd p) -> (p : (b, b) ** fst p = snd p)
    collapse d = ((snd d.fst, snd d.fst) ** Refl)

    ||| 2 つの成分が等しい組では、2 つの成分をどちらも 2 つ目の成分にしても組は変わらない
    collapseKeeps : (d : (p : (b, b) ** fst p = snd p)) -> collapse d = d
    collapseKeeps ((_, _) ** Refl) = Refl

||| 写像で写してから関数を使うことは、写像に関数の合成を使ってから関数を使うことと同じである
0 mapApply : VerifiedApplicative f =>
             (k : b -> c) -> (u : f (a -> b)) -> (y : f a) ->
             map k (u <*> y) = map (k .) u <*> y
mapApply k u y =
  Calc $
    |~ map k (u <*> y)
    ~~ pure k <*> (u <*> y)               ...(applicativeMap (u <*> y) k)
    ~~ pure (.) <*> pure k <*> u <*> y    ...(sym (applicativeComposition y u (pure k)))
    ~~ pure (k .) <*> u <*> y             ...(cong (\w => w <*> u <*> y) (applicativeHomomorphism k (.)))
    ~~ map (k .) u <*> y                  ...(cong (<*> y) (sym (applicativeMap u (k .))))

||| 写した値に関数を使うことは、関数の後ろに写像を合成してから元の値に使うことと同じである
0 applyMap : VerifiedApplicative f =>
             (u : f (b -> c)) -> (k : a -> b) -> (y : f a) ->
             u <*> map k y = map (\h => h . k) u <*> y
applyMap u k y =
  Calc $
    |~ u <*> map k y
    ~~ u <*> (pure k <*> y)                           ...(cong (u <*>) (applicativeMap y k))
    ~~ pure (.) <*> u <*> pure k <*> y                ...(sym (applicativeComposition y (pure k) u))
    ~~ pure (\h => h k) <*> (pure (.) <*> u) <*> y    ...(cong (<*> y) (applicativeInterchange k (pure (.) <*> u)))
    ~~ map (\h => h k) (pure (.) <*> u) <*> y         ...(cong (<*> y) (sym (applicativeMap (pure (.) <*> u) (\h => h k))))
    ~~ map (\h => h k) (map (.) u) <*> y              ...(cong (\w => map (\h => h k) w <*> y) (sym (applicativeMap u (.))))
    ~~ map (\h => h . k) u <*> y                      ...(cong (<*> y) (sym (functorComposition u (.) (\h => h k))))

||| 2 つの引数をとる関数で持ち上げた値は、2 つの値を組にしてから、組の 2 つの成分に関数を使う写像で写した値と同じである
0 liftA2Pair : VerifiedApplicative f =>
               (g : a -> b -> c) -> (x : f a) -> (y : f b) ->
               liftA2 g x y = map (\p => g (fst p) (snd p)) (liftA2 MkPair x y)
liftA2Pair g x y =
  sym $ Calc $
    |~ map (\p => g (fst p) (snd p)) (map MkPair x <*> y)
    ~~ map ((\p => g (fst p) (snd p)) .) (map MkPair x) <*> y
         ...(mapApply (\p => g (fst p) (snd p)) (map MkPair x) y)
    ~~ map g x <*> y
         ...(cong (<*> y) (sym (functorComposition x MkPair ((\p => g (fst p) (snd p)) .))))

||| 3 つの引数をとる関数を 3 つの値に使うことは、3 つの値を組にしてから、組の 3 つの成分に関数を使う写像で写すことと同じである
0 liftA3Pair : VerifiedApplicative f =>
               (g : a -> b -> c -> d) -> (x : f a) -> (y : f b) -> (z : f c) ->
               map g x <*> y <*> z =
                 map (\r => g (fst (fst r)) (snd (fst r)) (snd r)) (liftA2 MkPair (liftA2 MkPair x y) z)
liftA3Pair g x y z =
  trans (cong (<*> z) (liftA2Pair g x y))
        (liftA2Pair (\p => g (fst p) (snd p)) (liftA2 MkPair x y) z)

------------------------------------------------------------
-- モノイドの持ち上げ
------------------------------------------------------------

||| 要素の型の積がモノイドの法則を満たすなら、法則を満たす Applicative で持ち上げた積もモノイドの法則を満たす。
||| 積は liftA2 (<+>)、単位元は pure neutral で、Haskell の Data.Monoid.Ap と同じ構成である
export
applicativeMonoid : VerifiedApplicative f => {e : a} -> {op : a -> a -> a} ->
                    Algebra.Group.Monoid a e op ->                -- 要素の型の積がモノイドの法則を満たすなら、
                    Algebra.Group.Monoid (f a) (pure e) (liftA2 op) -- 持ち上げた積もモノイドの法則を満たす
applicativeMonoid laws =
  MkMonoid (irrelevantEq (associative _ _ _)) (irrelevantEq (rightNeutral _)) (irrelevantEq (leftNeutral _))
  where
    ||| 持ち上げた積は結合的である
    0 associative : (x, y, z : f a) ->
                    liftA2 op x (liftA2 op y z) = liftA2 op (liftA2 op x y) z
    associative x y z =
      Calc $
        |~ map op x <*> (map op y <*> z)
        ~~ pure (.) <*> map op x <*> map op y <*> z
             ...(sym (applicativeComposition z (map op y) (map op x)))
        ~~ map (\h => h . op) (pure (.) <*> map op x) <*> y <*> z
             ...(cong (<*> z) (applyMap (pure (.) <*> map op x) op y))
        ~~ map (\h => h . op) (map (.) (map op x)) <*> y <*> z
             ...(cong (\w => map (\h => h . op) w <*> y <*> z) (sym (applicativeMap (map op x) (.))))
        ~~ map (\u, v, w => u `op` (v `op` w)) x <*> y <*> z
             ...(cong (\w => w <*> y <*> z)
                  (trans (cong (map (\h => h . op)) (sym (functorComposition x op (.))))
                         (sym (functorComposition x ((.) . op) (\h => h . op)))))
        ~~ map (\r => fst (fst r) `op` (snd (fst r) `op` snd r)) (liftA2 MkPair (liftA2 MkPair x y) z)
             ...(liftA3Pair (\u, v, w => u `op` (v `op` w)) x y z)
        ~~ map (\r => (fst (fst r) `op` snd (fst r)) `op` snd r) (liftA2 MkPair (liftA2 MkPair x y) z)
             ...(mapCongruence _ _ (\_ => laws.associative) _)
        ~~ map (\u, v, w => (u `op` v) `op` w) x <*> y <*> z
             ...(sym (liftA3Pair (\u, v, w => (u `op` v) `op` w) x y z))
        ~~ map ((.) op) (map op x) <*> y <*> z
             ...(cong (\w => w <*> y <*> z) (functorComposition x op ((.) op)))
        ~~ map op (map op x <*> y) <*> z
             ...(cong (<*> z) (sym (mapApply op (map op x) y)))

    ||| 単位元を右から掛けても、値は変わらない
    0 rightNeutral : (x : f a) -> liftA2 op x (pure e) = x
    rightNeutral x =
      Calc $
        |~ map op x <*> pure e
        ~~ pure (\h => h e) <*> map op x
             ...(applicativeInterchange e (map op x))
        ~~ map (\h => h e) (map op x)
             ...(sym (applicativeMap (map op x) (\h => h e)))
        ~~ map (\u => u `op` e) x
             ...(sym (functorComposition x op (\h => h e)))
        ~~ x
             ...(functorIdentity _ (\_ => laws.rightNeutral) x)

    ||| 単位元を左から掛けても、値は変わらない
    0 leftNeutral : (x : f a) -> liftA2 op (pure e) x = x
    leftNeutral x =
      Calc $
        |~ map op (pure e) <*> x
        ~~ pure op <*> pure e <*> x
             ...(cong (<*> x) (applicativeMap (pure e) op))
        ~~ pure (e `op`) <*> x
             ...(cong (<*> x) (applicativeHomomorphism e op))
        ~~ map (e `op`) x
             ...(sym (applicativeMap x (e `op`)))
        ~~ x
             ...(functorIdentity _ (\_ => laws.leftNeutral) x)

------------------------------------------------------------
-- 列
------------------------------------------------------------

||| 列の関手の法則。どちらも contrib の Data.Vect.Properties の補題から求める
export
{k : Nat} -> VerifiedFunctor (Vect k) %search where
  functorIdentity g same x = trans (mapExtensional g id same x) (mapId x)
  functorComposition x g1 g2 = sym (mapFusion g2 g1 x)

||| 列の Applicative の法則。要素ごとに示す
export
{k : Nat} -> VerifiedApplicative (Vect k) where
  applicativeMap x g = mapIsApply x
    where
      ||| 列を関数で写すことは、関数を並べた列を要素ごとに使うことと同じである
      mapIsApply : {j : Nat} -> (xs : Vect j a) -> map g xs = zipWith Basics.apply (replicate j g) xs
      mapIsApply []        = Refl
      mapIsApply (v :: vs) = cong (g v ::) (mapIsApply vs)

  applicativeIdentity x = identity x
    where
      ||| 恒等写像を並べた列を要素ごとに使っても、列は変わらない
      identity : {j : Nat} -> (xs : Vect j a) -> zipWith Basics.apply (replicate j Prelude.id) xs = xs
      identity []        = Refl
      identity (v :: vs) = cong (v ::) (identity vs)

  applicativeComposition x g1 g2 = composition x g1 g2
    where
      ||| 関数の合成を並べた列を要素ごとに使うことは、2 つの関数の列を順に要素ごとに使うことと同じである
      composition : {j : Nat} -> (xs : Vect j a) -> (fs : Vect j (a -> b)) -> (gs : Vect j (b -> c)) ->
                    zipWith Basics.apply (zipWith Basics.apply (zipWith Basics.apply (replicate j (.)) gs) fs) xs =
                      zipWith Basics.apply gs (zipWith Basics.apply fs xs)
      composition []        []        []        = Refl
      composition (v :: vs) (h :: hs) (e :: es) = cong (e (h v) ::) (composition vs hs es)

  applicativeHomomorphism x g = homomorphism k
    where
      ||| 同じ関数を並べた列を、同じ値を並べた列に要素ごとに使うと、関数の値を並べた列になる
      homomorphism : (j : Nat) -> zipWith Basics.apply (replicate j g) (replicate j x) = replicate j (g x)
      homomorphism Z     = Refl
      homomorphism (S j) = cong (g x ::) (homomorphism j)

  applicativeInterchange x g = interchange g
    where
      ||| 関数の列を、同じ値を並べた列に要素ごとに使うことは、値に関数を使う写像を並べた列を関数の列に使うことと同じである
      interchange : {j : Nat} -> (gs : Vect j (a -> b)) ->
                    zipWith Basics.apply gs (replicate j x) = zipWith Basics.apply (replicate j (\h : (a -> b) => h x)) gs
      interchange []        = Refl
      interchange (h :: hs) = cong (h x ::) (interchange hs)

||| base の列の要素ごとの積 zipWith は、liftA2 と同じである
zipWithIsLiftA2 : {k : Nat} -> (g : a -> b -> c) -> (xs : Vect k a) -> (ys : Vect k b) ->
                  zipWith g xs ys = liftA2 g xs ys
zipWithIsLiftA2 g []        []        = Refl
zipWithIsLiftA2 g (v :: vs) (w :: ws) = cong (g v w ::) (zipWithIsLiftA2 g vs ws)

||| 要素の型の積がモノイドの法則を満たすなら、列の要素ごとの積もモノイドの法則を満たす
export
vectMonoid : {k : Nat} -> Prelude.Monoid a =>
             Algebra.Group.Monoid a Prelude.neutral (<+>) ->      -- 要素の型の積がモノイドの法則を満たすなら、
             Algebra.Group.Monoid (Vect k a) Prelude.neutral (<+>) -- 列の要素ごとの積もモノイドの法則を満たす
vectMonoid laws = MkMonoid (associative _ _ _) (rightNeutral _) (leftNeutral _)
  where
    ||| 列を持ち上げた積のモノイドの法則
    lifted : Algebra.Group.Monoid (Vect k a) (pure Prelude.neutral) (liftA2 (<+>))
    lifted = applicativeMonoid laws

    ||| 要素ごとの積は結合的である
    associative : (xs, ys, zs : Vect k a) -> xs <+> (ys <+> zs) = (xs <+> ys) <+> zs
    associative xs ys zs =
      Calc $
        |~ zipWith (<+>) xs (zipWith (<+>) ys zs)
        ~~ liftA2 (<+>) xs (zipWith (<+>) ys zs) ...(zipWithIsLiftA2 (<+>) xs _)
        ~~ liftA2 (<+>) xs (liftA2 (<+>) ys zs)  ...(cong (liftA2 (<+>) xs) (zipWithIsLiftA2 (<+>) ys zs))
        ~~ liftA2 (<+>) (liftA2 (<+>) xs ys) zs  ...(lifted.associative)
        ~~ liftA2 (<+>) (zipWith (<+>) xs ys) zs ...(cong (\w => liftA2 (<+>) w zs) (sym (zipWithIsLiftA2 (<+>) xs ys)))
        ~~ zipWith (<+>) (zipWith (<+>) xs ys) zs ...(sym (zipWithIsLiftA2 (<+>) _ zs))

    ||| 単位元だけを並べた列を右から掛けても、列は変わらない
    rightNeutral : (xs : Vect k a) -> xs <+> Prelude.neutral = xs
    rightNeutral xs = trans (zipWithIsLiftA2 (<+>) xs _) lifted.rightNeutral

    ||| 単位元だけを並べた列を左から掛けても、列は変わらない
    leftNeutral : (xs : Vect k a) -> Prelude.neutral <+> xs = xs
    leftNeutral xs = trans (zipWithIsLiftA2 (<+>) _ xs) lifted.leftNeutral
