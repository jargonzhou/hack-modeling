module I2PL.Dependent.LenIndexedLists

%default total

data Nat' : Type where
    Z' : Nat'
    S' : Nat' -> Nat'

public export
data Vect : (len : Nat) -> (a : Type) -> Type where
    Nil : Vect 0 a
    (::) : (x : a) -> (xs : Vect n a) -> Vect (S n) a

ex1 : Vect 0 Integer
ex1 = Nil

failing "Mismatch between: S ?n and 0."
    ex2 : Vect 0 Integer
    ex2 = [12]
{-
Error: While processing right hand side of ex2. Sorry, I can't find any elaboration which works. All errors:
If I2PL.Dependent.LenIndexedLists.(::): When unifying:
    Vect (S ?n) Integer
and:
    Vect 0 Integer
Mismatch between: S ?n and 0.
-}

ex3 : Vect 1 Integer
ex3 = [12]

--------------------------------------------------------------------------------
-- type indices v.s. type parameters
--------------------------------------------------------------------------------
data Indexed : Nat -> Type where
    I0 : Indexed 0
    I3 : Indexed 3
    I4 : String -> Indexed 4

fromIndexed : Indexed n -> a -> Vect n a
fromIndexed I0 va = []
fromIndexed I3 va = [va, va, va]
fromIndexed (I4 _) va = [va, va, va, va]

{-
I2PL.Dependent.LenIndexedLists> fromIndexed I0 42
[]
I2PL.Dependent.LenIndexedLists> fromIndexed I3 42
[42, 42, 42]
I2PL.Dependent.LenIndexedLists> fromIndexed (I4 "hello") 42
[42, 42, 42, 42]
-}

--------------------------------------------------------------------------------
-- length-preserving `map`
--------------------------------------------------------------------------------
mapVect : (a -> b) -> Vect n a -> Vect n b
mapVect _ Nil = Nil
mapVect f (x :: xs) = f x :: (mapVect f xs)

--------------------------------------------------------------------------------
-- zipping vectors
--------------------------------------------------------------------------------
export
zipWith : (a -> b -> c) -> Vect n a -> Vect n b -> Vect n c
zipWith f [] [] = []
zipWith f (x :: xs) (y :: ys) = f x y :: zipWith f xs ys

{- 
I2PL.Dependent.LenIndexedLists> zipWith (*) [1,2,3] [10,20,30]
[10, 40, 90]
I2PL.Dependent.LenIndexedLists> zipWith (\x,y => x ++ ": " ++ show y) ["The answer"] [42]
["The answer: 42"]
I2PL.Dependent.LenIndexedLists> zipWith (*) [1,2,3] [10,20]
Error: Sorry, I can't find any elaboration which works. All errors:
If Prelude.(::): When unifying:
    List ?a
and:
    Vect 0 ?c
Mismatch between: List ?a and Vect 0 ?c.

(Interactive):1:17--1:18
 1 | zipWith (*) [1,2,3] [10,20]
                     ^

If Prelude.Stream.(::): When unifying:
    Stream ?a
and:
    Vect 0 ?c
Mismatch between: Stream ?a and Vect 0 ?c.

(Interactive):1:17--1:18
 1 | zipWith (*) [1,2,3] [10,20]
                     ^

If I2PL.Dependent.LenIndexedLists.(::): When unifying:
    Vect (S ?n) ?c
and:
    Vect 0 ?c
Mismatch between: S ?n and 0.

(Interactive):1:17--1:18
 1 | zipWith (*) [1,2,3] [10,20]
                     ^
-}