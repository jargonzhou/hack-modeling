module I2PL.Interfaces.More

import I2PL.Interfaces.Basics

--------------------------------------------------------------------------------
-- extending interfaces
--------------------------------------------------------------------------------
public export 
interface Concat a where
    concat : a -> a -> a

export
implementation Concat String where
    concat = (++)

public export 
interface Concat a => Empty a where
    empty : a

export
implementation Empty String where
    empty = ""

concatListE : Empty a => List a -> a
concatListE [] = empty
concatListE (x :: xs) = concat x (concatListE xs)

{- 
I2PL.Interfaces.More> concatListE (the (List String) Nil)
""
I2PL.Interfaces.More> concatListE ["1", "a"]
"1a"
-}

--------------------------------------------------------------------------------
-- constrained implementations
--------------------------------------------------------------------------------
implementation Comp a => Comp (Maybe a) where
    comp Nothing Nothing = EQ
    comp (Just _) Nothing = GT
    comp Nothing (Just _) = LT
    comp (Just x) (Just y) = comp x y

maxTest : Maybe Bits8 -> Ordering
maxTest = comp (Just 12)

{- 
I2PL.Interfaces.More> maxTest (Just (the Bits8 11))
GT
I2PL.Interfaces.More> maxTest Nothing
GT
I2PL.Interfaces.More> maxTest (Just (the Bits8 12))
EQ
I2PL.Interfaces.More> maxTest (Just (the Bits8 13))
LT
-}

--------------------------------------------------------------------------------
-- default implementations
--------------------------------------------------------------------------------
interface Equals a where
    eq : a -> a -> Bool

    neq : a -> a -> Bool
    neq a1 a2 = not (eq a1 a2)

Equals String where
    eq = (==)

{- 
I2PL.Interfaces.More> neq "abc" "abcd"
True
I2PL.Interfaces.More> neq "abc" "abc"
False
-}

Equals Bool where
  eq True True   = True
  eq False False = True
  eq _ _         = False

  neq True  False = True
  neq False True  = True
  neq _ _         = False

{-
I2PL.Interfaces.More> eq True True
True
I2PL.Interfaces.More> eq True False
False
I2PL.Interfaces.More> neq True True
False
I2PL.Interfaces.More> neq True False
True
-}
