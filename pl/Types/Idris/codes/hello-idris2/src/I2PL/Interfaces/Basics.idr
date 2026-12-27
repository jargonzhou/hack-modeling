module I2PL.Interfaces.Basics

{-
cmp : String -> String -> Ordering

lessThan' : String -> String -> Bool
lessThan' s1 s2 = LT == cmp s1 s2

greaterThan' : String -> String -> Bool
greaterThan' s1 s2 = GT == cmp s1 s2

minimum' : String -> String -> String
minimum' s1 s2 =
  case cmp s1 s2 of
    LT => s1
    _  => s2

maximum' : String -> String -> String
maximum' s1 s2 =
  case cmp s1 s2 of
    GT => s1
    _  => s2
-}

-- use HOF
minimumBy : (a -> a -> Ordering) -> a -> a -> a
minimumBy f a1 a2 =
  case f a1 a2 of
    LT => a1
    _  => a2

-- use inteface
public export 
interface Comp a where
    comp : a -> a -> Ordering

export
implementation Comp Bits8 where
    comp = compare

export 
implementation Comp Bits16 where
    comp = compare

export 
implementation Comp Integer where
    comp = compare

lessThan : Comp a => a -> a -> Bool
lessThan s1 s2 = LT == comp s1 s2

greaterThan : Comp a => a -> a -> Bool
greaterThan s1 s2 = GT == comp s1 s2

minimum : Comp a => a -> a -> a
minimum s1 s2 =
  case comp s1 s2 of
    LT => s1
    _  => s2

maximum : Comp a => a -> a -> a
maximum s1 s2 =
  case comp s1 s2 of
    GT => s1
    _  => s2

{- 
I2PL.Interfaces.Basics> lessThan 1 2
Error: Can't find an implementation for Comp Integer.

(Interactive):1:1--1:13
 1 | lessThan 1 2
     ^^^^^^^^^^^^

I2PL.Interfaces.Basics> :r
Loaded file src/I2PL/Interfaces/Basics.idr
I2PL.Interfaces.Basics> lessThan 1 2
True
I2PL.Interfaces.Basics> greaterThan 1 2
False
I2PL.Interfaces.Basics> minimum 1 2
1
I2PL.Interfaces.Basics> maximum 1 2
2
-}