module I2PL.Funcs.Operators

import I2PL.Funcs.HOF
import I2PL.Funcs.MultiArgs

infixr 4 >>>

(>>>) : (Bits8 -> Bits8) -> (Bits8 -> Bits8) -> Bits8 -> Bits8
f1 >>> f2 = f2 . f1

foo : Bits8 -> Bits8
foo n = 2 * n + 3

test : Bits8 -> Bits8
test = foo >>> foo >>> foo >>> foo

{-
- 2, 7, 17, 37, 77 
I2PL.Funcs.Operators> test (cast 2)
77
-}

-- partial apply
{-
I2PL.Funcs.Operators> testSquare (< 10) 5
False
I2PL.Funcs.Operators> testSquare (10 <) 5
True
-}

applyToTen : (Integer -> Integer) -> Integer
applyToTen f = f 10

{- 
I2PL.Funcs.Operators> applyToTen (* 2)
20
I2PL.Funcs.Operators> applyToTen (- 2)
Error: Can't find an implementation for Num (Integer -> Integer).

(Interactive):1:12--1:17
 1 | applyToTen (- 2)
                ^^^^^

I2PL.Funcs.Operators> applyToTen (\x => x - 2)
8
-}

-- infix notation for non-operators
infixl 8 `plus`
infixl 9 `mult`

plus : Integer -> Integer -> Integer
plus = (+)

mult : Integer -> Integer -> Integer
mult = (*)

arithTest : Integer
arithTest = 5 `plus` 10 `mult` 12

arithTest' : Integer
arithTest' = 5 + 10 * 12

{- 
I2PL.Funcs.Operators> arithTest
125
I2PL.Funcs.Operators> arithTest'
125
-}

--------------------------------------------------------------------------------
-- operators in Prelude
--
-- (.): function composition
-- (+) (*) (-) (/)
-- (==) (/=)
-- (<=) (>=) (<) (>)
-- ($): function application
--------------------------------------------------------------------------------
{- 
I2PL.Funcs.Operators> isTriple 3 4 (2 + 3 * 1)
True
I2PL.Funcs.Operators> isTriple 3 4 $ 2 + 3 * 1
True
-}