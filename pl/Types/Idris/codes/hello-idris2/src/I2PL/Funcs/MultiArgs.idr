module I2PL.Funcs.MultiArgs

export
isTriple : Integer -> Integer -> Integer -> Bool
isTriple x y z = x * x + y * y == z * z

{-
I2PL.Funcs.MultiArgs> isTriple 1 2 3
False
I2PL.Funcs.MultiArgs> isTriple 3 4 5
True
-}