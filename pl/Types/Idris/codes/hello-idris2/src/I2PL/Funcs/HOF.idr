module I2PL.Funcs.HOF

import I2PL.Funcs.FuncComposition

export
isEven : Integer -> Bool
isEven n = mod n 2 == 0

export
testSquare : (Integer -> Bool) -> Integer -> Bool
testSquare fun n = fun (square n)

{- 
I2PL.Funcs.HOF> testSquare isEven 12
True
-}


twice : (Integer -> Integer) -> Integer -> Integer
twice f n = f (f n)

{- 
I2PL.Funcs.HOF> twice square 2
16
I2PL.Funcs.HOF> (twice . twice) square 2
65536
-}