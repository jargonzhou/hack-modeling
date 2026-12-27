module I2PL.Funcs.Lambda

import I2PL.Funcs.HOF

someTest: Integer -> Bool
someTest n = n >= 3 || n <= 10

{- 
I2PL.Funcs.Lambda> testSquare someTest 100
True
I2PL.Funcs.Lambda> testSquare someTest 100
True
-}

someTest' : Integer -> Bool
someTest' = \n => n >= 3 || n <= 10
