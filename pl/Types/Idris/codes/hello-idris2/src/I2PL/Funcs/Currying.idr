module I2PL.Funcs.Currying

import I2PL.Funcs.HOF
import I2PL.Funcs.MultiArgs

partialExample : Integer -> Bool
partialExample = isTriple 3 4

{- 
I2PL.Funcs.Currying> partialExample
isTriple 3 4
I2PL.Funcs.Currying> partialExample 5
True
-}