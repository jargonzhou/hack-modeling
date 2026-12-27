module I2PL.Funcs.FuncComposition

export
square : Integer -> Integer
square n = n * n

times2 : Integer -> Integer
times2 n = 2 * n

-- dot operator
squareTimes2 : Integer -> Integer
squareTimes2 = times2 . square

squareTimes2' : Integer -> Integer
squareTimes2' n = times2 (square n)

private infixr 9 <.>
(<.>) : (b -> c) -> (a -> b) -> a -> c
f <.> g = \x => (f (g x)) -- lambda function

squareTimes2'' : Integer -> Integer
squareTimes2'' = times2 <.> square

dotChain : Integer -> String
dotChain = reverse . show . square . square . times2 . times2

{- 
I2PL.Funcs.FuncComposition> dotChain 2
"6904"
-}