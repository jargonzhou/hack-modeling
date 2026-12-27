module I2PL.ADT.Generics

import I2PL.ADT.Enums

--------------------------------------------------------------------------------
-- Maybe
--------------------------------------------------------------------------------
total
readWeekday : String -> Maybe Weekday
readWeekday "Monday"    = Just Monday
readWeekday "Tuesday"   = Just Tuesday
readWeekday "Wednesday" = Just Wednesday
readWeekday "Thursday"  = Just Thursday
readWeekday "Friday"    = Just Friday
readWeekday "Saturday"  = Just Saturday
readWeekday "Sunday"    = Just Sunday
readWeekday _           = Nothing 

data Option a = Some a | None

total
readBool : String -> Option Bool
readBool "True" = Some True
readBool "False" = Some False
readBool _ = None

total
safeDiv : Integer -> Integer -> Option Integer
safeDiv n 0 = None
safeDiv n k = Some (n `div` k)

--------------------------------------------------------------------------------
-- Either
--------------------------------------------------------------------------------
total
readWeekdayV : String -> Either String Weekday
readWeekdayV "Monday"    = Right Monday
readWeekdayV "Tuesday"   = Right Tuesday
readWeekdayV "Wednesday" = Right Wednesday
readWeekdayV "Thursday"  = Right Thursday
readWeekdayV "Friday"    = Right Friday
readWeekdayV "Saturday"  = Right Saturday
readWeekdayV "Sunday"    = Right Sunday
readWeekdayV s           = Left ("Not a weekday: " ++ s)

--------------------------------------------------------------------------------
-- List
--------------------------------------------------------------------------------
total
ints : List Int64
ints = 1 :: 2 :: -3 :: Nil

total
ints2 : List Int64
ints2 = [1, 2, -3]

total
ints3 : List Int64
ints3 = []

total
intSum : List Integer -> Integer
intSum Nil = 0
intSum (n :: ns) = n + intSum ns

{- 
I2PL.ADT.Generics> intSum [7,5,9]
21
-}

--------------------------------------------------------------------------------
-- generic functions
--------------------------------------------------------------------------------
total
integerFromOption : Integer -> Option Integer -> Integer
integerFromOption _ (Some y) = y
integerFromOption x None = x

total
fromOption : a -> Option a -> a
fromOption _ (Some y) = y
fromOption x None = x

total
option : b -> (a -> b) -> Option a -> b
option _ f (Some y) = f y
option x _ None = x

total
handleBool : Option Bool -> String
handleBool = option "Not a boolean value." show

{- 
I2PL.ADT.Generics> handleBool $ Some False
"False"
I2PL.ADT.Generics> handleBool $ Some True
"True"
I2PL.ADT.Generics> handleBool $ None
"Not a boolean value."
-}