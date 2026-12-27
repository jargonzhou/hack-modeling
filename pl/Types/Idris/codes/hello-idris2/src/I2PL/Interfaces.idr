module I2PL.Interfaces

%default total

namespace Bool
  export
  size : Bool -> Integer
  size True  = 1
  size False = 0

namespace Integer
  export
  size : Integer -> Integer
  size = id

namespace List
  export
  size : List a -> Integer
  size = cast . length

{- 
I2PL.Interfaces> size False
0
I2PL.Interfaces> size True
1
I2PL.Interfaces> size 2
2
I2PL.Interfaces> size [1,2,3]
3
-}