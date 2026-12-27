module I2PL.ShapeOfADef

maxBits8 : Bits8
maxBits8 = 255

distanceToMax : Bits8 -> Bits8
distanceToMax n = maxBits8 - n

square : Integer -> Integer
square n = n * n

{-
I2PL.ShapeOfADef> square maxBits8
Error: When unifying:
    Bits8
and:
    Integer
Mismatch between: Bits8 and Integer.

(Interactive):1:8--1:16
 1 | square maxBits8
            ^^^^^^^^

I2PL.ShapeOfADef> square (cast maxBits8)
65025
I2PL.ShapeOfADef> maxBits8 * maxBits8
1
-}