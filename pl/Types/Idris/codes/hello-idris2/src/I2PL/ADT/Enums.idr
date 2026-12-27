module I2PL.ADT.Enums

public export
data Weekday = Monday
             | Tuesday
             | Wednesday
             | Thursday
             | Friday
             | Saturday
             | Sunday

--------------------------------------------------------------------------------
-- pattern matching
--------------------------------------------------------------------------------

total
next : Weekday -> Weekday
next Monday    = Tuesday
next Tuesday   = Wednesday
next Wednesday = Thursday
next Thursday  = Friday
next Friday    = Saturday
next Saturday  = Sunday
next Sunday    = Monday

-- catch-all patterns
export
total
isWeekend : Weekday -> Bool
isWeekend Saturday = True
isWeekend Sunday   = True
isWeekend _        = False

total
eqWeekday : Weekday -> Weekday -> Bool
eqWeekday Monday Monday        = True
eqWeekday Tuesday Tuesday      = True
eqWeekday Wednesday Wednesday  = True
eqWeekday Thursday Thursday    = True
eqWeekday Friday Friday        = True
eqWeekday Saturday Saturday    = True
eqWeekday Sunday Sunday        = True
eqWeekday _ _                  = False

--------------------------------------------------------------------------------
-- enum types in Prelude
--
-- Bool
-- Ordering
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- case expressions
--------------------------------------------------------------------------------
total
maxBits8 : Bits8 -> Bits8 -> Bits8
maxBits8 x y =
    case compare x y of
        LT => y
        _ => x

-- if then else
total
maxBits8' : Bits8 -> Bits8 -> Bits8
maxBits8' x y = if compare x y == LT then y else x

