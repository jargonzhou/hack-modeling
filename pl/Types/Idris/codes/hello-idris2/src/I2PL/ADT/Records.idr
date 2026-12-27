module I2PL.ADT.Records

import I2PL.ADT.Enums
import I2PL.ADT.SumTypes

record User where
    constructor MkUser
    name : String
    title : Title
    age : Bits8

total
agentY : User
agentY = MkUser "Y" (Other "Agent") 51

total
drNo : User
drNo = MkUser "No" dr 73

total
greetUser : User -> String
greetUser (MkUser n t _) = greet t n

failing "Mismatch between: String and Title"
    greetUser' : User -> String
    greetUser' (MkUser n t _) = greet n t

-- named arguments
total
greetUser' : User -> String
greetUser' (MkUser {name = n, title = t, age = _}) = greet t n

total
greetUser'' : User -> String
greetUser'' (MkUser {age = _, title = t, name = n}) = greet t n


-- syntactic sugar
total
incAge : User -> User
incAge (MkUser name title age) = MkUser name title (age + 1)
-- :=
total
incAge2 : User -> User
incAge2 u = {age := u.age + 1} u
-- $=
total
incAge3 : User -> User
incAge3 u = { age $= (+ 1) } u

total
incAge4 : User -> User
incAge4 u = { age $= \x => x + 1 } u

total
incAge5 : User -> User
incAge5 = { age $= (+ 1) }

{- 
I2PL.ADT.Records> incAge5 drNo
MkUser "No" (Other "Dr.") 74
-}

total
drNoJunior : User
drNoJunior = { name $= (++ " Jr."), title := Mr, age := 17 } drNo


--------------------------------------------------------------------------------
-- tuples
--------------------------------------------------------------------------------
-- Pair

total
weekdayAndBool : Weekday -> Bool -> Pair Weekday Bool
weekdayAndBool wd b = MkPair wd b

total
weekdayAndBool' : Weekday -> Bool -> Pair Weekday Bool
weekdayAndBool' wd b = (wd, b)

-- nested tuples
total
triple : Pair Bool (Pair Weekday String)
triple = MkPair False (Friday, "foo")

total
triple2 : (Bool, Weekday, String)
triple2 = (False, Friday, "foo")

-- as patterns
total
baz : (Bool, Weekday, String) -> (Nat,Bool,Weekday,String)
baz t@(_,_,s) = (length s, t)