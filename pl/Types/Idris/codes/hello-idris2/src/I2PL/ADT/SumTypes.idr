module I2PL.ADT.SumTypes

public export
data Title = Mr | Mrs | Other String

public export
total
dr : Title
dr = Other "Dr."

export
total
showTitle : Title -> String
showTitle Mr = "Mr."
showTitle Mrs = "Mrs."
showTitle (Other x) = x

export
total
greet : Title -> String -> String
greet t name = "Hello, " ++ showTitle t ++ " " ++ name ++ "!"

{- 
I2PL.ADT.SumTypes> greet dr "Hock"
"Hello, Dr. Hock!"
I2PL.ADT.SumTypes> greet Mrs "Smith"
"Hello, Mrs. Smith!"
-}

data Credentials = Password String Bits64 | Key String String

total
login : Credentials -> String
login (Password "Anderson" 6665443) = greet Mr "Anderson"
login (Key "Y" "xyz") = greet (Other "Agent") "Y"
login _ = "Access denied!"

{- 
I2PL.ADT.SumTypes> login (Password "Anderson" 6665443)
"Hello, Mr. Anderson!"
I2PL.ADT.SumTypes> login (Key "Y" "xyz")
"Hello, Agent Y!"
I2PL.ADT.SumTypes> login (Key "Y" "foo")
"Access denied!"
-}