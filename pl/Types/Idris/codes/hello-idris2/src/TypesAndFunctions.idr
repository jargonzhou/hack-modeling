module TypesAndFunctions

--------------------------------------------------------------------------------
-- Primitive Types
--------------------------------------------------------------------------------
x : Int
x = 94

foo : String
foo = "Sausage machine"

bar : Char
bar = 'Z'

quux : Bool
quux = False

--------------------------------------------------------------------------------
-- Data Types
--------------------------------------------------------------------------------
data MyNat = Z | S MyNat                   -- Natural numbers: zero and successor
data MyList a = Nil | (::) a (MyList a)    -- Polymorhpic lists

-- infixr 10 ::

--------------------------------------------------------------------------------
-- Functions
--------------------------------------------------------------------------------
myPlus : Nat -> Nat -> Nat
myPlus Z y = y
myPlus (S k) y = S (myPlus k y)

myMult : Nat -> Nat -> Nat
myMult Z y = Z
myMult (S k) y = myPlus y (myMult k y)

--------------------------------------------------------------------------------
-- where clause
--------------------------------------------------------------------------------
myReverse : List a -> List a
myReverse xs = revAcc [] xs where
    revAcc : List a -> List a -> List a
    revAcc acc [] = acc
    revAcc acc (x :: xs) = revAcc (x :: acc) xs

-- case of
-- if then else
fooF : Int -> Int
fooF x = case isLT of
            Yes => x * 2
            No => x * 4
    where
        data MyLT = Yes | No

        isLT : MyLT
        isLT = if x < 20 then Yes else No

even : Nat -> Bool
even Z = True
even (S k) = odd k where
    odd : Nat -> Bool
    odd Z = False
    odd (S k) = even k

test : List Nat
test = [c (S 1), c Z, d (S Z)]
    where c : Nat -> Nat
          c x = 42 + x

          d : Nat -> Nat
          d y = c (y + 1 + z y)
                where z : Nat -> Nat
                      z w = y + w