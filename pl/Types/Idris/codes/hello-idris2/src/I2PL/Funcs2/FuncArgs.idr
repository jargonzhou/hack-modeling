module I2PL.Funcs2.FuncArgs

%default total

zipEitherWith : (a -> b -> c) -> Either e a -> Either e b -> Either e c
zipEitherWith f (Right va) (Right vb) = Right (f va vb)
zipEitherWith f (Left e)   _          = Left e
zipEitherWith f _          (Left e)   = Left e

{-
I2PL.Funcs2.FuncArgs> :ti zipEitherWith
I2PL.Funcs2.FuncArgs.zipEitherWith : {0 e : Type} -> {0 c : Type} -> {0 b : Type} -> {0 a : Type} ->
(a -> b -> c) -> Either e a -> Either e b -> Either e c
-}

--------------------------------------------------------------------------------
-- named arguments
--------------------------------------------------------------------------------
fromMaybe : (deflt : a) -> (ma : Maybe a) -> a
fromMaybe deflt Nothing = deflt
fromMaybe _    (Just x) = x

extractBool : Maybe Bool -> Bool
extractBool v = fromMaybe { ma = v, deflt = False }

extractBool2 : Maybe Bool -> Bool
extractBool2 = fromMaybe { deflt = False }

record Dragon where
  constructor MkDragon
  name      : String
  strength  : Nat
  hitPoints : Int16

gorgar : Dragon
gorgar = MkDragon { strength = 150, name = "Gorgar", hitPoints = 10000 }

-- dependently typed
IntOrString : Bool -> Type
IntOrString True  = Integer
IntOrString False = String
-- the result type of a function can depend on the value of one argument
intOrString : (v : Bool) -> IntOrString v
intOrString False = "I'm a String"
intOrString True  = 1000

--------------------------------------------------------------------------------
-- implicit arguments
--------------------------------------------------------------------------------
maybeToEither : {0 a : Type} -> Maybe a -> Either String a
maybeToEither Nothing  = Left "Nope"
maybeToEither (Just x) = Right x

-- Please remember, that the above is
-- equivalent to the following:
maybeToEither' : Maybe a -> Either String a
maybeToEither' Nothing  = Left "Nope"
maybeToEither' (Just x) = Right x

{- 
Loaded file src/I2PL/Funcs2/FuncArgs.idr
I2PL.Funcs2.FuncArgs> show (maybeToEither Nothing)
Error: Can't find an implementation for Show (Either String ?a).

(Interactive):1:1--1:29
 1 | show (maybeToEither Nothing)
     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^

I2PL.Funcs2.FuncArgs> show (maybeToEither {a = Int8} Nothing)
"Left \"Nope\""
I2PL.Funcs2.FuncArgs> show (the (Either String Int8) (maybeToEither Nothing))
"Left \"Nope\""

I2PL.Funcs2.FuncArgs> :ti the
Prelude.the : (0 a : Type) -> (1 _ : a) -> a
I2PL.Funcs2.FuncArgs> :ti id
Prelude.id : {0 a : Type} -> a -> a
-}

--------------------------------------------------------------------------------
-- quantities
-- QTT(quantitative type thoery): multiplicities
-- 
-- 0
-- 1
-- unrestricted
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- underscores
--------------------------------------------------------------------------------
isRight : Either a b -> Bool
isRight (Right _) = True
isRight _         = False

isRight' : Either _ _ -> Bool
isRight' (Right _) = True
isRight' _         = False

zipEitherWith'' :  {0 a : _}
                -> {0 b : _}
                -> {0 c : _}
                -> {0 e : _}
                -> (a -> b -> c)
                -> Either e a
                -> Either e b
                -> Either e c

foo : Integer -> String
foo n = show (the (Either String Integer) (Right n))

foo' : Integer -> String
foo' n = show (the (_ String _) (Right n))

{-
I2PL.Funcs2.FuncArgs> foo 2
"Right 2"
I2PL.Funcs2.FuncArgs> foo' 2
"Right 2"
-}