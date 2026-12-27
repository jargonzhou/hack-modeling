module I2PL.Funcs2.Holes

%default total

--------------------------------------------------------------------------------
-- ?
--------------------------------------------------------------------------------
traverseEither :  Semigroup e
               => (a -> Either e b)
               -> List a
               -> Either e (List b)

-- traverseEither fun as = ?impl
{- 
I2PL.Funcs2.Holes> :m
1 hole: I2PL.Funcs2.Holes.impl : Either e (List b)
I2PL.Funcs2.Holes> :t impl
 0 b : Type
 0 a : Type
 0 e : Type
   as : List a
   fun : a -> Either e b
------------------------------
impl : Either e (List b)
-}

-- traverseEither fun [] = ?impl_0
-- traverseEither fun (x :: xs) = ?impl_1
{- 
I2PL.Funcs2.Holes> :t impl_0
 0 b : Type
 0 a : Type
 0 e : Type
   fun : a -> Either e b
------------------------------
impl_0 : Either e (List b)
I2PL.Funcs2.Holes> :t impl_1
 0 b : Type
 0 a : Type
 0 e : Type
   x : a
   xs : List a
   fun : a -> Either e b
------------------------------
impl_1 : Either e (List b)
-}

-- traverseEither fun [] = Right []
-- traverseEither fun (x :: xs) =
--     case (fun x, traverseEither fun xs) of
--         p => ?impl_2
{-
I2PL.Funcs2.Holes> :t impl_2
 0 b : Type
 0 a : Type
 0 e : Type
   xs : List a
   fun : a -> Either e b
   x : a
   p : (Either e b, Either e (List b))
------------------------------
impl_2 : Either e (List b)
-}

-- traverseEither fun [] = Right []
-- traverseEither fun (x :: xs) =
--     case (fun x, traverseEither fun xs) of
--         (Left y, Left z) => ?impl_3
--         (Left y, Right _) => ?impl_4
--         (Right _, Left z) => ?impl_5
--         (Right y, Right z) => ?impl_6
{- 
I2PL.Funcs2.Holes> :t impl_3
 0 b : Type
 0 a : Type
 0 e : Type
   xs : List a
   fun : a -> Either e b
   x : a
   y : e
   z : e
------------------------------
impl_3 : Either e (List b)
-}

traverseEither fun [] = Right []
traverseEither fun (x :: xs) =
    case (fun x, traverseEither fun xs) of
        (Left y, Left z) => Left (y <+> z)
        (Left y, Right _) => Left y
        (Right _, Left z) => Left z
        (Right y, Right z) => Right (y :: z)

data Nucleobase = Adenine | Cytosine | Guanine | Thymine

readNucleobase : Char -> Either (List String) Nucleobase
readNucleobase 'A' = Right Adenine
readNucleobase 'C' = Right Cytosine
readNucleobase 'G' = Right Guanine
readNucleobase 'T' = Right Thymine
readNucleobase c   = Left ["Unknown nucleobase: " ++ show c]

DNA : Type
DNA = List Nucleobase

readDNA : String -> Either (List String) DNA
readDNA = traverseEither readNucleobase . unpack

{- 
I2PL.Funcs2.Holes> readDNA "CGTTA"
Right [Cytosine, Guanine, Thymine, Thymine, Adenine]
I2PL.Funcs2.Holes> readDNA "CGFTAQ"
Left ["Unknown nucleobase: 'F'", "Unknown nucleobase: 'Q'"]
-}

--------------------------------------------------------------------------------
-- interactive editing
--------------------------------------------------------------------------------
