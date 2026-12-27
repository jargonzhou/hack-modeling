module I2PL.Funcs2.LetBindings

-- let bindinds and local definitions

--------------------------------------------------------------------------------
-- 1. arithmetic mean and standard deviation
--------------------------------------------------------------------------------

square : Double -> Double
square n = n * n

record Stats where
    constructor MkStats
    mean : Double
    variance : Double
    deviation : Double

stats : List Double -> Stats
stats xs =
    let len := cast (length xs)
        mean := sum xs / len
        variance := sum (map (\x => square (x - mean)) xs) / len
    in MkStats mean variance (sqrt variance)
{- 
I2PL.Funcs2.LetBindings> stats [2,4,4,4,5,5,7,9]
MkStats 5.0 4.0 2.0
-}

--------------------------------------------------------------------------------
-- simulating a simple web server
--------------------------------------------------------------------------------

record Artist where
  constructor MkArtist
  name : String

record Album where
  constructor MkAlbum
  name   : String
  artist : Artist

record Email where
  constructor MkEmail
  value : String

record Password where
  constructor MkPassword
  value : String

record User where
  constructor MkUser
  name     : String
  email    : Email
  password : Password
  albums   : List Album

Eq Artist where (==) = (==) `on` name

Eq Email where (==) = (==) `on` value

Eq Password where (==) = (==) `on` value

Eq Album where (==) = (==) `on` \a => (a.name, a.artist)

{-
I2PL.Funcs2.LetBindings> :t on
Prelude.on : (b -> b -> c) -> (a -> b) -> a -> a -> c
-}

record Credentials where
  constructor MkCredentials
  email    : Email
  password : Password

record Request where
  constructor MkRequest
  credentials : Credentials
  album       : Album

data Response : Type where
  UnknownUser     : Email -> Response
  InvalidPassword : Response
  AccessDenied    : Email -> Album -> Response
  Success         : Album -> Response

DB : Type
DB = List User

handleRequest : DB -> Request -> Response
handleRequest db (MkRequest (MkCredentials email pw) album) =
  case lookupUser db of
    Just (MkUser _ _ password albums)  =>
      if password == pw then lookupAlbum albums else InvalidPassword

    Nothing => UnknownUser email

  -- where: local functions
  where lookupUser : List User -> Maybe User
        lookupUser []        = Nothing
        lookupUser (x :: xs) = if x.email == email then Just x else lookupUser xs

        lookupAlbum : List Album -> Response
        lookupAlbum []        = AccessDenied email album
        lookupAlbum (x :: xs) =  if x == album then Success album else lookupAlbum xs

handleRequest' : DB -> Request -> Response
handleRequest' db (MkRequest (MkCredentials email pw) album) =
  -- let: local definitions
  let lookupUser : List User -> Maybe User
      lookupUser []        = Nothing
      lookupUser (x :: xs) =
        if x.email == email then Just x else lookupUser xs

      lookupAlbum : List Album -> Response
      lookupAlbum []        = AccessDenied email album
      lookupAlbum (x :: xs) =
        if x == album then Success album else lookupAlbum xs

   in case lookupUser db of
        Just (MkUser _ _ password albums)  =>
          if password == pw then lookupAlbum albums else InvalidPassword

        Nothing => UnknownUser email
