module I2PL.ADT.AltSyntax

-- GADT is an acronym for "generalized algebraic data type"
namespace GADT
  public export
  data Option : Type -> Type where
    Some : a -> Option a
    None : Option a

  public export
  data Validated : Type -> Type -> Type where
    Invalid : e -> Validated e a
    Valid   : a -> Validated e a

  public export
  data Seq : Type -> Type where
    Nil  : Seq a
    (::) : a -> Seq a -> Seq a

{- 
I2PL.ADT.AltSyntax> GADT.Some False
Some False
I2PL.ADT.AltSyntax> GADT.Nil
[]
I2PL.ADT.AltSyntax> GADT.Invalid "error"
Invalid "error"
-}