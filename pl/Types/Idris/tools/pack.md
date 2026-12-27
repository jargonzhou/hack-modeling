# pack
* https://github.com/stefan-hoeck/idris2-pack

> An Idris2 Package Manager with Curated Package Collections
>
> Pack is a simple package manager that makes use of curated collections of packages linked to a specific version and commit of Idris2, which are guaranteed to properly work together (otherwise, that's a bug in the package collection). This is similar to what stack for Haskell does: it avoids dependency hell by design.

Uage
```shell
# Creating a new library
pack new lib idris2-library

# Installing and removing libraries
pack install hedgehog
pack remove hedgehog

# Installing and removing applications
pack install-app katla
pack remove-app katla

# Updating Idris2, packages, and pack
pack switch latest
# update pack itself
pack update

# Building packages and running executables
pack build json.ipkg
pack typecheck elab-util.ipkg

pack run test.ipkg -n 50
pack run katla --help

# Starting an Idris REPL
pack repl
pack repl Test.idr
pack --with-ipkg rhone.ipkg repl src/Data/MSF.idr

# Further help
pack help
pack help update
```

# idris-pack-db
* https://github.com/stefan-hoeck/idris2-pack-db/blob/main/STATUS.md

# iPKG package description file
* https://idris2.readthedocs.io/en/latest/reference/packages.html

# See Also
