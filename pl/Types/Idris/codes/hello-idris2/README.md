# hello-idris2

```shell
$ pack new bin hello-idris2
[ info ] Using package collection nightly-261221
[ info ] Created app package 'hello-idris2'

$ pack repl
Main> :l "src/Main.idr"
Loaded file src/Main.idr
Main> :exec main
Hello from Idris2!
Main> :q
Bye for now!

$ pack exec src/Main.idr 
Hello from Idris2!
$ pack run hello-idris2.ipkg 
Hello from Idris2!
$ pack --with-ipkg hello-idris2.ipkg repl src/Main.idr
Main> :exec main
Hello from Idris2!
```

run tests:
```shell
$ pack run test/test.ipkg 
Test successful!
```

# A Crash Course in Idris 2
* https://idris2.readthedocs.io/en/latest/tutorial/index.html

- [](./src/TypesAndFunctions.idr)

# The Idris 2 Programming Language
* https://idris-community.github.io/idris2-tutorial/

```shell
$ pack --rlwrap --with-ipkg hello-idris2.ipkg repl 
Main> :l "src/I2PL/FirstIdrisProgram.idr"
Loaded file src/I2PL/FirstIdrisProgram.idr
I2PL.FirstIdrisProgram> :exec main
Hello Idris2!
```

- [](./src/I2PL/FirstIdrisProgram.idr)
- [](./src/I2PL/ShapeOfADef.idr)
- Funcs
  - [](./src/I2PL/Funcs/MultiArgs.idr)
  - [](./src/I2PL/Funcs/FuncComposition.idr)
  - [](./src/I2PL/Funcs/HOF.idr)
  - [](./src/I2PL/Funcs/Currying.idr)
  - [](./src/I2PL/Funcs/Lambda.idr)
  - [](./src/I2PL/Funcs/Operators.idr)
- ADT
  - [](./src/I2PL/ADT/Enums.idr)
  - [](./src/I2PL/ADT/SumTypes.idr)
  - [](./src/I2PL/ADT/Records.idr)
  - [](./src/I2PL/ADT/Generics.idr)
  - [](./src/I2PL/ADT/AltSyntax.idr)
- Interfaces
  - [](./src/I2PL/Interfaces.idr)
  - [](./src/I2PL/Interfaces/Basics.idr)
  - [](./src/I2PL/Interfaces/More.idr)
  - [](./src/I2PL/Interfaces/Prelude.idr)
- Funcs2
  - [](./src/I2PL/Funcs2/LetBindings.idr)
  - [](./src/I2PL/Funcs2/FuncArgs.idr)
  - [](./src/I2PL/Funcs2/Holes.idr)
- Dependent
