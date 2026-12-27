# Tools of Idris

# Setup

Windows WSL
```shell
$ sudo apt update && sudo apt install -y chezscheme git make gcc libgmp-dev curl

# pack
$ bash -c "$(curl -fsSL https://raw.githubusercontent.com/stefan-hoeck/idris2-pack/main/install.bash)"
$ export PATH="$HOME/.pack/bin:$HOME/.idris2/bin:$PATH"

# Idris 2 Language Server
$ pack install-app idris2-lsp

# verify
$ idris2 --version
Idris 2, version 0.8.0-0f3cee3f0
$ which idris2-lsp
~/.local/bin/idris2-lsp
```

# Documentation
* https://idris-lang.org/pages/documentation.html
  * https://idris2.readthedocs.io/
  * https://github.com/idris-lang/Idris2/wiki
