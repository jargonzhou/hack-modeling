# NeoVim
* https://neovim.io/

> Neovim is a refactor, and sometimes redactor, in the tradition of Vim (which itself derives from Stevie). It is not a rewrite but a continuation and extension of Vim. Many clones and derivatives exist, some very clever—but none are Vim.

```shell
:echo stdpath("config")
:echo stdpath("data")
```

plugin manager
- https://github.com/folke/lazy.nvim

Lua
- https://neovim.io/doc/user/lua-guide/

# Dev Idris
* https://github.com/idris-community/idris2-nvim

`~/.config/nvim/init.vim`
```vim
call plug#begin()
" Idris2
Plug 'neovim/nvim-lspconfig'
Plug 'MunifTanjim/nui.nvim'
Plug 'ShinKage/idris2-nvim'
call plug#end()

lua require("plugins.idris2")
```

`~/.config/nvim/lua/plugins/idris2.lua`
```lua
local idris2 = require("idris2")
local code_action = require("idris2.code_action")
local hover = require("idris2.hover")
local repl = require("idris2.repl")
  
idris2.setup({
  client = {
    hover = {
      use_split = true,          -- Open hovers in a persistent split instead of a popup
      split_size = "30%",
      split_position = "bottom", -- "bottom", "top", "left", or "right"
      with_history = false,
      use_as_popup = false,
    },
  },
  code_action_post_hook = function()
    vim.cmd("silent write")
  end,
  autostart_semantic = true,
  use_default_semantic_hl_groups = true,
  server = {
    on_attach = function(_, bufnr)
      local opts = { buffer = bufnr, silent = true }
      vim.keymap.set("n", "<LocalLeader>t", hover.hover, vim.tbl_extend("force", opts, { desc = "Idris2: Inspect Type" }))
      vim.keymap.set("n", "<LocalLeader>T", hover.close_split, vim.tbl_extend("force", opts, { desc = "Idris2: Close Type Split" }))
  
      vim.keymap.set("n", "<LocalLeader>c", code_action.case_split, vim.tbl_extend("force", opts, { desc = "Idris2: Case Split" }))
      vim.keymap.set("n", "<LocalLeader>a", code_action.add_clause, vim.tbl_extend("force", opts, { desc = "Idris2: Add Clause" }))
      vim.keymap.set("n", "<LocalLeader>s", code_action.expr_search, vim.tbl_extend("force", opts, { desc = "Idris2: Expr Search" }))
      vim.keymap.set("n", "<LocalLeader>g", code_action.generate_def, vim.tbl_extend("force", opts, { desc = "Idris2: Generate Def" }))
      vim.keymap.set("n", "<LocalLeader>l", code_action.make_lemma, vim.tbl_extend("force", opts, { desc = "Idris2: Make Lemma" }))
      vim.keymap.set("n", "<LocalLeader>w", code_action.make_with, vim.tbl_extend("force", opts, { desc = "Idris2: Make With" }))
      vim.keymap.set("n", "<LocalLeader>e", repl.evaluate, vim.tbl_extend("force", opts, { desc = "Idris2: Evaluate" }))
    end,
  },
})
```


# See Also
