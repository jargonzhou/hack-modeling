# Tools of Lua

# Installation

```shell
$ make all test
$ sudo make all install
cd src && mkdir -p /usr/local/bin /usr/local/include /usr/local/lib /usr/local/man/man1 /usr/local/share/lua/5.5 /usr/local/lib/lua/5.5
cd src && install -p -m 0755 lua luac /usr/local/bin
cd src && install -p -m 0644 lua.h luaconf.h lualib.h lauxlib.h lua.hpp /usr/local/include
cd src && install -p -m 0644 liblua.a /usr/local/lib
cd doc && install -p -m 0644 lua.1 luac.1 /usr/local/man/man1
$ which lua
/usr/local/bin/lua
$ lua -v
Lua 5.5.1  Copyright (C) 1994-2026 Lua.org, PUC-Rio
```

# LuaRocks
* https://luarocks.org/
* CLI: https://github.com/luarocks/luarocks/blob/main/docs/luarocks.md

```shell
$ sudo luarocks install luasocket
$ lua
> require "socket"
table: 0x5a4ee6406b90   /usr/local/share/lua/5.5/socket.lua
$ luarocks list

Rocks installed for Lua 5.5
---------------------------

luasocket
   3.1.0-1 (installed) - /usr/local/lib/luarocks/rocks-5.5
```

# Dev

## NeoVim

```shell
# build-essential, liblua5.5-dev
#   Provides gcc and C header files (lua.h, lauxlib.h) required to compile Lua C modules (.so) and native LuaRocks packages.
# lua5.5, liblua5.5-dev
#   Gives you standalone Lua 5.4/5.5 for CLI/library projects alongside luajit to match Neovim’s exact embedded runtime.
# tree-sitter-cli
#   Required by the latest nvim-treesitter (main branch) to compile syntax grammar parsers locally without EACCES errors.
sudo apt update && sudo apt install -y build-essential unzip curl git libreadline-dev \
  lua5.5 liblua5.5-dev luajit luarocks tree-sitter-cli
# Installs the standard static linter and unit-testing framework for standalone Lua projects.
sudo luarocks install luacheck
sudo luarocks install busted
```


`~/.config/nvim/init.vim`
```vim
call plug#begin()

" Lua
" LSP & Tool Management
Plug 'williamboman/mason.nvim'
Plug 'williamboman/mason-lspconfig.nvim'
"Plug 'neovim/nvim-lspconfig'
Plug 'folke/lazydev.nvim'
" Autocompletion & Snippets
Plug 'hrsh7th/nvim-cmp'
Plug 'hrsh7th/cmp-nvim-lsp'
Plug 'hrsh7th/cmp-buffer'
Plug 'hrsh7th/cmp-path'
Plug 'L3MON4D3/LuaSnip'
Plug 'saadparwaiz1/cmp_luasnip'
" Formatting & Syntax
Plug 'stevearc/conform.nvim'
Plug 'nvim-treesitter/nvim-treesitter', {'do': ':TSUpdate'}

call plug#end()

" Lua Dev
lua require('plugins.lua_dev')
```

`~/.config/nvim/lua/plugins/lua_dev.lua`
```lua
-- 1. Inject Neovim & libuv (vim.uv) LuaCATS type definitions into lua_ls
require("lazydev").setup({
  library = { { path = "${3rd}/luv/library", words = { "vim%.uv" } } },
})
-- 2. Configure popup autocompletion (nvim-cmp) and snippet expansion (LuaSnip)
local cmp = require("cmp")
local luasnip = require("luasnip")
cmp.setup({
  snippet = { expand = function(args) luasnip.lsp_expand(args.body) end },
  mapping = cmp.mapping.preset.insert({
    ["<C-Space>"] = cmp.mapping.complete(),
    ["<CR>"] = cmp.mapping.confirm({ select = true }),
    ["<Tab>"] = cmp.mapping(function(fallback)
      if cmp.visible() then cmp.select_next_item()
      elseif luasnip.expand_or_jumpable() then luasnip.expand_or_jump()
      else fallback() end
    end, { "i", "s" }),
    ["<S-Tab>"] = cmp.mapping(function(fallback)
      if cmp.visible() then cmp.select_prev_item()
      elseif luasnip.jumpable(-1) then luasnip.jump(-1)
      else fallback() end
    end, { "i", "s" }),
  }),
  sources = cmp.config.sources({
    { name = "lazydev", group_index = 0 },
    { name = "nvim_lsp" },
    { name = "luasnip" },
  }, {
    { name = "buffer" },
    { name = "path" },
  }),
})
-- 3. Initialize Mason (adds mason/bin to Neovim PATH) & auto-install lua_ls
require("mason").setup()
require("mason-lspconfig").setup({ ensure_installed = { "lua_ls" } })
-- 4. Configure & enable lua_ls with nvim-cmp capabilities (Neovim 0.11+ API)
vim.lsp.config("lua_ls", {
  capabilities = require("cmp_nvim_lsp").default_capabilities(),
  settings = {
    Lua = {
      runtime = { version = "LuaJIT" },
      diagnostics = { disable = { "missing-fields" } },
      workspace = { checkThirdParty = false },
      telemetry = { enable = false },
    },
  },
})
vim.lsp.enable("lua_ls")
-- 5. Format Lua files automatically on save using StyLua
require("conform").setup({
  formatters_by_ft = { lua = { "stylua" } },
  format_on_save = { timeout_ms = 500, lsp_fallback = true },
})
-- 6. Install & enable Tree-sitter syntax highlighting (new 'main' branch API)
require("nvim-treesitter").install({ "lua", "luadoc", "query", "vim", "vimdoc" })
vim.api.nvim_create_autocmd("FileType", {
  pattern = { "lua", "query", "vim", "help" },
  callback = function()
    vim.treesitter.start()
  end,
})
```

1. `:PlugInstall` — downloads all declared plugins into ~/.local/share/nvim/plugged.
2. `:MasonInstall stylua` — installs the stylua formatter binary (lua_ls installs automatically via ensure_installed).
3. `:TSUpdate` — compiles and updates the Lua/LuaDoc/Vimdoc Tree-sitter parsers.
4. `:checkhealth vim.lsp` — verifies that lua_ls attaches cleanly when opening any .lua file.
