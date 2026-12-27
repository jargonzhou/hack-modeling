# Vim
* https://www.vim.org/

> Vim - the ubiquitous text editor
> Vim is a highly configurable text editor built to make creating and changing any kind of text very efficient. It is included as "vi" with most UNIX systems and with Apple OS X.
> 
> Vim is rock stable and is continuously being developed to become even better. Among its features are:
> - persistent, multi-level undo tree
> - extensive plugin system
> - support for hundreds of programming languages and file formats
> - powerful search and replace
> - integrates with many tools


cheat-sheet
- https://github.com/chloneda/vim-cheatsheet
- https://vim.rtorr.com/
- https://devhints.io/vim

colorscheme
- plugin: vimscripts/ScrollColors
- https://vimcolorschemes.com/i/top
- https://github.com/morhetz/gruvbox

workspace
- buffer, window, tab, fold
- status line: 
	- https://github.com/powerline/powerline - Python
	- https://github.com/vim-airline/vim-airline

modes
- 1. normal
- 2. command-line and ex: `:`, search `/` `?`. `Q`
- 3. insert: `-- INSERT --`
- 4. visual and select: `-- VISUAL --`
- 5. replace and viertual replace: `-- REPLACE --`
- 6. terminal: `:terminal`/`:term`
- 7. operator-pending

navigation
- movement
- jump into insert mode
- search: `/` `?` `:grep` `:vimgrep`
- search and replace: `:s/<find-this>/<replace-with-this>[/gceiI]`
- arglist: operations across files `:arg` `:argdo` `:args`
- text objects
- https://github.com/easymotion/vim-easymotion

register
- copy/yank, paste
undo tree
- https://github.com/mbbill/undotree
- https://github.com/sjl/gundo.vim.git
- https://github.com/simnalamburt/vim-mundo

configuration
- remapping commands: `:map` `:noremap`
- leader key: `\`
- plugins: `:help <plugin-name>`
- global variables: `g:` prefix

file tree
- Netrw `:Ex`
- `:e` with wildmenu: `set wildmenu`
- https://github.com/scrooloose/nerdtree
- https://github.com/tpope/vim-vinegar
- https://github.com/ctrlpvim/ctrlp.vim

plugins management
- https://github.com/junegunn/vim-plug
- vim packages `.vim/pack`
- https://github.com/tpope/vim-pathogen - `runtimepath` manager
- https://github.com/VundleVim/Vundle.vim

```shell
:echo join(split(&runtimepath, ','), "\n")
```

vim-plug
```shell
curl -fLo ~/.vim/autoload/plug.vim --create-dirs \
    https://raw.githubusercontent.com/junegunn/vim-plug/master/plug.vim
    
:PlugInstall
:PlugUpdate
:PlugClean
:PlugUpgrade
```

dev
- code autocomplete
	- built-in: `C-n` `C-p`
	- https://github.com/ycm-core/YouCompleteMe
- ctags for windows: https://github.com/universal-ctags/ctags-win32
	- `C-]` to tag definition,`C-t` back tag stack,`:tn` next/`:tp` previous/`:ts` select
- git: https://github.com/tpope/vim-fugitive
- vimdiff: `vim -d`
- quickfix window: `:make` `:grep`
	- `:copen`
- location list: `:lmake` `:lgrep`
- build: `:compiler` `:make`
- test runner: https://github.com/janko-m/vim-test
- linter
	- https://github.com/dense-analysis/ale

# Vim in Windows

```shell
# windows -gVim
winget install vim.vim
```

```shell
:version
VIM - Vi IMproved 9.2 (2026 Feb 14, 编译于 Dec  3 2026 23:11:51)
...
     系统 vimrc 文件: "$VIM\vimrc"
     用户 vimrc 文件: "$HOME\_vimrc"
 第二用户 vimrc 文件: "$HOME\vimfiles\vimrc"
 第三用户 vimrc 文件: "$VIM\_vimrc"
      用户 exrc 文件: "$HOME\_exrc"
  第二用户 exrc 文件: "$VIM\_exrc"
    系统 gvimrc 文件: "$VIM\gvimrc"
    用户 gvimrc 文件: "$HOME\_gvimrc"
第二用户 gvimrc 文件: "$HOME\vimfiles\gvimrc"
第三用户 gvimrc 文件: "$VIM\_gvimrc"
       defaults 文件: "$VIMRUNTIME\defaults.vim"
        系统菜单文件: "$VIMRUNTIME\menu.vim"

:echo $MYVIMRC
```

# See Also
- https://github.com/neovim/pynvim
- https://github.com/tpope/vim-pathogen - manage `runtimepath`
- https://github.com/k-takata/minpac - minimal plugin manager
- https://github.com/VundleVim/Vundle.vim - package manager
- https://github.com/junegunn/fzf - A command-line fuzzy finder

Books
- Mastering Vim, 2024
- Modern Vim, 2018
- Learning the vi and Vim Editors, 2021
- Practical Vim, 2nd Edition, 2015
