# lua_c

This is the lua_c project.

```shell
$ cmake-init --c -e lua_c

$ cmake --preset=dev
$ cmake --build --preset=dev

$ ./build/dev/lua_c source/call_c.lua
f_c_for_lua arg: 42.000000
,-------------------.
|    1 Hello Lua!   |
`-------------------'

,-----------------------------.
|    2 Hello Lua!             |
|    It will be a long day.   |
`-----------------------------'

,-----------------------------.
|    3 Hello Lua!             |
|    It will be a long day.   |
`-----------------------------'
```

# Building and installing

See the [BUILDING](BUILDING.md) document.

# Contributing

See the [CONTRIBUTING](CONTRIBUTING.md) document.

# Licensing

<!--
Please go to https://choosealicense.com/licenses/ and choose a license that
fits your needs. The recommended license for a project of this type is the
GNU AGPLv3.
-->
