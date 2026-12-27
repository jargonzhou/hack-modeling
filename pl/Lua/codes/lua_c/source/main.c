#include <stdio.h>

#include "lib.h"

#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>


int f_c_for_lua(lua_State* L) {
    double arg1 = lua_tonumber(L, -1);
    printf("f_c_for_lua arg: %f\n", arg1);

    return 0;
}

int draw_ascii(lua_State* L) {
    const char* text = luaL_checkstring(L, 1);
    draw_ascii_banner(text);

    return 0;
}

static const struct luaL_Reg funcs[] = {
    {"f_c_for_lua", f_c_for_lua},
    {"draw_ascii", draw_ascii},
    {NULL,NULL}
};

int main(int argc, char const* argv[])
{
    /*
  struct library lib = create_library();

  (void)argc;
  (void)argv;

  if (printf("Hello from %s!\n", lib.name) < 0) {
    return 1;
  }
  */

  lua_State* L = luaL_newstate();
  luaL_openlibs(L);

  // luaL_dostring(L, "print('Hello from Lua!')");
  
  lua_pushcfunction(L, f_c_for_lua);
  lua_setglobal(L, "f_c_for_lua");
  lua_pushcfunction(L, draw_ascii);
  lua_setglobal(L, "draw_ascii");
//   luaL_newlib(L, funcs);

  // invoke xxx.lua
  luaL_dofile(L, argv[1]);

  lua_close(L);

  return 0;
}
