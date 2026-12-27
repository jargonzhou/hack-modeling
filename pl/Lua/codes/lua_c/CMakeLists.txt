cmake_minimum_required(VERSION 3.21)

include(cmake/prelude.cmake)

project(
    lua_c
    VERSION 0.1.0
    DESCRIPTION "Short description"
    HOMEPAGE_URL "https://example.com/"
    LANGUAGES C
)

include(cmake/variables.cmake)

# ---- Declare library ----

add_library(
    lua_c_lib OBJECT
    source/lib.c
)

target_include_directories(
    lua_c_lib ${warning_guard}
    PUBLIC
    "\$<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/source>"
)

target_compile_features(lua_c_lib PUBLIC c_std_99)
target_link_libraries(lua_c_lib PRIVATE caca)

# ---- Declare executable ----

add_executable(lua_c_exe source/main.c)
add_executable(lua_c::exe ALIAS lua_c_exe)

set_property(TARGET lua_c_exe PROPERTY OUTPUT_NAME lua_c)

target_compile_features(lua_c_exe PRIVATE c_std_99)

# sudo apt install -y libcaca-dev
target_link_libraries(lua_c_exe PRIVATE lua_c_lib lua m caca)

# ---- Install rules ----

if(NOT CMAKE_SKIP_INSTALL_RULES)
  include(cmake/install-rules.cmake)
endif()

# ---- Developer mode ----

if(NOT lua_c_DEVELOPER_MODE)
  return()
elseif(NOT PROJECT_IS_TOP_LEVEL)
  message(
      AUTHOR_WARNING
      "Developer mode is intended for developers of lua_c"
  )
endif()

include(cmake/dev-mode.cmake)
