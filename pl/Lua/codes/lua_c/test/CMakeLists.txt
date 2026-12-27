# Parent project does not export its library target, so this CML implicitly
# depends on being added from it, i.e. the testing is done only from the build
# tree and is not feasible from an install location

project(lua_cTests LANGUAGES C)

# ---- Tests ----

add_executable(lua_c_test source/lua_c_test.c)
target_link_libraries(lua_c_test PRIVATE lua_c_lib)
target_compile_features(lua_c_test PRIVATE c_std_99)

add_test(NAME lua_c_test COMMAND lua_c_test)

# ---- End-of-file commands ----

add_folders(Test)
