install(
    TARGETS lua_c_exe
    RUNTIME COMPONENT lua_c_Runtime
)

if(PROJECT_IS_TOP_LEVEL)
  include(CPack)
endif()
