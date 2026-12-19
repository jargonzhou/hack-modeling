install(
    TARGETS c_opencl_exe
    RUNTIME COMPONENT c_opencl_Runtime
)

if(PROJECT_IS_TOP_LEVEL)
  include(CPack)
endif()
