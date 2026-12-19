cmake_minimum_required(VERSION 3.21)

include(cmake/prelude.cmake)

project(
    c_opencl
    VERSION 0.1.0
    DESCRIPTION "Short description"
    HOMEPAGE_URL "https://example.com/"
    LANGUAGES C
)

include(cmake/variables.cmake)

# ---- Dependencies ----
# Locate system OpenCL headers (<CL/cl.h>) and ICD loader library (libOpenCL.so)
find_package(OpenCL REQUIRED)

# ---- Declare library ----

add_library(
    c_opencl_lib OBJECT
    source/lib.c
    source/log/log.c # logging
    source/app/vector_math.c
)

target_include_directories(
    c_opencl_lib ${warning_guard}
    PUBLIC
    "\$<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/source>"
)

target_compile_features(c_opencl_lib PUBLIC c_std_99)

# Link OpenCL PUBLICLY so both c_opencl_exe and test targets inherit headers & libOpenCL
target_link_libraries(c_opencl_lib PUBLIC OpenCL::OpenCL)
target_compile_definitions(c_opencl_lib PUBLIC CL_TARGET_OPENCL_VERSION=300 LOG_USE_COLOR)

# ---- Declare executable ----

add_executable(c_opencl_exe source/main.c)
add_executable(c_opencl::exe ALIAS c_opencl_exe)

set_property(TARGET c_opencl_exe PROPERTY OUTPUT_NAME c_opencl)

target_compile_features(c_opencl_exe PRIVATE c_std_99)

target_link_libraries(c_opencl_exe PRIVATE c_opencl_lib)

# Copy kernels/ folder next to the compiled executable (build/dev/kernels)
add_custom_command(
    TARGET c_opencl_exe POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
        "${PROJECT_SOURCE_DIR}/kernels"
        "$<TARGET_FILE_DIR:c_opencl_exe>/kernels"
    COMMENT "Copying OpenCL kernels to executable output directory..."
)

# ---- Install rules ----

if(NOT CMAKE_SKIP_INSTALL_RULES)
  include(cmake/install-rules.cmake)
endif()

# ---- Developer mode ----

if(NOT c_opencl_DEVELOPER_MODE)
  return()
elseif(NOT PROJECT_IS_TOP_LEVEL)
  message(
      AUTHOR_WARNING
      "Developer mode is intended for developers of c_opencl"
  )
endif()

include(cmake/dev-mode.cmake)
