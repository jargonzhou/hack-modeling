# Parent project does not export its library target, so this CML implicitly
# depends on being added from it, i.e. the testing is done only from the build
# tree and is not feasible from an install location

project(c_openclTests LANGUAGES C)

# ---- Tests ----

add_executable(c_opencl_test source/c_opencl_test.c)
target_link_libraries(c_opencl_test PRIVATE c_opencl_lib)
target_compile_features(c_opencl_test PRIVATE c_std_99)

# Define the test executable and link it against c_opencl_lib (inheriting OpenCL::OpenCL)
add_executable(vector_math_test source/vector_math_test.c)
target_link_libraries(vector_math_test PRIVATE c_opencl_lib)
target_compile_features(vector_math_test PRIVATE c_std_99)

# Copy kernels/ into build/dev/test/kernels so the test binary finds them at runtime
add_custom_command(
    TARGET vector_math_test POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
        "${CMAKE_SOURCE_DIR}/kernels"
        "$<TARGET_FILE_DIR:vector_math_test>/kernels"
    COMMENT "Copying OpenCL kernels to test output directory..."
)

add_test(NAME c_opencl_test COMMAND "$<TARGET_FILE:c_opencl_test>")

# Register test with CTest using explicit binary path and working directory
add_test(NAME vector_math_test 
    COMMAND "$<TARGET_FILE:vector_math_test>"
    WORKING_DIRECTORY "$<TARGET_FILE_DIR:vector_math_test>"
)

# ---- End-of-file commands ----

add_folders(Test)
