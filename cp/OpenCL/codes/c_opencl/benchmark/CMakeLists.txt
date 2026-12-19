project(c_openclBenchmarks LANGUAGES C)

# ---- Benchmarks ----

add_executable(bench_vector_math source/bench_vector_math.c)
target_compile_features(bench_vector_math PRIVATE c_std_99)

# Reuse c_opencl_lib (provides lib.h, vector_math.h, and OpenCL::OpenCL) and link math library (-lm)
target_link_libraries(bench_vector_math PRIVATE c_opencl_lib m)

# Copy kernels/ next to the benchmark executable so "kernels/vector_math.cl" resolves at runtime
add_custom_command(
    TARGET bench_vector_math POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
        "${CMAKE_SOURCE_DIR}/kernels"
        "$<TARGET_FILE_DIR:bench_vector_math>/kernels"
    COMMENT "Copying OpenCL kernels to benchmark output directory..."
)

# ---- End-of-file commands ----

add_folders(Benchmark)