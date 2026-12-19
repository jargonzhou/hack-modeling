#include <stddef.h>

/**
 * Computes element-wise vector addition c[i] = a[i] + b[i] using OpenCL.
 *
 * @param a           Host input array A of length n.
 * @param b           Host input array B of length n.
 * @param c           Host output buffer C of length n.
 * @param n           Number of float elements in each array.
 * @param kernel_path Relative or absolute path to the .cl kernel file.
 * @return            0 on success, -1 on any OpenCL or file I/O error.
 */
int ocl_vec_add(const float* a,
                const float* b,
                float* c,
                size_t n,
                const char* kernel_path);

/**
 * Computes in-place SAXPY operation y[i] = alpha * x[i] + y[i] using OpenCL.
 *
 * @param alpha       Scalar multiplier.
 * @param x           Host input array X of length n.
 * @param y           Host input/output array Y of length n (modified in place).
 * @param n           Number of float elements in each array.
 * @param kernel_path Relative or absolute path to the .cl kernel file.
 * @return            0 on success, -1 on any OpenCL or file I/O error.
 */
int ocl_saxpy(
    float alpha, const float* x, float* y, size_t n, const char* kernel_path);
