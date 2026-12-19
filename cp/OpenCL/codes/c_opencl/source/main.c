#include <stdio.h>

#include "app/vector_math.h"
#include "log/log.h"

#define N 8

int app_vector_math(void)
{
  // Initialize sample host vectors
  float vec_a[N] = {1.0f, 2.0f, 3.0f, 4.0f, 5.0f, 6.0f, 7.0f, 8.0f};
  float vec_b[N] = {10.0f, 20.0f, 30.0f, 40.0f, 50.0f, 60.0f, 70.0f, 80.0f};
  float vec_c[N] = {0.0f};

  // Relative path resolves against the executable's working directory
  // (build/dev/)
  const char* kernel_path = "kernels/vector_math.cl";

  // Step 1: Execute c = a + b on OpenCL device -> expected: [11, 22, 33, 44]
  log_info(
      "Step 1: Execute c = a + b on OpenCL device -> expected: [11, 22, 33, "
      "44]");
  if (ocl_vec_add(vec_a, vec_b, vec_c, N, kernel_path) != 0) {
    fprintf(stderr, "ocl_vec_add failed!\n");
    return 1;
  }

  printf("vec_add result: ");
  for (size_t i = 0; i < N; ++i) {
    printf("%.1f ", (double)vec_c[i]);
  }
  printf("\n");

  // Step 2: Execute c = 2.0 * a + c in-place -> expected: [13, 26, 39, 52]
  float alpha = 2.0f;
  if (ocl_saxpy(alpha, vec_a, vec_c, N, kernel_path) != 0) {
    fprintf(stderr, "ocl_saxpy failed!\n");
    return 1;
  }

  printf("saxpy (2*a + c): ");
  for (size_t i = 0; i < N; ++i) {
    printf("%.1f ", (double)vec_c[i]);
  }
  printf("\n");
  return 0;
}

int main(void)
{
  int res = app_vector_math();
  if (res != 0) {
    return res;
  }

  return 0;
}
