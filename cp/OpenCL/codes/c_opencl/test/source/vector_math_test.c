#include <math.h>

#include "lib.h"
#include "log/log.h"
#include "app/vector_math.h"

int main(void)
{
  float a[4] = {1.0f, 2.0f, 3.0f, 4.0f};
  float b[4] = {4.0f, 3.0f, 2.0f, 1.0f};
  float c[4] = {0.0f};

  // Execute OpenCL kernel (CTest runs inside build/dev/test/ where kernels/ was
  // copied)
  log_info("Test ocl_vec_add start");
  if (ocl_vec_add(a, b, c, 4, "kernels/vector_math.cl") != 0) {
    log_error("Test ocl_vec_add failed");
    return 1;  // Non-zero return signals test failure to CTest
  }

  // Verify floating-point results within tolerance (1 + 4 = 5, 2 + 3 = 5, etc.)
  for (int i = 0; i < 4; ++i) {
    if (fabsf(c[i] - 5.0f) > 1e-5f) {
      log_error("Test ocl_vec_add failed");
      return 1;
    }
  }
  log_info("Test ocl_vec_add pass");

  float x[4] = {1.0f, 2.0f, 3.0f, 4.0f};
  float y[4] = {10.0f, 20.0f, 30.0f, 40.0f};

  log_info("Test ocl_saxpy start");
  if (ocl_saxpy(2.0f, x, y, 4, "kernels/vector_math.cl") != 0) {
    log_error("Test ocl_saxpy failed");
    return 1;
  }

  for (int i = 0; i < 4; ++i) {
    float expected = 2.0f * x[i] + (10.0f * (float)(i + 1));
    if (fabsf(y[i] - expected) > 1e-5f) {
      log_error("Test ocl_saxpy failed");
      return 1;
    }
  }
  log_info("Test ocl_saxpy pass");

  return 0;  // Return 0 signals test pass to CTest
}
