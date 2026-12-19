#define _POSIX_C_SOURCE 199309L

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "app/vector_math.h"

static double now_ms(void)
{
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static void cpu_saxpy(float alpha,
                      const float* restrict x,
                      float* restrict y,
                      size_t n)
{
  for (size_t i = 0; i < n; ++i) {
    y[i] = alpha * x[i] + y[i];
  }
}

int main(void)
{
  const size_t N = 5000000;  // 5 million floats (~19 MB per array)
  const int ITERATIONS = 10;
  const float ALPHA = 2.5f;
  const char* kernel_path = "kernels/vector_math.cl";

  size_t bytes = N * sizeof(float);
  float* x = (float*)malloc(bytes);
  float* y_cpu = (float*)malloc(bytes);
  float* y_ocl = (float*)malloc(bytes);
  if (!x || !y_cpu || !y_ocl) {
    fprintf(stderr, "Host allocation failed\n");
    free(x);
    free(y_cpu);
    free(y_ocl);
    return 1;
  }

  for (size_t i = 0; i < N; ++i) {
    x[i] = 1.0f;
    y_cpu[i] = 2.0f;
    y_ocl[i] = 2.0f;
  }

  // 1. Warmup both paths
  cpu_saxpy(ALPHA, x, y_cpu, N);
  if (ocl_saxpy(ALPHA, x, y_ocl, N, kernel_path) != 0) {
    fprintf(stderr, "ocl_saxpy warmup failed\n");
    free(x);
    free(y_cpu);
    free(y_ocl);
    return 1;
  }

  // 2. Benchmark Native CPU
  double cpu_start = now_ms();
  for (int it = 0; it < ITERATIONS; ++it) {
    cpu_saxpy(ALPHA, x, y_cpu, N);
  }
  double cpu_avg_ms = (now_ms() - cpu_start) / (double)ITERATIONS;

  // 3. Benchmark OpenCL via lib.h (includes context setup, compilation, copy,
  // and execution)
  double ocl_start = now_ms();
  for (int it = 0; it < ITERATIONS; ++it) {
    if (ocl_saxpy(ALPHA, x, y_ocl, N, kernel_path) != 0) {
      fprintf(stderr, "ocl_saxpy failed at iteration %d\n", it);
      free(x);
      free(y_cpu);
      free(y_ocl);
      return 1;
    }
  }
  double ocl_avg_ms = (now_ms() - ocl_start) / (double)ITERATIONS;

  // 4. Verify numerical equivalence
  float max_diff = 0.0f;
  for (size_t i = 0; i < N; ++i) {
    float diff = fabsf(y_cpu[i] - y_ocl[i]);
    if (diff > max_diff) {
      max_diff = diff;
    }
  }

  printf("=== SAXPY Benchmark (N = %zu, %d iterations) ===\n", N, ITERATIONS);
  printf("Max Abs Error:         %e\n", (double)max_diff);
  printf("CPU (C loop):          %.3f ms / iter\n", cpu_avg_ms);
  printf("OpenCL (ocl_saxpy):    %.3f ms / iter  (%.2fx vs CPU)\n",
         ocl_avg_ms,
         cpu_avg_ms / ocl_avg_ms);

  free(x);
  free(y_cpu);
  free(y_ocl);
  return 0;
}
