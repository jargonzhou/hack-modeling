// Target OpenCL 3.0 APIs (suppresses deprecated API warnings for newer
// functions)
#define CL_TARGET_OPENCL_VERSION 300

#include <CL/cl.h>
#include <stdio.h>
#include <stdlib.h>

#include "lib.h"

int ocl_vec_add(
    const float* a, const float* b, float* c, size_t n, const char* kernel_path)
{
  if (!a || !b || !c || n == 0) {
    return -1;
  }

  cl_int err = CL_SUCCESS;
  cl_platform_id platform = NULL;
  cl_device_id device = NULL;

  // 1. Platform & Device Discovery: pick the first available OpenCL runtime and
  // compute device
  if (clGetPlatformIDs(1, &platform, NULL) != CL_SUCCESS
      || clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, 1, &device, NULL)
          != CL_SUCCESS)
  {
    fprintf(stderr, "No OpenCL platform/device found.\n");
    return -1;
  }

  // 2. Context & Command Queue: create an execution context and an in-order
  // command queue
  cl_context ctx = clCreateContext(NULL, 1, &device, NULL, NULL, &err);
  if (err != CL_SUCCESS) {
    return -1;
  }

  cl_command_queue queue =
      clCreateCommandQueueWithProperties(ctx, device, 0, &err);
  if (err != CL_SUCCESS) {
    clReleaseContext(ctx);
    return -1;
  }

  // 3. Program Compilation: compile kernels/vector_math.cl for the selected
  // device
  cl_program prog = NULL;
  if (build_program_from_file(ctx, device, kernel_path, &prog) != 0) {
    clReleaseCommandQueue(queue);
    clReleaseContext(ctx);
    return -1;
  }

  // 4. Device Memory Allocation:
  //    CL_MEM_READ_ONLY: device kernel only reads from this buffer
  //    CL_MEM_COPY_HOST_PTR: initialize device buffer by copying data from host
  //    pointer CL_MEM_WRITE_ONLY: device kernel only writes output to this
  //    buffer
  size_t bytes = n * sizeof(float);
  cl_mem buf_a = clCreateBuffer(
      ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, (void*)a, &err);
  cl_mem buf_b = clCreateBuffer(
      ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, (void*)b, &err);
  cl_mem buf_c = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, bytes, NULL, &err);

  // 5. Kernel Setup & Argument Binding: bind buffers and scalar count to kernel
  // parameter slots 0..3
  cl_kernel kernel = clCreateKernel(prog, "vec_add", &err);
  int count = (int)n;
  clSetKernelArg(kernel, 0, sizeof(cl_mem), &buf_a);
  clSetKernelArg(kernel, 1, sizeof(cl_mem), &buf_b);
  clSetKernelArg(kernel, 2, sizeof(cl_mem), &buf_c);
  clSetKernelArg(kernel, 3, sizeof(int), &count);

  // 6. Kernel Dispatch: launch a 1D NDRange of 'n' work-items (NULL local_size
  // lets runtime choose work-group size)
  size_t global_size = n;
  err = clEnqueueNDRangeKernel(
      queue, kernel, 1, NULL, &global_size, NULL, 0, NULL, NULL);

  // 7. Host Readback: blocking read (CL_TRUE) waits for kernel completion
  // before copying results to host 'c'
  if (err == CL_SUCCESS) {
    err =
        clEnqueueReadBuffer(queue, buf_c, CL_TRUE, 0, bytes, c, 0, NULL, NULL);
  }

  // 8. Resource Cleanup: release OpenCL objects in reverse order of creation
  clReleaseKernel(kernel);
  clReleaseMemObject(buf_a);
  clReleaseMemObject(buf_b);
  clReleaseMemObject(buf_c);
  clReleaseProgram(prog);
  clReleaseCommandQueue(queue);
  clReleaseContext(ctx);

  return (err == CL_SUCCESS) ? 0 : -1;
}

int ocl_saxpy(
    float alpha, const float* x, float* y, size_t n, const char* kernel_path)
{
  if (!x || !y || n == 0) {
    return -1;
  }

  cl_int err = CL_SUCCESS;
  cl_platform_id platform = NULL;
  cl_device_id device = NULL;

  // 1. Discover OpenCL platform and device
  if (clGetPlatformIDs(1, &platform, NULL) != CL_SUCCESS
      || clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, 1, &device, NULL)
          != CL_SUCCESS)
  {
    return -1;
  }

  // 2. Create context and command queue
  cl_context ctx = clCreateContext(NULL, 1, &device, NULL, NULL, &err);
  cl_command_queue queue =
      clCreateCommandQueueWithProperties(ctx, device, 0, &err);

  // 3. Build OpenCL program from .cl file
  cl_program prog = NULL;
  if (build_program_from_file(ctx, device, kernel_path, &prog) != 0) {
    clReleaseCommandQueue(queue);
    clReleaseContext(ctx);
    return -1;
  }

  // 4. Allocate device buffers:
  //    buf_y uses CL_MEM_READ_WRITE because the kernel reads existing y[i] and
  //    overwrites it in place
  size_t bytes = n * sizeof(float);
  cl_mem buf_x = clCreateBuffer(
      ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, (void*)x, &err);
  cl_mem buf_y = clCreateBuffer(
      ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, bytes, y, &err);

  // 5. Bind kernel arguments (note scalar float 'alpha' passed directly by
  // value)
  cl_kernel kernel = clCreateKernel(prog, "saxpy", &err);
  int count = (int)n;
  clSetKernelArg(kernel, 0, sizeof(float), &alpha);
  clSetKernelArg(kernel, 1, sizeof(cl_mem), &buf_x);
  clSetKernelArg(kernel, 2, sizeof(cl_mem), &buf_y);
  clSetKernelArg(kernel, 3, sizeof(int), &count);

  // 6. Enqueue 1D kernel execution
  size_t global_size = n;
  err = clEnqueueNDRangeKernel(
      queue, kernel, 1, NULL, &global_size, NULL, 0, NULL, NULL);

  // 7. Copy updated buffer 'buf_y' back into host array 'y'
  if (err == CL_SUCCESS) {
    err =
        clEnqueueReadBuffer(queue, buf_y, CL_TRUE, 0, bytes, y, 0, NULL, NULL);
  }

  // 8. Release all allocated OpenCL handles
  clReleaseKernel(kernel);
  clReleaseMemObject(buf_x);
  clReleaseMemObject(buf_y);
  clReleaseProgram(prog);
  clReleaseCommandQueue(queue);
  clReleaseContext(ctx);

  return (err == CL_SUCCESS) ? 0 : -1;
}
