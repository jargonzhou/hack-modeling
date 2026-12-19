#include "lib.h"

#include <stdio.h>

void print_device_param_string(cl_device_id device,
                               cl_device_info param_id,
                               const char* param_name)
{
  char value[1024];
  CHECK_STATUS(clGetDeviceInfo(device, param_id, sizeof(value), value, NULL));
  printf("%s: %s\n", param_name, value);
}

void print_device_param_uint(cl_device_id device,
                             cl_device_info param_id,
                             const char* param_name)
{
  cl_uint value;
  CHECK_STATUS(clGetDeviceInfo(device, param_id, sizeof(value), &value, NULL));
  printf("%s: %u\n", param_name, value);
}

void print_device_param_ulong(cl_device_id device,
                              cl_device_info param_id,
                              const char* param_name)
{
  cl_ulong value;
  CHECK_STATUS(clGetDeviceInfo(device, param_id, sizeof(value), &value, NULL));
  printf("%s: %lu\n", param_name, (unsigned long)value);
}

void print_device_param_sizet(cl_device_id device,
                              cl_device_info param_id,
                              const char* param_name)
{
  size_t value;
  CHECK_STATUS(clGetDeviceInfo(device, param_id, sizeof(value), &value, NULL));
  printf("%s: %zd\n", param_name, value);
}

void print_device_info(cl_device_id device)
{
  print_device_param_string(device, CL_DEVICE_NAME, "Name");
  print_device_param_string(device, CL_DEVICE_VENDOR, "Vendor");
  print_device_param_uint(device, CL_DEVICE_MAX_COMPUTE_UNITS, "Compute Units");
  print_device_param_ulong(device, CL_DEVICE_GLOBAL_MEM_SIZE, "Global Memory");
  print_device_param_ulong(device, CL_DEVICE_LOCAL_MEM_SIZE, "Local Memory");
  print_device_param_sizet(
      device, CL_DEVICE_MAX_WORK_GROUP_SIZE, "Workgroup size");
}

void print_platform_param(cl_platform_id platform,
                          cl_platform_info param_id,
                          const char* param_name)
{
  char value[1024];
  CHECK_STATUS(
      clGetPlatformInfo(platform, param_id, sizeof(value), value, NULL));
  printf("%s: %s\n", param_name, value);
}

void print_platform_info(cl_platform_id platform)
{
  print_platform_param(platform, CL_PLATFORM_NAME, "Name");
  print_platform_param(platform, CL_PLATFORM_VENDOR, "Vendor");

  cl_uint num_devices;
  CHECK_STATUS(
      clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, 0, NULL, &num_devices));

  cl_device_id* devices =
      (cl_device_id*)malloc(sizeof(cl_device_id) * num_devices);
  CHECK_STATUS(
      clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, num_devices, devices, NULL));

  printf("\nFound %u device(s)\n", num_devices);
  for (int i = 0; i < num_devices; ++i) {
    printf("\nDevice %d\n", i);
    print_device_info(devices[i]);
  }
}

char* read_kernel_file(const char* path)
{
  // Open in binary mode ("rb") so ftell() byte counts match fread() on all
  // platforms
  FILE* fp = fopen(path, "rb");
  if (!fp) {
    fprintf(stderr, "Failed to open kernel file: %s\n", path);
    return NULL;
  }

  // Seek to end to determine exact file byte size
  if (fseek(fp, 0, SEEK_END) != 0) {
    fclose(fp);
    return NULL;
  }

  long length = ftell(fp);
  if (length <= 0) {
    fclose(fp);
    return NULL;
  }
  rewind(fp);

  // Allocate exact file size + 1 byte for the C string null terminator
  size_t size = (size_t)length;
  char* buffer = (char*)malloc(size + 1);
  if (!buffer) {
    fclose(fp);
    return NULL;
  }

  // Read file contents into buffer and verify full read
  size_t read_bytes = fread(buffer, 1, size, fp);
  fclose(fp);

  if (read_bytes != size) {
    free(buffer);
    return NULL;
  }

  buffer[size] = '\0';
  return buffer;
}

int build_program_from_file(cl_context ctx,
                            cl_device_id dev,
                            const char* path,
                            cl_program* out_prog)
{
  char* src = read_kernel_file(path);
  if (!src) {
    return -1;
  }

  cl_int err = CL_SUCCESS;
  const char* src_ptr = src;

  // 1. Create a program object holding the OpenCL C source string
  cl_program prog = clCreateProgramWithSource(ctx, 1, &src_ptr, NULL, &err);
  free(src);

  if (err != CL_SUCCESS) {
    fprintf(stderr, "clCreateProgramWithSource failed: %d\n", err);
    return -1;
  }

  // 2. Compile and link the OpenCL C source into device machine code (targeting
  // OpenCL C 3.0)
  err = clBuildProgram(prog, 1, &dev, "-cl-std=CL3.0", NULL, NULL);
  if (err != CL_SUCCESS) {
    size_t log_size = 0;
    clGetProgramBuildInfo(prog, dev, CL_PROGRAM_BUILD_LOG, 0, NULL, &log_size);
    if (log_size > 0) {
      char* log = (char*)malloc(log_size);
      if (log) {
        clGetProgramBuildInfo(
            prog, dev, CL_PROGRAM_BUILD_LOG, log_size, log, NULL);
        fprintf(stderr, "OpenCL Build Log:\n%s\n", log);
        free(log);
      }
    }
    clReleaseProgram(prog);
    return -1;
  }

  *out_prog = prog;
  return 0;
}
