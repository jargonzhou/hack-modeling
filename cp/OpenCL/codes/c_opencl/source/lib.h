#ifndef LIB_H
#define LIB_H

#include <CL/cl.h>
#include <stdio.h>

#define CHECK_STATUS(s) \
  do { \
    cl_int ss = (s); \
    if (ss != CL_SUCCESS) { \
      fprintf(stderr, "Error %d at line %d\n", ss, __LINE__); \
      exit(1); \
    } \
  } while (0)

void print_platform_info(cl_platform_id platform);

void print_device_info(cl_device_id device);

// Reads an entire OpenCL (.cl) source file from disk into a null-terminated
// heap string. Caller owns the returned pointer and must call free().
char* read_kernel_file(const char* path);

// Loads, compiles, and links an OpenCL program from a .cl source file for a
// target device.
int build_program_from_file(cl_context ctx,
                            cl_device_id dev,
                            const char* path,
                            cl_program* out_prog);
#endif /* LIB_H */
