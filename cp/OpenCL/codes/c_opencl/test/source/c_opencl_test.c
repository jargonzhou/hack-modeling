#include <string.h>

#include "lib.h"

int main(int argc, char const* argv[])
{
  cl_platform_id platform = NULL;
  CHECK_STATUS(clGetPlatformIDs(1, &platform, NULL));

  print_platform_info(platform);
  
  return 0;
}
