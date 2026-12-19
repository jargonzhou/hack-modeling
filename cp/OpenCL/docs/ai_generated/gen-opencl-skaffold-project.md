# > now summary OpenCL C environment setup in WSL Ubuntu 26.04 with VS Code, with each step explained

Here is a complete, end-to-end summary of setting up an **OpenCL C development environment in WSL2 (Ubuntu 26.04) with VS Code**, including why each step is required and how to avoid the common pitfalls we hit along the way.

---

1. Install the Core C/C++ Build Toolchain & Debuggers

Before installing OpenCL or configuring CMake, Ubuntu needs compilers, build generators, and debuggers so VS Code and CMake can build and inspect code.



```bash
sudo apt update && sudo apt upgrade -y
sudo apt install -y build-essential cmake ninja-build gdb git
```

请谨慎使用此类代码。

- **Why it's needed:**
    - `build-essential` provides `gcc`, `g++`, and `make` (preventing `CMAKE_CXX_COMPILER not set` and `CMAKE_MAKE_PROGRAM is not set`).
    - `ninja-build` gives fast parallel builds for CMake presets.
    - `gdb` provides `/usr/bin/gdb` so VS Code CMake Tools doesn't fall back to Windows `PATH` entries (`spawn gdb EACCES`).

---

2. Install OpenCL Headers, ICD Loader & Runtime

OpenCL separates the **header/loader API** from the **hardware runtime (ICD)**.



```bash
sudo apt install -y opencl-headers ocl-icd-opencl-dev clinfo pocl-opencl-icd
```

请谨慎使用此类代码。

- **Why it's needed:**
    - `opencl-headers` & `ocl-icd-opencl-dev` provide and `libOpenCL.so` for CMake's `find_package(OpenCL REQUIRED)`.
    - `pocl-opencl-icd` (Portable Computing Language) installs an OpenCL 3.0 runtime that runs on your CPU out of the box—avoiding WSL2's lack of native Linux GPU OpenCL ICDs.
    - `clinfo` verifies your setup (`clinfo -l` should list `Portable Computing Language`).

---

3. Install Optional Static Analysis Tools (For `cmake-init` Presets)

If you scaffold your project with `cmake-init`, its developer presets run linters automatically during builds:



```bash
sudo apt install -y clang-tidy cppcheck
```

请谨慎使用此类代码。

- **Why it's needed:** Prevents build failures when `CMAKE_C_CLANG_TIDY` or `CMAKE_C_CPPCHECK` is enabled in `CMakePresets.json`.

---

4. Set Up Python `venv` for Scaffolding & Package Tools (Optional)

If you use Python-based CLI tools like `cmake-init`, `conan`, or `pyopencl`, isolate them in a virtual environment to avoid Ubuntu's PEP 668 system-package restrictions:



```bash
sudo apt install -y python3 python3-pip python3-venv python3-dev
python3 -m venv ~/.venvs/dev
source ~/.venvs/dev/bin/activate
pip install --upgrade pip cmake-init conan pyopencl numpy siphash24
```

请谨慎使用此类代码。

- **Why it's needed:** Keeps CLI tools isolated, provides `cmake-init` for modern CMake scaffolding, and includes `siphash24` to silence `pyopencl` cache warnings.

---

5. Set Up the Project Directory & Package Manager

- **Filesystem Best Practice:** Keep your project inside the native Linux filesystem (e.g., `~/workspace/my-opencl-project`) rather than `/mnt/c` or `/mnt/d`. Native ext4 avoids slow 9P I/O and NTFS permission issues.
- **Project Structure:**
    
    ASCII
    
    ```
    my-opencl-project/
    ├── CMakeLists.txt
    ├── CMakePresets.json
    ├── src/
    │   └── main.c
    └── kernels/
        └── demo.cl
    ```
    
    请谨慎使用此类代码。
    
- **If using Conan (`conan_toolchain.cmake`):** Generate dependencies for the exact build type (`Debug` vs. `Release`) you plan to use in VS Code before running CMake:
    
```bash
    conan profile detect --force
    conan install . --output-folder=conan --build=missing -s build_type=Debug
```
    
    请谨慎使用此类代码。
    
    _(Matching `-s build_type=Debug` prevents `CMP0111` missing `IMPORTED_LOCATION` errors when CMake configures in Debug mode.)_

---

6. Wire `OpenCL::OpenCL` and Kernels in `CMakeLists.txt`

Your `CMakeLists.txt` links the OpenCL ICD loader and copies `.cl` kernel files alongside your compiled executable so relative paths work at runtime:



```cmake
cmake_minimum_required(VERSION 3.20)
project(opencl_demo C)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

find_package(OpenCL REQUIRED)

add_executable(opencl_demo src/main.c)
target_link_libraries(opencl_demo PRIVATE OpenCL::OpenCL)
target_compile_definitions(opencl_demo PRIVATE CL_TARGET_OPENCL_VERSION=300)

add_custom_command(TARGET opencl_demo POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
        ${CMAKE_SOURCE_DIR}/kernels $<TARGET_FILE_DIR:opencl_demo>/kernels
)
```

请谨慎使用此类代码。

---

7. Connect & Configure VS Code Remote WSL

8. **Install Extensions:**
    - On Windows VS Code: Install **WSL** (`ms-vscode-remote.remote-wsl`).
    - Launch VS Code from WSL (`cd ~/workspace/my-opencl-project && code .`).
    - Inside the WSL VS Code window: Install **C/C++** (`ms-vscode.cpptools`) and **CMake Tools** (`ms-vscode.cmake-tools`).
9. **Scan Kits & Configure:**
    - Open the Command Palette (`Ctrl+Shift+P`) → run **`CMake: Scan for Kits`**.
    - Select your preset or GCC kit → run **`CMake: Delete Cache and Reconfigure`**.
10. **Build & Debug:**
    - Build with `F7` (or `cmake --build build`).
    - Set breakpoints in `src/main.c` and press `F5` to debug with `gdb`.

---

Quick Troubleshooting Checklist

|Symptom|Root Cause|Fix|
|---|---|---|
|`apt install` returns `404 Not Found`|Stale local package index|Run `sudo apt update && sudo apt upgrade -y`|
|`Could not find toolchain file: conan_toolchain.cmake`|Conan hasn't generated build files yet|Run `conan install . --output-folder=conan --build=missing`|
|`CMP0111 ... IMPORTED_LOCATION not set`|CMake `Debug` mode vs. Conan `Release` package|Run `conan install` with `-s build_type=Debug`|
|`Error running 'clang-tidy': permission denied`|Missing linter or bad cached path|Install `clang-tidy` or clear `CMAKE_C_CLANG_TIDY` in presets|
|`spawn gdb EACCES`|`/usr/bin/gdb` missing, falling back to Windows `PATH`|Run `sudo apt install -y gdb`|

Would you like to save this setup as a reusable template or explore next steps? Let me know if you want:

**A ready-to-use `CMakePresets.json`** tailored for GCC + Ninja + Debug/Release without Conan friction**GPU hardware acceleration in WSL2** (configuring Mesa `RUSTICL_ENABLE=d3d12` to run OpenCL on your Windows GPU instead of CPU PoCL)

# > now summary OpenCL C environment setup with cmake-init, c project, including CMake configuration, demonstration examples, tests, with each step explained

Here is a complete, end-to-end summary of setting up an **OpenCL C project with `cmake-init`** in WSL2 (Ubuntu 26.04) and VS Code, covering environment preparation, scaffolding, CMake wiring, kernel implementation, and unit testing.

---

1. System Prerequisites (WSL Ubuntu 26.04)

Install the C/C++ build toolchain, OpenCL headers/ICD loader, PoCL runtime, debuggers, and static analysis tools required by `cmake-init`'s `dev` preset:

bash

```
sudo apt update && sudo apt upgrade -y
sudo apt install -y \
    build-essential cmake ninja-build gdb git \
    opencl-headers ocl-icd-opencl-dev clinfo pocl-opencl-icd \
    clang-tidy cppcheck \
    python3 python3-pip python3-venv python3-dev
```

请谨慎使用此类代码。

- **Why each piece is needed:**
    - `build-essential`, `ninja-build`, `gdb`: Compilers, build generator, and debugger for VS Code.
    - `opencl-headers`, `ocl-icd-opencl-dev`, `pocl-opencl-icd`: , `libOpenCL.so`, and a CPU-based OpenCL 3.0 runtime (verified via `clinfo -l`).
    - `clang-tidy`, `cppcheck`: Required because `cmake-init`'s `dev` preset automatically runs static analysis during builds.

---

2. Scaffold the C Project with `cmake-init`

Create an isolated Python `venv` for `cmake-init`, then generate the C project inside your native Linux filesystem (`~/workspace`, avoiding slow `/mnt/c` or `/mnt/d` 9P bridge overhead):

bash

```
python3 -m venv ~/.venvs/dev
source ~/.venvs/dev/bin/activate
pip install --upgrade pip cmake-init

mkdir -p ~/workspace && cd ~/workspace
cmake-init --c -e c_opencl
cd c_opencl
mkdir -p kernels
```

请谨慎使用此类代码。

- **Generated Structure:**
```
c_opencl/
├── CMakeLists.txt          # Root CMake configuration
├── CMakePresets.json       # Preconfigured 'dev' preset (Ninja, warnings, linters)
├── kernels/                # OpenCL .cl device kernels
├── source/
│   ├── lib.h               # Public C API shared by executable and tests
│   ├── lib.c               # Core OpenCL host code (compiled into c_opencl_lib)
│   └── main.c              # Thin CLI entry point (c_opencl_exe)
└── test/
    ├── CMakeLists.txt      # CTest targets
    └── source/
        ├── c_opencl_test.c
        └── vector_math_test.c

```

---

3. Root `CMakeLists.txt` Configuration

Update `CMakeLists.txt` to locate OpenCL, link `OpenCL::OpenCL` **publicly** to the `c_opencl_lib` object library (so both the main executable and unit tests inherit headers and linker flags), and copy `kernels/` next to the built executable:

cmake

```
cmake_minimum_required(VERSION 3.21)

include(cmake/prelude.cmake)

project(
    c_opencl
    VERSION 0.1.0
    DESCRIPTION "OpenCL C project"
    HOMEPAGE_URL "https://example.com"
    LANGUAGES C
)

include(cmake/variables.cmake)

# ---- Dependencies ----
find_package(OpenCL REQUIRED)

# ---- Declare library ----
add_library(
    c_opencl_lib OBJECT
    source/lib.c
)

target_include_directories(
    c_opencl_lib ${warning_guard}
    PUBLIC
    "$<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/source>"
)

target_compile_features(c_opencl_lib PUBLIC c_std_99)
target_link_libraries(c_opencl_lib PUBLIC OpenCL::OpenCL)
target_compile_definitions(c_opencl_lib PUBLIC CL_TARGET_OPENCL_VERSION=300)

# ---- Declare executable ----
add_executable(c_opencl_exe source/main.c)
add_executable(c_opencl::exe ALIAS c_opencl_exe)

set_property(TARGET c_opencl_exe PROPERTY OUTPUT_NAME c_opencl)
target_compile_features(c_opencl_exe PRIVATE c_std_99)
target_link_libraries(c_opencl_exe PRIVATE c_opencl_lib)

# Copy kernels/ into build/dev/kernels
add_custom_command(
    TARGET c_opencl_exe POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
        "${PROJECT_SOURCE_DIR}/kernels"
        "$<TARGET_FILE_DIR:c_opencl_exe>/kernels"
    COMMENT "Copying OpenCL kernels to executable output directory..."
)

# ---- Install & Developer mode ----
if(NOT CMAKE_SKIP_INSTALL_RULES)
  include(cmake/install-rules.cmake)
endif()

if(NOT c_opencl_DEVELOPER_MODE)
  return()
elseif(NOT PROJECT_IS_TOP_LEVEL)
  message(AUTHOR_WARNING "Developer mode is intended for developers of c_opencl")
endif()

include(cmake/dev-mode.cmake)
```

请谨慎使用此类代码。

---

4. Demonstration Code (Kernels, Library & Main)

A. OpenCL Kernel (`kernels/vector_math.cl`)

c

```
__kernel void vec_add(__global const float* a,
                      __global const float* b,
                      __global float* c,
                      const int n) {
    int gid = get_global_id(0);
    if (gid < n) {
        c[gid] = a[gid] + b[gid];
    }
}

__kernel void saxpy(const float alpha,
                    __global const float* x,
                    __global float* y,
                    const int n) {
    int gid = get_global_id(0);
    if (gid < n) {
        y[gid] = alpha * x[gid] + y[gid];
    }
}
```

请谨慎使用此类代码。

B. Public Header (`source/lib.h`)

c

```
#ifndef LIB_H
#define LIB_H

#include <stddef.h>

int ocl_vec_add(const float* a, const float* b, float* c, size_t n, const char* kernel_path);
int ocl_saxpy(float alpha, const float* x, float* y, size_t n, const char* kernel_path);

#endif // LIB_H
```

请谨慎使用此类代码。

C. Host OpenCL Implementation (`source/lib.c`)

Encapsulates file loading, program compilation with build-log diagnostics, buffer creation, kernel dispatch, and resource cleanup:

c

```
#include "lib.h"

#define CL_TARGET_OPENCL_VERSION 300
#include <CL/cl.h>
#include <stdio.h>
#include <stdlib.h>

static char* read_kernel_file(const char* path) {
    FILE* fp = fopen(path, "rb");
    if (!fp) {
        return NULL;
    }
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

    size_t size = (size_t)length;
    char* buffer = (char*)malloc(size + 1);
    if (!buffer) {
        fclose(fp);
        return NULL;
    }
    if (fread(buffer, 1, size, fp) != size) {
        free(buffer);
        fclose(fp);
        return NULL;
    }
    fclose(fp);
    buffer[size] = '\0';
    return buffer;
}

static int build_program(cl_context ctx, cl_device_id dev, const char* path, cl_program* out_prog) {
    char* src = read_kernel_file(path);
    if (!src) {
        return -1;
    }
    cl_int err = CL_SUCCESS;
    const char* src_ptr = src;
    cl_program prog = clCreateProgramWithSource(ctx, 1, &src_ptr, NULL, &err);
    free(src);
    if (err != CL_SUCCESS) {
        return -1;
    }
    err = clBuildProgram(prog, 1, &dev, "-cl-std=CL3.0", NULL, NULL);
    if (err != CL_SUCCESS) {
        size_t log_size = 0;
        clGetProgramBuildInfo(prog, dev, CL_PROGRAM_BUILD_LOG, 0, NULL, &log_size);
        if (log_size > 0) {
            char* log = (char*)malloc(log_size);
            if (log) {
                clGetProgramBuildInfo(prog, dev, CL_PROGRAM_BUILD_LOG, log_size, log, NULL);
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

int ocl_vec_add(const float* a, const float* b, float* c, size_t n, const char* kernel_path) {
    if (!a || !b || !c || n == 0) {
        return -1;
    }
    cl_int err = CL_SUCCESS;
    cl_platform_id platform = NULL;
    cl_device_id device = NULL;
    if (clGetPlatformIDs(1, &platform, NULL) != CL_SUCCESS ||
        clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, 1, &device, NULL) != CL_SUCCESS) {
        return -1;
    }
    cl_context ctx = clCreateContext(NULL, 1, &device, NULL, NULL, &err);
    if (err != CL_SUCCESS) {
        return -1;
    }
    cl_command_queue queue = clCreateCommandQueueWithProperties(ctx, device, 0, &err);
    if (err != CL_SUCCESS) {
        clReleaseContext(ctx);
        return -1;
    }
    cl_program prog = NULL;
    if (build_program(ctx, device, kernel_path, &prog) != 0) {
        clReleaseCommandQueue(queue);
        clReleaseContext(ctx);
        return -1;
    }

    size_t bytes = n * sizeof(float);
    cl_mem buf_a = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, (void*)a, &err);
    cl_mem buf_b = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, (void*)b, &err);
    cl_mem buf_c = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, bytes, NULL, &err);

    cl_kernel kernel = clCreateKernel(prog, "vec_add", &err);
    int count = (int)n;
    clSetKernelArg(kernel, 0, sizeof(cl_mem), &buf_a);
    clSetKernelArg(kernel, 1, sizeof(cl_mem), &buf_b);
    clSetKernelArg(kernel, 2, sizeof(cl_mem), &buf_c);
    clSetKernelArg(kernel, 3, sizeof(int), &count);

    size_t global_size = n;
    err = clEnqueueNDRangeKernel(queue, kernel, 1, NULL, &global_size, NULL, 0, NULL, NULL);
    if (err == CL_SUCCESS) {
        err = clEnqueueReadBuffer(queue, buf_c, CL_TRUE, 0, bytes, c, 0, NULL, NULL);
    }

    clReleaseKernel(kernel);
    clReleaseMemObject(buf_a);
    clReleaseMemObject(buf_b);
    clReleaseMemObject(buf_c);
    clReleaseProgram(prog);
    clReleaseCommandQueue(queue);
    clReleaseContext(ctx);
    return (err == CL_SUCCESS) ? 0 : -1;
}

int ocl_saxpy(float alpha, const float* x, float* y, size_t n, const char* kernel_path) {
    if (!x || !y || n == 0) {
        return -1;
    }
    cl_int err = CL_SUCCESS;
    cl_platform_id platform = NULL;
    cl_device_id device = NULL;
    if (clGetPlatformIDs(1, &platform, NULL) != CL_SUCCESS ||
        clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, 1, &device, NULL) != CL_SUCCESS) {
        return -1;
    }
    cl_context ctx = clCreateContext(NULL, 1, &device, NULL, NULL, &err);
    cl_command_queue queue = clCreateCommandQueueWithProperties(ctx, device, 0, &err);
    cl_program prog = NULL;
    if (build_program(ctx, device, kernel_path, &prog) != 0) {
        clReleaseCommandQueue(queue);
        clReleaseContext(ctx);
        return -1;
    }

    size_t bytes = n * sizeof(float);
    cl_mem buf_x = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, (void*)x, &err);
    cl_mem buf_y = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, bytes, y, &err);

    cl_kernel kernel = clCreateKernel(prog, "saxpy", &err);
    int count = (int)n;
    clSetKernelArg(kernel, 0, sizeof(float), &alpha);
    clSetKernelArg(kernel, 1, sizeof(cl_mem), &buf_x);
    clSetKernelArg(kernel, 2, sizeof(cl_mem), &buf_y);
    clSetKernelArg(kernel, 3, sizeof(int), &count);

    size_t global_size = n;
    err = clEnqueueNDRangeKernel(queue, kernel, 1, NULL, &global_size, NULL, 0, NULL, NULL);
    if (err == CL_SUCCESS) {
        err = clEnqueueReadBuffer(queue, buf_y, CL_TRUE, 0, bytes, y, 0, NULL, NULL);
    }

    clReleaseKernel(kernel);
    clReleaseMemObject(buf_x);
    clReleaseMemObject(buf_y);
    clReleaseProgram(prog);
    clReleaseCommandQueue(queue);
    clReleaseContext(ctx);
    return (err == CL_SUCCESS) ? 0 : -1;
}
```

请谨慎使用此类代码。

D. CLI Entry Point (`source/main.c`)

c

```
#include "lib.h"
#include <stdio.h>

#define N 4

int main(void) {
    float a[N] = {1.0f, 2.0f, 3.0f, 4.0f};
    float b[N] = {10.0f, 20.0f, 30.0f, 40.0f};
    float c[N] = {0.0f};

    if (ocl_vec_add(a, b, c, N, "kernels/vector_math.cl") != 0) {
        return 1;
    }
    printf("vec_add: %.1f %.1f %.1f %.1f\n", (double)c[0], (double)c[1], (double)c[2], (double)c[3]);

    if (ocl_saxpy(2.0f, a, c, N, "kernels/vector_math.cl") != 0) {
        return 1;
    }
    printf("saxpy:   %.1f %.1f %.1f %.1f\n", (double)c[0], (double)c[1], (double)c[2], (double)c[3]);
    return 0;
}
```

请谨慎使用此类代码。

---

5. Unit Tests (`test/CMakeLists.txt` & Test Source)

In `test/CMakeLists.txt`, link `c_opencl_lib`, copy `kernels/` next to the test binary, and use with `WORKING_DIRECTORY` so both `ctest` and VS Code's Test Explorer locate the binary and `.cl` files reliably:

cmake

```
add_executable(c_opencl_test source/c_opencl_test.c)
target_link_libraries(c_opencl_test PRIVATE c_opencl_lib)
target_compile_features(c_opencl_test PRIVATE c_std_99)

add_executable(vector_math_test source/vector_math_test.c)
target_link_libraries(vector_math_test PRIVATE c_opencl_lib)
target_compile_features(vector_math_test PRIVATE c_std_99)

add_custom_command(
    TARGET vector_math_test POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
        "${CMAKE_SOURCE_DIR}/kernels"
        "$<TARGET_FILE_DIR:vector_math_test>/kernels"
    COMMENT "Copying OpenCL kernels to test output directory..."
)

add_test(NAME c_opencl_test COMMAND $<TARGET_FILE:c_opencl_test>)

add_test(
    NAME vector_math_test
    COMMAND $<TARGET_FILE:vector_math_test>
    WORKING_DIRECTORY "$<TARGET_FILE_DIR:vector_math_test>"
)
```

请谨慎使用此类代码。

In `test/source/vector_math_test.c`:

c

```
#include "lib.h"
#include <math.h>

int main(void) {
    float a[4] = {1.0f, 2.0f, 3.0f, 4.0f};
    float b[4] = {4.0f, 3.0f, 2.0f, 1.0f};
    float c[4] = {0.0f};

    if (ocl_vec_add(a, b, c, 4, "kernels/vector_math.cl") != 0) {
        return 1;
    }
    for (int i = 0; i < 4; ++i) {
        if (fabsf(c[i] - 5.0f) > 1e-5f) {
            return 1;
        }
    }
    return 0;
}
```

请谨慎使用此类代码。

---

6. Build, Test, Run & Clean Workflows

bash

```
# 1. Configure using cmake-init's 'dev' preset
cmake --preset=dev

# 2. Build executable, tests, and run linters
cmake --build --preset=dev

# 3. Run unit tests
ctest --preset=dev --output-on-failure

# 4. Run the main demo executable
(cd build/dev && ./c_opencl)

# 5. Clean build artifacts when needed
rm -rf build
```

请谨慎使用此类代码。

- **In VS Code Remote WSL (`code .`):** Select **`dev`** as your **Configure**, **Build**, and **Test** preset via the Command Palette (`Ctrl+Shift+P`), then use **`F7`** to build, **`F5`** to debug with `gdb`, and the **Testing** sidebar icon to run `vector_math_test`.

Would you like to expand this `c_opencl` template further? Let me know if you want:

**More advanced OpenCL kernels** added to `kernels/` (such as `__local` memory tiled matrix multiplication, parallel reduction, or event-based timing)**Build-time kernel embedding** (converting `.cl` files into C headers via CMake so the binary has zero runtime file dependencies)