# > OpenCL

[OpenCL](https://www.khronos.org/opencl/) (Open Computing Language) is ==an open, royalty-free standard for parallel programming across different hardware types==—like CPUs, GPUs, DSPs, and FPGAs—maintained by the Khronos Group. Instead of locking your code to one specific GPU brand, it lets you write parallel compute code that can target many devices. [[1](https://www.khronos.org/opencl/), [2](https://www.intel.com/content/www/us/en/developer/tools/opencl/overview.html), [3](https://ulhpc-tutorials.readthedocs.io/en/latest/gpu/opencl/), [4](https://www.youtube.com/watch?v=BtMDkDEvE-A&t=18)]

How It Works

- **Host and Device:** Your main program runs on a **host** (usually the CPU) and offloads heavy parallel tasks to one or more **devices** (like a GPU or accelerator). [[1](https://engineering.purdue.edu/~smidkiff/ece563/NVidiaGPUTeachingToolkit/Mod20OpenCL/3rd-Edition-AppendixA-intro-to-OpenCL.pdf), [2](https://www.youtube.com/watch?v=OJX8baW2s3U&t=548)]
- **Kernels and Work-Items:** You write small parallel functions called **kernels** (based on C/C++). Thousands or millions of **work-items** (threads) execute the kernel in parallel, organized into **work-groups**. [[1](https://www.khronos.org/opencl/), [2](https://engineering.purdue.edu/~smidkiff/ece563/NVidiaGPUTeachingToolkit/Mod20OpenCL/3rd-Edition-AppendixA-intro-to-OpenCL.pdf), [3](https://www.youtube.com/watch?v=OJX8baW2s3U&t=548)]
- **Memory Hierarchy:** OpenCL manages data movement between host memory and device memory, with levels like global, constant, local (shared within a work-group), and private memory. [[1](https://www.youtube.com/watch?v=OJX8baW2s3U&t=548), [2](https://engineering.purdue.edu/~smidkiff/ece563/NVidiaGPUTeachingToolkit/Mod20OpenCL/3rd-Edition-AppendixA-intro-to-OpenCL.pdf)]
- **Compilation:** Kernels can be compiled at runtime from source, pre-compiled into binaries, or passed as SPIR-V. [[1](https://medium.com/@bcrodrigues/what-is-opencl-14fbec353e09), [2](https://www.khronos.org/opencl/)]

Common Uses & Trade-offs

- **Where it shines:** Image and video processing, computer vision, physics simulations, scientific computing, and data-parallel math. [[1](https://opencv.org/opencl/), [2](https://www.intel.com/content/www/us/en/developer/tools/opencl/overview.html), [3](https://medium.com/@bcrodrigues/what-is-opencl-14fbec353e09)]
- **Pros:** Cross-vendor portability across AMD, Intel, NVIDIA, ARM, CPUs, and FPGAs. [[1](https://www.reddit.com/r/OpenCL/comments/1de6nrk/is_opencl_still_relevant/), [2](https://ulhpc-tutorials.readthedocs.io/en/latest/gpu/opencl/)]
- **Trade-offs:** It is relatively low-level and verbose compared to higher-level abstractions, and tuning for peak speed can still vary by hardware driver. In [r/OpenCL](https://www.reddit.com/r/OpenCL/comments/1de6nrk/is_opencl_still_relevant/), commenters express mixed opinions on its overall relevance, though many note ongoing support across desktop/server GPUs and CPUs alongside Apple's deprecation of OpenCL on its own hardware. [[1](https://ulhpc-tutorials.readthedocs.io/en/latest/gpu/opencl/), [2](https://www.reddit.com/r/OpenCL/comments/1de6nrk/is_opencl_still_relevant/), [3](https://medium.com/@bcrodrigues/what-is-opencl-14fbec353e09)]

Are you looking into OpenCL for a specific project or setup? Let me know your:

- **Target hardware** (NVIDIA, AMD, Intel, ARM, CPU, etc.)
- **Programming language** (C, C++, Python, etc.)
- **Goal** (getting started, debugging, performance tuning, or comparing alternatives)

I can point you to the right setup steps, tools, or code examples.

# > more about OpenCL: history, core abstractions and adoption applications. also relationship to Pthreads, OpenMP, MPI, CUDA

[OpenCL](https://opencl.org/) **(Open Computing Language)** was conceived as a cross-vendor standard for heterogeneous parallel computing, bridging the gap between general-purpose CPUs and specialized accelerators (GPUs, FPGAs, DSPs) without vendor lock-in. [[1](https://www.modular.com/blog/democratizing-ai-compute-part-5-what-about-cuda-c-alternatives), [2](https://en.wikipedia.org/wiki/OpenCL), [3](https://dev.to/crr0004/opencl-the-first-approach-part-1-39h5)]

---

1. History & Evolution

- **Origins (2008):** Initially developed by Apple in collaboration with AMD, IBM, Intel, Qualcomm, and Nvidia. Apple submitted the draft to the [Khronos Group](https://www.khronos.org/opencl/) in June 2008 to create an open, vendor-neutral answer to Nvidia's proprietary CUDA. **OpenCL 1.0** launched in December 2008 and shipped commercially in Mac OS X Snow Leopard (2009). [[1](https://www.nvidia.com/content/gtc/documents/1409_gtc09.pdf), [2](https://en.wikipedia.org/wiki/OpenCL), [3](https://www.modular.com/blog/democratizing-ai-compute-part-5-what-about-cuda-c-alternatives)]
- **1.x Era (2010–2011):** **OpenCL 1.1** and **1.2** established the ubiquitous baseline for cross-platform compute, adding sub-buffers, device partitioning, and custom device support.
- **2.x Era (2013–2017):** **OpenCL 2.0** introduced major architectural leaps: Shared Virtual Memory (SVM), dynamic parallelism (device-side enqueue), pipes, and C11-style atomics. **OpenCL 2.1** added **SPIR-V** (Standard Portable Intermediate Representation) ingestion, decoupling kernel languages from runtime compilers, while **2.2** attempted a specialized OpenCL C++ kernel language. However, heavy mandatory hardware requirements slowed vendor adoption (notably, Nvidia stayed on OpenCL 1.2 for years, and Apple deprecated OpenCL in 2018 in favor of Metal). [[1](https://www.khronos.org/about/timeline), [2](https://en.wikipedia.org/wiki/OpenCL)]
- **3.x Era & Modern Shift (2020–Present):** Recognizing hardware fragmentation, **OpenCL 3.0** (2020) reset the mandatory baseline back to OpenCL 1.2 while making all 2.x/3.0 features **optional** and queryable at runtime. It also replaced the standalone OpenCL C++ spec with community-driven **C++ for OpenCL** (built on Clang/LLVM). **OpenCL 3.1** (2026) tightened the ecosystem around modern workloads by making SPIR-V support mandatory and adding AI inference extensions. [[1](https://daily.dev/posts/opencl-3-1-released-with-mandatory-spir-v-and-ai-inference-improvements-pcj3eclnn), [2](https://www.khronos.org/news/press/khronos-group-releases-opencl-3.0), [3](https://en.wikipedia.org/wiki/OpenCL)]

---

2. Core Abstractions

OpenCL structures heterogeneous execution around four interlocking models:

A. Platform Model

- **Host:** A standard CPU executing the host application (via C/C++ APIs) that orchestrates data transfers and dispatches work.
- **Compute Devices:** One or more accelerators (GPUs, CPUs, FPGAs) attached to the host.
- **Compute Units (CUs) & Processing Elements (PEs):** Each device is subdivided into CUs (analogous to GPU Streaming Multiprocessors or CPU cores), which in turn contain multiple PEs (SIMD lanes / ALUs) that execute instructions.

B. Execution Model

- **Kernels vs. Host Program:** Compute functions are written as **kernels** (in OpenCL C or C++ for OpenCL) and compiled either online at runtime or offline into **SPIR-V** binaries. [[1](https://en.wikipedia.org/wiki/OpenCL)]
- **NDRange & Work Hierarchy:** When the host enqueues a kernel, it defines a 1D, 2D, or 3D index space (**NDRange**).
    - **Work-Item:** The smallest unit of execution (analogous to a thread), identified by a unique global ID.
    - **Work-Group:** A tile of work-items executing concurrently on a single Compute Unit. Work-items in the same group can share local memory and synchronize via barriers.
    - **Sub-Group (optional):** A hardware-mapped subset of a work-group (equivalent to a CUDA _warp_ or AMD _wavefront_) allowing lockstep SIMD execution and fast shuffle operations.
- **Command Queues & Events:** The host submits commands (memory reads/writes, kernel launches) into **Command Queues** (in-order or out-of-order). **Events** form a Directed Acyclic Graph (DAG) of dependencies across queues and devices.

C. Memory Model

OpenCL exposes a relaxed-consistency, four-tier address space hierarchy: [[1](https://en.wikipedia.org/wiki/OpenCL)]

1. **Global Memory (`__global`):** Accessible by all work-items across the device and the host; high capacity, high latency.
2. **Constant Memory (`__constant`):** Read-only region of global memory cached aggressively by hardware.
3. **Local Memory (`__local`):** Fast, on-chip scratchpad memory shared exclusively among work-items within a single **work-group**.
4. **Private Memory (`__private`):** Per-work-item registers/stack inaccessible to other work-items. [[1](https://en.wikipedia.org/wiki/OpenCL)]

D. Synchronization & Consistency

- **Intra-Work-Group:** Work-items synchronize using work-group barriers (`barrier()` / `work_group_barrier()`) and memory fences. OpenCL provides **no** global barrier across different work-groups within a single kernel launch (global synchronization requires ending the kernel).
- **Memory Consistency:** Based on C11/C++11 memory ordering semantics (relaxed, acquire, release, sequentially consistent) scoped to work-items, work-groups, devices, or all-SVM-devices.

---

3. Adoption & Applications

While CUDA dominates data-center AI training, OpenCL remains deeply embedded in industries requiring **cross-vendor hardware portability, edge deployment, or non-Nvidia silicon**: [[1](https://dev.to/crr0004/opencl-the-first-approach-part-1-39h5), [2](https://www.modular.com/blog/democratizing-ai-compute-part-5-what-about-cuda-c-alternatives)]

- **Creative & Media Software:** GPU acceleration in cross-platform tools like **Blender** (historically), **DaVinci Resolve**, **Adobe Premiere/Photoshop** (legacy/cross-platform filters), **Darktable**, and **FFmpeg** hardware filtering.
- **Computer Vision & Image Processing:** Core backend for **OpenCV** (`UMat` Transparent API), enabling the same vision pipeline to run on Intel integrated GPUs, AMD Radeon, ARM Mali, and Qualcomm Adreno.
- **Mobile & Embedded Edge Compute:** Widely deployed on Android SoCs (Qualcomm Adreno, ARM Mali) and DSPs (Qualcomm Hexagon) for camera ISP pipelines, computational photography, and on-device inference.
- **FPGA High-Level Synthesis (HLS):** Used by **Intel FPGA SDK for OpenCL** and **AMD/Xilinx Vitis** to compile parallel C/C++ kernels directly into hardware pipelines without writing Verilog/VHDL.
- **Scientific & HPC Simulation:** Used in molecular dynamics (**OpenMM**, **LAMMPS**, **CP2K**), computational fluid dynamics, and astronomical imaging where supercomputers utilize AMD or Intel GPUs.
- **Foundation for Modern Toolchains:** OpenCL's execution and memory abstractions directly shaped **SYCL** (single-source C++ layer built atop OpenCL/Level Zero/CUDA), **Vulkan Compute**, and **SPIR-V**. [[1](https://www.khronos.org/opencl/), [2](https://en.wikipedia.org/wiki/List_of_OpenCL_applications), [3](https://www.modular.com/blog/democratizing-ai-compute-part-5-what-about-cuda-c-alternatives), [4](https://en.wikipedia.org/wiki/OpenCL)]

---

4. Relationship to Pthreads, OpenMP, MPI, and CUDA

These five technologies occupy different layers of the parallel computing stack—spanning **distributed clusters**, **shared-memory CPUs**, and **heterogeneous accelerators**. [[1](https://heather.cs.ucdavis.edu/~matloff/158/PLN/ParProcBook.pdf)]

| Dimension             | Pthreads                                    | OpenMP                                     | MPI                                          | OpenCL                                          | CUDA                                            |
| --------------------- | ------------------------------------------- | ------------------------------------------ | -------------------------------------------- | ----------------------------------------------- | ----------------------------------------------- |
| **Primary Target**    | Multicore CPUs (Shared Memory)              | Multicore CPUs + Offload Accelerators      | Distributed Clusters / Multi-Node            | Heterogeneous Devices (GPUs, CPUs, FPGAs, DSPs) | Nvidia GPUs Only                                |
| **Paradigm**          | Explicit OS Thread Management               | Compiler Directives (`#pragma`)            | Explicit Message Passing (`Send`/`Recv`)     | Host-Device Kernel Offload (SIMT/SIMD)          | Host-Device Kernel Offload (SIMT)               |
| **Abstraction Level** | Low-level (manual locks, mutexes, condvars) | High-level (fork-join loops, tasks)        | Mid-level (distributed memory decomposition) | Low-level (explicit buffers, command queues)    | Mid-to-Low-level (single-source C++ extensions) |
| **Memory Model**      | Uniform Shared Address Space                | Shared Address Space (plus target mapping) | Disjoint Private Address Spaces              | Explicit Host/Device Split + 4-Tier Hierarchy   | Unified/Explicit Host-Device + Shared/Global    |
| **Portability**       | POSIX OSs (Linux, macOS, BSD)               | Cross-compiler & cross-OS                  | Cross-network & supercomputer interconnects  | **Cross-vendor & cross-architecture**           | **Proprietary to Nvidia**                       |

4. Relationship to Pthreads, OpenMP, MPI, and CUDA

How They Relate & Combine in Practice

1. **OpenCL vs. CUDA (Direct Competitors):**
    - They share nearly identical hardware abstractions (`Work-Item` \(\leftrightarrow \) `Thread`, `Work-Group` \(\leftrightarrow \) `Thread Block`, `Local Memory` \(\leftrightarrow \) `Shared Memory`, `NDRange` \(\leftrightarrow \) `Grid`).
    - **Key Difference:** CUDA uses a **single-source** C++ syntax () tightly integrated with Nvidia's compiler (`nvcc`) and ecosystem (cuBLAS, cuDNN, TensorRT), giving much faster developer ergonomics and peak optimization on Nvidia hardware. OpenCL separates host API boilerplate from kernel strings/SPIR-V to guarantee portability across AMD, Intel, ARM, Qualcomm, and FPGAs. [[1](https://www.modular.com/blog/democratizing-ai-compute-part-5-what-about-cuda-c-alternatives), [2](https://en.wikipedia.org/wiki/OpenCL), [3](https://dev.to/crr0004/opencl-the-first-approach-part-1-39h5)]
2. **OpenCL vs. Pthreads (Task vs. Data Parallelism):**
    - **Pthreads** manages coarse-grained OS threads on a CPU with heavy context switches and explicit synchronization (mutexes, futexes, condition variables) suited for irregular, task-parallel systems code.
    - **OpenCL** manages millions of lightweight hardware-scheduled work-items designed for fine-grained data parallelism. On a CPU, an OpenCL runtime (like [PoCL](https://portablecl.org/) or Intel's CPU runtime) actually uses a Pthreads thread pool under the hood to execute work-groups across CPU cores.
3. **OpenCL vs. OpenMP (Explicit Offload vs. Directive-Based):**
    - Traditionally, **OpenMP** parallelized loops on shared-memory CPUs (`#pragma omp parallel for`). Since OpenMP 4.0+, it added `#pragma omp target` to offload loops to GPUs, making it a higher-level alternative to OpenCL. OpenMP prioritizes minimal code changes to sequential C/C++/Fortran, whereas OpenCL gives fine-grained control over device memory hierarchies and asynchronous command DAGs.
4. **OpenCL + MPI (Hierarchical Supercomputing):**
    - **MPI** and OpenCL are complementary, not competing. MPI handles **inter-node** communication across thousands of servers over InfiniBand/Ethernet, while OpenCL handles **intra-node** compute on each node's GPUs/accelerators. (For example, an MPI rank manages one GPU via an OpenCL context). [[1](https://ijaeml.supublication.com/article/swot-analysis-of-parallel-processing-apis-cuda-opencl-openmp-and-mpi-and-their-usage-in-various-companies/pdf), [2](https://www.khronos.org/opencl/), [3](https://heather.cs.ucdavis.edu/~matloff/158/PLN/ParProcBook.pdf)]

Would you like to explore any of these areas in greater depth? Let me know if you want to examine:

**Code & API mechanics** (e.g., side-by-side comparison of a vector addition or matrix multiplication in OpenCL vs. CUDA vs. OpenMP)**Modern successors** (how **SYCL**, **Vulkan Compute**, and **WebGPU** evolved from OpenCL's design)**Hardware mapping** (how OpenCL work-groups and memory spaces map onto actual GPU vs. CPU vs. FPGA silicon)

# > show me some materials/articles/books of OpenCL, from introduction to advanced level.

The most effective learning path for OpenCL moves from **official guides and introductory tutorials** to **textbooks covering parallel algorithms**, and finally to **low-level specifications and vendor optimization guides**.

---

1. Introductory Level (Foundations & Setup)

_Start here to understand the host-device boilerplate, build systems, and basic kernel syntax._

- **[Khronos OpenCL-Guide (GitHub)](https://github.com/KhronosGroup/OpenCL-Guide):** The official, community-maintained starter guide from the Khronos Group. It walks through setting up the OpenCL SDK with CMake on Linux and Windows, explains the programming model, and covers modern **OpenCL 3.0** and **C++ for OpenCL** basics.
- **[ULHPC Introduction to OpenCL Programming](https://ulhpc-tutorials.readthedocs.io/en/latest/gpu/opencl/):** A structured, hands-on academic tutorial covering GPU hardware basics, environment setup, and step-by-step vector/matrix exercises.
- **Book: _[OpenCL in Action](https://www.google.com/search?kgmid=%2Fg%2F12bvs50nq&q=opencl+in+action)_ by Matthew Scarpino (Manning):** Widely considered the most approachable first book. It breaks down the verbose host setup (platforms, contexts, command queues, buffers) step by step before moving into image processing, sorting, FFTs, and OpenGL interoperability.
- **Book: _[OpenCL Programming by Example](https://www.google.com/search?kgmid=%2Fg%2F1ywpjmcvv&q=opencl+programming+by+example)_ by Ravishekhar Banger & Koushik Bhattacharyya (Packt):** A compact, practical introduction that teaches core concepts through concrete algorithms like image convolution, histograms, Bitonic sort, and k-nearest neighbors.

---

2. Intermediate Level (Parallel Algorithms & Architecture)

_Once you can write working kernels, these resources focus on memory hierarchy optimization, work-group tiling, and real-world case studies._

- **Book: _[Heterogeneous Computing with OpenCL 2.0](https://www.google.com/search?kgmid=%2Fg%2F11h38lkh9l&q=heterogeneous+computing+with+opencl+2.0)_ by David R. Kaeli, Perhaad Mistry, Dana Schaa, & Dong Ping Zhang (Morgan Kaufmann):** The standard university textbook for heterogeneous computing. It teaches how OpenCL abstractions map onto real CPU, GPU, and APU silicon, alongside deep dives into Shared Virtual Memory (SVM), dynamic parallelism, and profiling.
- **Book: _[OpenCL Programming Guide](https://www.google.com/search?kgmid=%2Fg%2F12bmpr_qh&q=opencl+programming+guide)_ by Aaftab Munshi, Benedict R. Gaster, Timothy G. Mattson, James Fung, & Dan Ginsburg (Addison-Wesley):** Written by the original architects of the OpenCL specification. While dense in its API walkthroughs, Part II contains thorough case studies on Dijkstra’s algorithm, cloth/ocean physics simulations, optical flow, and sparse matrix-vector multiplication (SpMV).
- **Book: _[Using OpenCL: Programming Massively Parallel Computers](https://www.google.com/search?kgmid=%2Fg%2F12bm5x6z6&q=using+opencl%3A+programming+massively+parallel+computers)_ edited by Janusz Kowalik (IOS Press):** Useful if you are coming from HPC, as it explicitly frames OpenCL alongside MPI and OpenMP before tackling linear algebra, floating-point precision trade-offs, and debugging.

---

3. Advanced Level (Specifications, SPIR-V & Hardware Tuning)

_For systems engineers, compiler writers, and performance engineers squeezing peak throughput out of specific hardware._

- **[Khronos OpenCL Resource Guide](https://www.khronos.org/opencl/resources) & [OpenCL 3.0 Reference Guide](https://www.khronos.org/developers/linkto/opencl-3.0-reference-guide):** The primary hub for the complete **OpenCL 3.0 API, C Language, and Extension specifications**, as well as quick-reference cards for memory fences, atomics, and subgroup operations.
- **[Intel OpenCL Software Documentation](https://www.intel.com/content/www/us/en/developer/tools/opencl/documentation.html):** Offers deep architectural optimization guides (such as SIMD vectorization on CPUs, subgroup shuffles on integrated GPUs, and SYCL interoperability) that apply broadly to hardware-aware kernel tuning.
- **Book: _[OpenCL Programming and Architecture](https://www.google.com/search?kgmid=%2Fg%2F11xf4d8d58&q=opencl+programming+and+architecture)_ by Richard Johnson (HiTeX Press):** Covers modern architectural concerns, including offline **SPIR-V** compilation workflows, advanced asynchronous execution patterns, stencil computations, and multi-device workload scheduling.
- **Open-Source Runtimes & Compiler Toolchains (Code Reading):** Studying the source code of **[PoCL (Portable Computing Language)](https://portablecl.org/)** and **LLVM/Clang's `C++ for OpenCL` frontend** is one of the best ways to understand how OpenCL kernels are lowered into SPIR-V, LLVM IR, and native CPU/GPU machine instructions.

Would you like to narrow down this list based on how you plan to learn? Let me know:

- **Your preferred focus** (writing host/kernel code from scratch, performance tuning for specific hardware, or compiler/SPIR-V internals)
- **Your primary language** (C, C++, or Python via PyOpenCL)

I can recommend specific chapters, code repositories, or hands-on exercises to start with.

# > OpenCL C project setup and demonstration examples

To set up a clean **OpenCL C** project in your WSL Ubuntu playground, organize your host C code and `.cl` kernel files separately using CMake. This keeps your kernel syntax cleanly separated and matches how real-world OpenCL C applications load and compile kernels at runtime.

---

1. Project Layout

Inside `~/opencl-playground`, create a dedicated C project directory:

bash

```
mkdir -p ~/opencl-playground/opencl-c-demo/kernels
cd ~/opencl-playground/opencl-c-demo
```

请谨慎使用此类代码。

Your folder structure will look like this:
```
opencl-c-demo/
├── CMakeLists.txt
├── src/
│   └── main.c
└── kernels/
    └── demo_kernels.cl
```


---

2. Kernel File (`kernels/demo_kernels.cl`)

Create `kernels/demo_kernels.cl` containing two progressive examples:

1. **`vec_add`:** Basic 1D global memory access.
2. **`matmul_tiled`:** 2D work-group tiling using fast on-chip `__local` scratchpad memory and `barrier(CLK_LOCAL_MEM_FENCE)`.

```c
// Example 1: 1D Vector Addition
__kernel void vec_add(__global const float* a,
                      __global const float* b,
                      __global float* c,
                      const int n) {
    int gid = get_global_id(0);
    if (gid < n) {
        c[gid] = a[gid] + b[gid];
    }
}

// Example 2: Tiled Matrix Multiplication (C = A * B) using __local memory
#define TILE_SIZE 16

__kernel void matmul_tiled(__global const float* A,
                           __global const float* B,
                           __global float* C,
                           const int N) {
    int row = get_global_id(1);
    int col = get_global_id(0);
    int local_row = get_local_id(1);
    int local_col = get_local_id(0);

    __local float tileA[TILE_SIZE][TILE_SIZE];
    __local float tileB[TILE_SIZE][TILE_SIZE];

    float sum = 0.0f;
    int num_tiles = N / TILE_SIZE;

    for (int t = 0; t < num_tiles; ++t) {
        int tiled_col = t * TILE_SIZE + local_col;
        int tiled_row = t * TILE_SIZE + local_row;

        // Collaboratively load tiles from global memory into fast local memory
        tileA[local_row][local_col] = A[row * N + tiled_col];
        tileB[local_row][local_col] = B[tiled_row * N + col];

        // Wait until every work-item in the work-group finishes loading
        barrier(CLK_LOCAL_MEM_FENCE);

        for (int k = 0; k < TILE_SIZE; ++k) {
            sum += tileA[local_row][k] * tileB[k][local_col];
        }

        // Wait before overwriting local memory in the next tile iteration
        barrier(CLK_LOCAL_MEM_FENCE);
    }

    C[row * N + col] = sum;
}
```

请谨慎使用此类代码。

---

3. Host C Application (`src/main.c`)

Create `src/main.c`. It includes a reusable `load_kernel_source()` helper, compiler build-log diagnostics (essential when debugging `.cl` syntax errors), and runners for both kernels.

bash

```
mkdir -p src
```

请谨慎使用此类代码。

```c
#define CL_TARGET_OPENCL_VERSION 300
#include <CL/cl.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK_CL(err, msg) \
    if ((err) != CL_SUCCESS) { \
        fprintf(stderr, "OpenCL Error (%d): %s\n", (err), (msg)); \
        exit(EXIT_FAILURE); \
    }

// Helper to read a .cl file into a null-terminated string
char* load_kernel_source(const char* filename) {
    FILE* fp = fopen(filename, "rb");
    if (!fp) {
        fprintf(stderr, "Failed to open kernel file: %s\n", filename);
        exit(EXIT_FAILURE);
    }
    fseek(fp, 0, SEEK_END);
    size_t size = ftell(fp);
    rewind(fp);

    char* source = (char*)malloc(size + 1);
    fread(source, 1, size, fp);
    source[size] = '\0';
    fclose(fp);
    return source;
}

void run_vec_add(cl_context ctx, cl_command_queue queue, cl_program program) {
    cl_int err;
    const int N = 1024;
    size_t bytes = N * sizeof(float);

    float* h_a = (float*)malloc(bytes);
    float* h_b = (float*)malloc(bytes);
    float* h_c = (float*)malloc(bytes);
    for (int i = 0; i < N; ++i) {
        h_a[i] = (float)i;
        h_b[i] = 2.0f * i;
    }

    cl_mem d_a = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, h_a, &err);
    CHECK_CL(err, "clCreateBuffer d_a");
    cl_mem d_b = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, h_b, &err);
    CHECK_CL(err, "clCreateBuffer d_b");
    cl_mem d_c = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, bytes, NULL, &err);
    CHECK_CL(err, "clCreateBuffer d_c");

    cl_kernel kernel = clCreateKernel(program, "vec_add", &err);
    CHECK_CL(err, "clCreateKernel vec_add");

    clSetKernelArg(kernel, 0, sizeof(cl_mem), &d_a);
    clSetKernelArg(kernel, 1, sizeof(cl_mem), &d_b);
    clSetKernelArg(kernel, 2, sizeof(cl_mem), &d_c);
    clSetKernelArg(kernel, 3, sizeof(int), &N);

    size_t global_size = N;
    err = clEnqueueNDRangeKernel(queue, kernel, 1, NULL, &global_size, NULL, 0, NULL, NULL);
    CHECK_CL(err, "clEnqueueNDRangeKernel vec_add");

    clEnqueueReadBuffer(queue, d_c, CL_TRUE, 0, bytes, h_c, 0, NULL, NULL);

    printf("[vec_add]      C[10] = %.1f (expected 30.0)\n", h_c[10]);

    clReleaseKernel(kernel);
    clReleaseMemObject(d_a);
    clReleaseMemObject(d_b);
    clReleaseMemObject(d_c);
    free(h_a); free(h_b); free(h_c);
}

void run_matmul_tiled(cl_context ctx, cl_command_queue queue, cl_program program) {
    cl_int err;
    const int N = 64; // Must be a multiple of TILE_SIZE (16)
    size_t bytes = N * N * sizeof(float);

    float* h_A = (float*)malloc(bytes);
    float* h_B = (float*)malloc(bytes);
    float* h_C = (float*)malloc(bytes);
    for (int i = 0; i < N * N; ++i) {
        h_A[i] = 1.0f;
        h_B[i] = 2.0f;
    }

    cl_mem d_A = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, h_A, &err);
    cl_mem d_B = clCreateBuffer(ctx, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, bytes, h_B, &err);
    cl_mem d_C = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, bytes, NULL, &err);

    cl_kernel kernel = clCreateKernel(program, "matmul_tiled", &err);
    CHECK_CL(err, "clCreateKernel matmul_tiled");

    clSetKernelArg(kernel, 0, sizeof(cl_mem), &d_A);
    clSetKernelArg(kernel, 1, sizeof(cl_mem), &d_B);
    clSetKernelArg(kernel, 2, sizeof(cl_mem), &d_C);
    clSetKernelArg(kernel, 3, sizeof(int), &N);

    size_t global_size[2] = {(size_t)N, (size_t)N};
    size_t local_size[2]  = {16, 16}; // Matches TILE_SIZE = 16

    err = clEnqueueNDRangeKernel(queue, kernel, 2, NULL, global_size, local_size, 0, NULL, NULL);
    CHECK_CL(err, "clEnqueueNDRangeKernel matmul_tiled");

    clEnqueueReadBuffer(queue, d_C, CL_TRUE, 0, bytes, h_C, 0, NULL, NULL);

    // Each element is sum of N terms of (1.0 * 2.0) = 2 * N = 128.0
    printf("[matmul_tiled] C[0]  = %.1f (expected %.1f)\n", h_C[0], 2.0f * N);

    clReleaseKernel(kernel);
    clReleaseMemObject(d_A);
    clReleaseMemObject(d_B);
    clReleaseMemObject(d_C);
    free(h_A); free(h_B); free(h_C);
}

int main(void) {
    cl_int err;
    cl_platform_id platform;
    cl_device_id device;

    CHECK_CL(clGetPlatformIDs(1, &platform, NULL), "clGetPlatformIDs");
    CHECK_CL(clGetDeviceIDs(platform, CL_DEVICE_TYPE_ALL, 1, &device, NULL), "clGetDeviceIDs");

    char dev_name[128];
    clGetDeviceInfo(device, CL_DEVICE_NAME, sizeof(dev_name), dev_name, NULL);
    printf("Running on device: %s\n\n", dev_name);

    cl_context ctx = clCreateContext(NULL, 1, &device, NULL, NULL, &err);
    CHECK_CL(err, "clCreateContext");

    cl_command_queue queue = clCreateCommandQueueWithProperties(ctx, device, 0, &err);
    CHECK_CL(err, "clCreateCommandQueueWithProperties");

    char* source = load_kernel_source("kernels/demo_kernels.cl");
    cl_program program = clCreateProgramWithSource(ctx, 1, (const char**)&source, NULL, &err);
    CHECK_CL(err, "clCreateProgramWithSource");

    err = clBuildProgram(program, 1, &device, "-cl-std=CL3.0", NULL, NULL);
    if (err != CL_SUCCESS) {
        size_t log_size;
        clGetProgramBuildInfo(program, device, CL_PROGRAM_BUILD_LOG, 0, NULL, &log_size);
        char* log = (char*)malloc(log_size);
        clGetProgramBuildInfo(program, device, CL_PROGRAM_BUILD_LOG, log_size, log, NULL);
        fprintf(stderr, "Kernel Build Log:\n%s\n", log);
        free(log);
        return EXIT_FAILURE;
    }

    run_vec_add(ctx, queue, program);
    run_matmul_tiled(ctx, queue, program);

    free(source);
    clReleaseProgram(program);
    clReleaseCommandQueue(queue);
    clReleaseContext(ctx);
    return 0;
}
```

请谨慎使用此类代码。

---

4. Build Configuration (`CMakeLists.txt`)

Create `CMakeLists.txt` in `opencl-c-demo/` to link `OpenCL::OpenCL` and copy the `kernels/` folder next to the compiled executable automatically:

```cmake
cmake_minimum_required(VERSION 3.20)
project(opencl_c_demo C)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)

find_package(OpenCL REQUIRED)

add_executable(opencl_demo src/main.c)
target_link_libraries(opencl_demo PRIVATE OpenCL::OpenCL)

# Copy kernels directory into build folder so relative paths always work
add_custom_command(TARGET opencl_demo POST_BUILD
    COMMAND ${CMAKE_COMMAND} -E copy_directory
    ${CMAKE_SOURCE_DIR}/kernels $<TARGET_FILE_DIR:opencl_demo>/kernels
)
```

请谨慎使用此类代码。

---

5. Compile and Run

Build and execute from `~/opencl-playground/opencl-c-demo`:

```bash
cmake -B build && cmake --build build
cd build && ./opencl_demo
```

请谨慎使用此类代码。

**Expected Output:**
```text
Running on device: cpu-...

[vec_add]      C[10] = 30.0 (expected 30.0)
[matmul_tiled] C[0]  = 128.0 (expected 128.0)
```

请谨慎使用此类代码。

Would you like to expand this C project with more OpenCL patterns or tooling? Let me know if you want:

**Additional kernel demonstrations** (e.g., parallel tree reduction, image 2D convolution, or atomic histogramming)**Event-based GPU/CPU profiling** (using `CL_QUEUE_PROFILING_ENABLE` and `clGetEventProfilingInfo` to measure exact kernel execution time in nanoseconds)**Offline SPIR-V compilation** (compiling `demo_kernels.cl` into `.spv` binaries via `clang` + `llvm-spirv` and loading with `clCreateProgramWithIL`)