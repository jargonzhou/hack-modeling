# OpenCL(Open Computing Language)
* https://www.khronos.org/opencl/

> OpenCL™ (Open Computing Language) is an open, royalty-free standard for cross-platform, parallel programming of diverse accelerators found in supercomputers, cloud servers, personal computers, mobile devices and embedded platforms. OpenCL greatly improves the speed and responsiveness of a wide spectrum of applications in numerous market categories including professional creative tools, scientific and medical software, vision processing, and neural network training and inferencing.

# Specification & Key Resources

- [Specification](https://registry.khronos.org/OpenCL/) - in the OpenCL registry (HTML and PDF).
- [Software Development Kit (SDK)](https://github.com/KhronosGroup/OpenCL-SDK) - all the components needed to develop OpenCL applications (headers, bindings, loader, utility libraries, samples and more).
- [OpenCL Guide](https://github.com/KhronosGroup/OpenCL-Guide) - an introductory read that covers the background and key concepts of OpenCL.
- [OpenCL 3.1 Reference Pages](https://registry.khronos.org/OpenCL/specs/unified/html/OpenCL_API.html) - indexed reference to the API.
- [OpenCL 3.0 Quick Reference Card](https://www.khronos.org/files/opencl30-reference-guide.pdf) - handy guide to the API functions and the OpenCL C language.
- [Clang Support](https://clang.llvm.org/docs/UsersManual.html#opencl-features) - Clang can be used to compile OpenCL kernels for execution on a device.
- [OpenCL Intercept Layer](https://github.com/intel/opencl-intercept-layer) - intercept and modify OpenCL calls for debugging and performance analysis.
- [SPIR-V](https://www.khronos.org/spirv/) - OpenCL code can be compiled to run on any device supporting the Khronos SPIR-V portable intermediate representation.
- [OpenCL Conformance Test Suite (CTS)](https://github.com/KhronosGroup/OpenCL-CTS) - helps to create a reliable platform for developers.
- [OpenCL on GPUInfo.org](https://opencl.gpuinfo.org/download.php) - reads and displays OpenCL information and uploads to the database.

# Khronos OpenCL Registry

OpenCL Unified Specifications

The latest version of OpenCL is OpenCL 3.1.

The OpenCL specifications are now unified so they describe OpenCL 3.1 and all previous versions of OpenCL, and include khr and some ext extensions integrated into the core API and C language specifications.

- OpenCL API Specification ([HTML](https://registry.khronos.org/OpenCL/specs/unified/html/OpenCL_API.html)) ([PDF](https://registry.khronos.org/OpenCL/specs/unified/pdf/OpenCL_API.pdf)) (Sep 17, 2026).
- OpenCL C Language Specification ([HTML](https://registry.khronos.org/OpenCL/specs/unified/html/OpenCL_C.html)) ([PDF](https://registry.khronos.org/OpenCL/specs/unified/pdf/OpenCL_C.pdf)) (Sep 17, 2026).
- OpenCL SPIR-V Environment Specification ([HTML](https://registry.khronos.org/OpenCL/specs/unified/html/OpenCL_Env.html)) ([PDF](https://registry.khronos.org/OpenCL/specs/unified/pdf/OpenCL_Env.pdf)) (Sep 17, 2026).
- [OpenCL Reference Pages.](https://registry.khronos.org/OpenCL/specs/unified/refpages/man/html/)
- [OpenCL 3.0 Reference Guide.](https://www.khronos.org/files/opencl30-reference-guide.pdf)

Related Specifications and Resources
- C language header files for the OpenCL API are in the [OpenCL-Headers](https://github.com/KhronosGroup/OpenCL-Headers) GitHub repository.
- Header files providing C++ bindings for the OpenCL API are in the [OpenCL-CLHPP](https://www.github.com/KhronosGroup/OpenCL-CLHPP) GitHub repository.
    - [Doxygen documentation](https://khronosgroup.github.io/OpenCL-CLHPP/) for the C++ bindings is also available.
- An OpenCL Installable Client Driver (ICD) Loader can be obtained from the [OpenCL-ICD-Loader](https://github.com/KhronosGroup/OpenCL-ICD-Loader) GitHub repository.
    - OpenCL ICD Installation Guide Specification ([HTML](https://registry.khronos.org/OpenCL/specs/2.2/html/OpenCL_ICD_Installation.html)) ([PDF](https://registry.khronos.org/OpenCL/specs/2.2/pdf/OpenCL_ICD_Installation.pdf))
- The Standard Portable Intermediate Representation (SPIR-V) specification is in the [SPIR-V Registry](https://registry.khronos.org/spir-v/).
    - The [OpenCL Extended Instruction Set for SPIR-V](https://registry.khronos.org/SPIR-V/) is included as part of the SPIR-V registry.
- The SYCL specification is found in the [SYCL Registry](https://registry.khronos.org/SYCL/).

# OpenCL Guide

How Does OpenCL Work?
- kernel programs/kernels
- framework API
  - Platform Layer API: run on host CPU
  - Runtime API: compile kernerls fro compute device, load and execute
- A complete sequence for executing an OpenCL program is:
  - Query for available OpenCL platforms and devices/查询可用OpenCL平台和设备
  - Create a context for one or more OpenCL devices in a platform/创建设备在平台中的上下文
  - Create and build programs for OpenCL devices in the context/创建和构建上下文中设备程序
  - Select kernels to execute from the programs/从程序中选择kernel执行
  - Create memory objects for kernels to operate on/创建kernel操作的内存对象
  - Create command queues to execute commands on an OpenCL device/创建设备上执行的命令队列
  - Enqueue data transfer commands into the memory objects, if needed/如果有, 数据传输命令入队内存对象
  - Enqueue kernels into the command queue for execution/kernel入命令队列执行
  - Enqueue commands to transfer data back to the host, if needed/如果有, 迁移数据回主机命令入队

Programming OpenCL Kernels
- host code: C, C++, Python
- device kernel code: OpenCL C (based on C99)
  - online compilation: ingested and compiled by OpenCL driver during execution of an app using Runtime API calls.
  - offline compilation: pre-compile kernel programs into binary format that a driver can ingests.
    - driver compiled online kernels, app use `clGetProgramInfo` call to retrieve: later reload instead of re-compile
    - invoke compiler before OpenCL app execute: generate binaries to load and run on device during app execution
    - SPIR-V: The Standard IR for Parallel Compute and Graphics

OpenCL Programming Model
- Platform Model
- Execution Model
- Memory Model
  - Host memory: Host
  - Global/Constant memory: on Compute Device
  - Local memory: on Computer Unit(Work-Group)
  - Private memory: on Processing Element(Work-Item)
![OpenCL Memory Model](https://github.com/KhronosGroup/OpenCL-Guide/raw/main/images/memory_model.jpg)

C++ for OpenCL

OpenCL 3.0

Offline Compilation of OpenCL Kernel Sources
- clang, llvm-spirv: OpenCL Driver
- clspv: Vulkan Driver
- SPIR-V Tools: spirv-opt, spirv-link, spirv-dis/spirv-as, spirv-val

# See Also
