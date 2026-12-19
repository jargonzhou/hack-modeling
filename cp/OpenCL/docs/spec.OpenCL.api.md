# OpenCL API Specification
* https://registry.khronos.org/OpenCL/specs/unified/html/OpenCL_API.html

# 1. Introduction
## 1.1. Version Numbers
## 1.2. Unified Specification
## 1.3. Document Conventions
- 1.3.1. Normative Requirements
- 1.3.2. Error Codes
- 1.3.3. String Representation

# 2. Glossary

# 3. The OpenCL Architecture/OpenCL体系结构
## 3.1. Platform Model/平台模型
## 3.2. Execution Model/执行模型
- 3.2.1. Mapping Work-items Onto an ND-range
- 3.2.2. Execution of Kernel-instances
- 3.2.3. Device-Side Enqueue
- 3.2.4. Synchronization
- 3.2.5. Categories of Kernels
## 3.3. Memory Model/内存模型
- 3.3.1. Fundamental Memory Regions
- 3.3.2. Memory Objects
- 3.3.3. Lifetime of Shared Direct3D Memory Objects
- 3.3.4. Lifetime of Shared OpenCL/OpenGL Memory Objects
- 3.3.5. Shared Virtual Memory
- 3.3.6. Memory Consistency Model for OpenCL 1.x
- 3.3.7. Memory Consistency Model for OpenCL 2.x
- 3.3.8. Overview of Atomic and Fence Operations
- 3.3.9. Memory Ordering Rules
## 3.4. The OpenCL Framework/OpenCL框架
- 3.4.1. Mixed Version Support
- 3.4.2. Backwards Compatibility
- 3.4.3. Versioning
- 3.4.4. Valid Usage and Undefined Behavior

# 4. The OpenCL Platform Layer/OpenCL平台层
## 4.1. Querying Platform Info/查询平台信息
## 4.2. Querying Devices/查询设备
- 4.2.1. Required OpenCL Extensions
- 4.2.2. Sharing DirectX9 Media Surfaces With OpenCL Images
- 4.2.3. Sharing Direct3D 10 Resources With OpenCL Memory Objects
- 4.2.4. Sharing Direct3D 11 Resources With OpenCL Memory Objects
## 4.3. Partitioning a Device/设备分区
## 4.4. Contexts/上下文
## 4.5. Extension Function Pointers/扩展的函数指针

# 5. The OpenCL Runtime/OpenCL运行时
## 5.1. Command-Queues/命令队列
## 5.2. Buffer Objects/缓冲区对象
- 5.2.1. Creating Buffer Objects
- 5.2.2. Reading, Writing and Copying Buffer Objects
- 5.2.3. Filling Buffer Objects
- 5.2.4. Mapping Buffer Objects
- 5.2.5. Creating Buffer Objects From Direct3D Buffer Resources
- 5.2.6. Creating Buffer Objects From OpenGL Buffer Objects
## 5.3. Image Objects/图像对象
- 5.3.1. Creating Image Objects
- 5.3.2. Querying List of Supported Image Formats
- 5.3.3. Mapping to External Image Formats
- 5.3.4. Reading, Writing and Copying Image Objects
- 5.3.5. Filling Image Objects
- 5.3.6. Copying Between Image and Buffer Objects
- 5.3.7. Mapping Image Objects
- 5.3.8. Specifying Mipmap Levels to Image Operations
- 5.3.9. Image Object Queries
- 5.3.10. Creating Image Objects From DirectX 9 Media Resources
- 5.3.11. Creating Image Objects From Direct3D Textures and Resources
- 5.3.12. Creating Image Objects From EGL Images
- 5.3.13. Creating Image Objects From OpenGL Textures and Renderbuffers
- 5.3.14. Querying Image Requirements
## 5.4. Pipes/管道
- 5.4.1. Creating Pipe Objects
- 5.4.2. Pipe Object Queries
## 5.5. Memory Objects/内存对象
- 5.5.1. Retaining and Releasing Memory Objects
- 5.5.2. Descriptions of External Memory Handle Types
- 5.5.3. Unmapping Mapped Memory Objects
- 5.5.4. Accessing Mapped Regions of a Memory Object
- 5.5.5. Migrating Memory Objects
- 5.5.6. Memory Object Queries
- 5.5.7. Querying Media Surface Properties of Memory Objects Created From DirectX 9 Media Surfaces
- 5.5.8. Querying Direct3D Properties of Memory Objects Created From Direct3D Resources
- 5.5.9. Querying OpenGL Object Information From an OpenCL Memory Object
- 5.5.10. Sharing Memory Objects Created From Media Surfaces Between a Media Adapter and OpenCL
- 5.5.11. Sharing Memory Objects Created From Direct3D Resources Between Direct3D and OpenCL Contexts
- 5.5.12. Sharing Memory Objects Created From EGL Resources Between EGL and OpenCL Contexts
- 5.5.13. Acquiring, Releasing, and Synchronizing Access to Shared OpenCL/OpenGL Memory Objects
## 5.6. Shared Virtual Memory/共享虚拟内存
- 5.6.1. SVM Sharing Granularity: Coarse- and Fine- Grained Sharing
- 5.6.2. Memory Consistency for SVM Allocations
## 5.7. Sampler Objects/采样器对象
- 5.7.1. Creating Sampler Objects
- 5.7.2. Sampler Object Queries
## 5.8. Program Objects/程序对象
- 5.8.1. Creating Program Objects
- 5.8.2. Retaining and Releasing Program Objects
- 5.8.3. Setting SPIR-V Specialization Constants
- 5.8.4. Building Program Executables
- 5.8.5. Separate Compilation and Linking of Programs
- 5.8.6. Compiler Options
- 5.8.7. Linker Options
- 5.8.8. Unloading the OpenCL Compiler
- 5.8.9. Program Object Queries
## 5.9. Kernel Objects/kernel对象
- 5.9.1. Creating Kernel Objects
- 5.9.2. Setting Kernel Arguments
- 5.9.3. Copying Kernel Objects
- 5.9.4. Kernel Object Queries
## 5.10. Executing Kernels/执行kernel
## 5.11. Event Objects/事件对象
- 5.11.1. Creating, Waiting for, and Releasing Event Objects
## 5.12. Markers, Barriers and Waiting for Events/标记, 栅栏, 等待事件
## 5.13. Semaphores/信号量
- 5.13.1. Semaphore Types
- 5.13.2. Creating Semaphores
- 5.13.3. Exporting Semaphore External Handles
- 5.13.4. Importing Semaphore External Handles
- 5.13.5. Descriptions of External Semaphore Handle Types
- 5.13.6. Waiting On and Signaling Semaphores
- 5.13.7. Retaining and Releasing Semaphores
- 5.13.8. Semaphore Queries
## 5.14. Out-of-Order Execution of Kernels and Memory Object Commands/kernel和内存对象命令的乱序执行
## 5.15. Profiling Operations on Memory Objects and Kernels/内存对象和kernel的性能分析操作


## 5.16. Flush and Finish/刷出与完成
## 5.17. Command-Buffers/命令缓冲区
- 5.17.1. Command-Buffers and Multiple Devices
- 5.17.2. Command-Buffer Lifecycle
- 5.17.3. Creating Command-Buffer Objects
- 5.17.4. Enqueuing a Command-Buffer
- 5.17.5. Recording Commands to a Command-Buffer
- 5.17.6. Remapping Command-Buffers
- 5.17.7. Mutable Commands
- 5.17.8. Command-Buffer Queries
## 5.18. Querying Devices That Support Sharing With OpenGL/查询支持OpenGL共享的设备

# 6. Associated OpenCL Specifications
## 6.1. The OpenCL C Kernel Language
## 6.2. SPIR-V Intermediate Language
## 6.3. Extensions to OpenCL

# 7. OpenCL Embedded Profile

# Appendix A: Host environment and thread safety
- Shared OpenCL Objects
- Multiple Host Threads
- Global Constructors and Destructors
# Appendix B: Portability
# Appendix C: Application Data Types
- Supported Application Scalar Data Types
- Supported Application Vector Data Types
- Alignment of Application Data Types
- Vector Literals
- Vector Components
- Named Vector Components Notation
- High/Low Vector Component Notation
- Native Vector Type Notation
- Implicit Conversions
- Explicit Casts
- Other Operators and Functions
- Application Constant Definitions
# Appendix D: Checking for Memory Copy Overlap
# Appendix E: Changes to OpenCL
- Summary of Changes from OpenCL 1.0 to OpenCL 1.1
- Summary of Changes from OpenCL 1.1 to OpenCL 1.2
- Summary of Changes from OpenCL 1.2 to OpenCL 2.0
- Summary of Changes from OpenCL 2.0 to OpenCL 2.1
- Summary of Changes from OpenCL 2.1 to OpenCL 2.2
- Summary of Changes from OpenCL 2.2 to OpenCL 3.0
- Summary of Changes from OpenCL 3.0 to OpenCL 3.1
# Appendix F: Error Codes
# Appendix G: Other Miscellaneous Enums
# Appendix H: OpenCL 3.0 Backwards Compatibility
- Shared Virtual Memory
- Memory Consistency Model
- Device-Side Enqueue
- Pipes
- Program Scope Global Variables
- Non-Uniform Work-groups
- Read-Write Images
- Creating 2D Images From Buffers
- sRGB Images
- Depth Images
- Device and Host Timer Synchronization
- Intermediate Language Programs
- Sub-groups
- Program Initialization and Clean-Up Kernels
- 3D Image Writes
- Work-group Collective Functions
- Generic Address Space
- Language Features That Were Already Optional
# Appendix I: OpenCL Extensions (Informative)
- Naming Convention for Optional Extensions
- Header Conventions for Optional Extensions
- Experimental Extensions
- Extension Dependencies
- List of Current Extensions
- List of Experimental Extensions
- List of Deprecated Extensions