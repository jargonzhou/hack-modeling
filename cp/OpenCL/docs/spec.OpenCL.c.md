# OpenCL C Language Specification
* https://registry.khronos.org/OpenCL/specs/unified/html/OpenCL_C.html

# 6. The OpenCL C Programming Language/OpenCL C编程语言
## 6.1. Unified Specification/统一规范
## 6.2. Optional functionality/可选的功能
- 6.2.1. Features
- 6.2.2. Extensions
## 6.3. Supported Data Types/支持的数据乐喜水果
- 6.3.1. Built-in Scalar Data Types
- 6.3.2. Built-in Vector Data Types
- 6.3.3. Other Built-in Data Types
- 6.3.4. Reserved Data Types
- 6.3.5. Alignment of Types
- 6.3.6. Vector Literals
- 6.3.7. Vector Components
- 6.3.8. Aliasing Rules
- 6.3.9. Keywords
## 6.4. Conversions and Type Casting/转换和类型强制转换
- 6.4.1. Implicit Conversions
- 6.4.2. Explicit Casts
- 6.4.3. Explicit Conversions
- 6.4.4. Reinterpreting Data as Another Type
- 6.4.5. Pointer Casting
- 6.4.6. Usual Arithmetic Conversions
## 6.5. Operators/操作符
- 6.5.1. Arithmetic Operators
- 6.5.2. Unary Operators
- 6.5.3. Pre- and Post-Operators
- 6.5.4. Relational Operators
- 6.5.5. Equality Operators
- 6.5.6. Bitwise Operators
- 6.5.7. Logical Operators
- 6.5.8. Unary Logical Operator
- 6.5.9. Ternary Selection Operator
- 6.5.10. Shift Operators
- 6.5.11. Sizeof Operator
- 6.5.12. Comma Operator
- 6.5.13. Indirection Operator
- 6.5.14. Address Operator
- 6.5.15. Assignment Operator
## 6.6. Vector Operations/向量操作
## 6.7. Address Space Qualifiers/地址空间限定符
- 6.7.1. __global (or global)
- 6.7.2. __local (or local)
- 6.7.3. __constant (or constant)
- 6.7.4. __private (or private)
- 6.7.5. The Generic Address Space
- 6.7.6. Usage for Declaration Scopes and Variable Types
- 6.7.7. Initialization
- 6.7.8. Inference
- 6.7.9. Address Space Conversions
## 6.8. Access Qualifiers/访问限定符
## 6.9. Function Qualifiers/函数限定符
- 6.9.1. __kernel (or kernel)
- 6.9.2. Optional Attribute Qualifiers
## 6.10. Storage-Class Specifiers/存储类说明符
## 6.11. Restrictions/限制
## 6.12. Preprocessor Directives and Macros/预处理器指令与宏
- 6.12.1. Preprocessor Directives for Optional Extensions
## 6.13. Attribute Qualifiers/属性限定符
- 6.13.1. Specifying Attributes of Types
- 6.13.2. Specifying Attributes of Functions
- 6.13.3. Specifying Attributes of Variables
- 6.13.4. Specifying Attributes of Blocks and Control-Flow-Statements
- 6.13.5. Specifying Attribute for Unrolling Loops
## 6.14. Blocks/块
- 6.14.1. Declaring and Using a Block
- 6.14.2. Declaring a Block Reference
- 6.14.3. Block Literal Expressions
- 6.14.4. Control Flow
- 6.14.5. Restrictions
## 6.15. Built-in Functions/内置函数
- 6.15.1. Work-Item Functions
- 6.15.2. Math Functions
- 6.15.3. Integer Functions
- 6.15.4. Common Functions
- 6.15.5. Geometric Functions
- 6.15.6. Relational Functions
- 6.15.7. Vector Data Load and Store Functions
- 6.15.8. Synchronization Functions
- 6.15.9. Legacy Explicit Memory Fence Functions
- 6.15.10. Address Space Qualifier Functions
- 6.15.11. Async Copies From Global to Local Memory, Local to Global Memory, and Prefetch
- 6.15.12. Atomic Functions
- 6.15.13. Miscellaneous Vector Functions
- 6.15.14. printf
- 6.15.15. Image Read and Write Functions
- 6.15.16. Work-group Collective Functions
- 6.15.17. Work-group Collective Uniform Arithmetic Functions
- 6.15.18. Pipe Functions
- 6.15.19. Enqueuing Kernels
- 6.15.20. Sub-Group Functions
- 6.15.21. Kernel Clock Functions


# 7. OpenCL Numerical Compliance/OpenCL数值合规性
## 7.1. Rounding Modes/舍入模式
## 7.2. INF, NaN and Denormalized Numbers/无穷大,非数与非规格化数
## 7.3. Floating-Point Exceptions/浮点异常
## 7.4. Relative Error as ULPs/以末位单位表示的相对误差
## 7.5. Edge Case Behavior/边界场景的行为
- 7.5.1. Additional Requirements Beyond C99 TC2
- 7.5.2. Changes to C99 TC2 Behavior
- 7.5.3. Edge Case Behavior in Flush to Zero Mode


# 8. Image Addressing and Filtering/图像寻址与过滤
## 8.1. Image Coordinates/图像坐标
## 8.2. Addressing and Filter Modes/寻址与过滤模式
## 8.3. Conversion Rules/转换规则
- 8.3.1. Conversion Rules for Normalized Integer Channel Data Types
- 8.3.2. Conversion Rules for Half-Precision Floating-Point Channel Data Type
- 8.3.3. Conversion Rules for Floating-Point Channel Data Type
- 8.3.4. Conversion Rules for Signed and Unsigned Integer Channel Data Types
- 8.3.5. Conversion Rules for sRGBA and sBGRA Images
## 8.4. Selecting an Image From an Image Array/从图像数组中选择图像

# 9. Normative References/规范性引用
# Appendix A: Changes to OpenCL
- Summary of Changes to OpenCL 3.0
- Summary of Changes from OpenCL 3.0 to OpenCL 3.1

