# c_opencl

This is the c_opencl project.

<!-- CPP
$ sudo apt update
$ sudo apt install -y build-essential ninja-build cmake
$ sudo apt install -y clang-tidy
$ sudo apt install -y cppcheck
$ sudo apt install -y gdb

$ pip install --break-system-packages cmake-init
$ pip install --break-system-packages conan

$ cmake-init c_opencl
# Detect default compiler profile (only needed once)
$ conan profile detect --force
# Generate conan_toolchain.cmake into the ./conan subfolder
$ conan install .  --build=missing -s build_type=Debug
-->

```shell
$ cmake-init --c -e c_opencl
```



VS Code Setup
- Run CMake: Select Configure Preset and choose dev.
- Run CMake: Select Build Preset and choose dev.
- Run CMake: Select Test Preset and choose dev.

Logging
- [rxi/log.c](https://github.com/rxi/log.c): A simple logging library implemented in C99.

# Building and installing

See the [BUILDING](BUILDING.md) document.

# Contributing

See the [CONTRIBUTING](CONTRIBUTING.md) document.

# Licensing

<!--
Please go to https://choosealicense.com/licenses/ and choose a license that
fits your needs. The recommended license for a project of this type is the
GNU AGPLv3.
-->
