# OpenCL Playground

# Setup

WSL Ubuntu 26.06
```shell
# Base OpenCL Dev Tools & Loader
$ sudo apt update && sudo apt upgrade -y
$ sudo apt install -y build-essential cmake opencl-headers ocl-icd-opencl-dev clinfo
# Runtime: PoCL on CPU 
$ sudo apt install -y pocl-opencl-icd
# Verify
$ clinfo -l
Platform #0: Portable Computing Language
 `-- Device #0: cpu-haswell-13th Gen Intel(R) Core(TM) i9-13900H

# PyOpenCL
$ sudo apt install -y python3 python3-pip python3-venv python3-dev
$ sudo apt install -y python3-pyopencl
# Verify
$ pip install --break-system-packages siphash24
$ python3 -c "import pyopencl as cl; print(cl.get_platforms())"
[<pyopencl.Platform 'Portable Computing Language' at 0x784f0e7c8008>]
```

# PyOpenCL
* https://github.com/inducer/pyopencl

```shell
$ python3 -m venv .venv
$ source .venv/bin/activate

$ pip install --upgrade pip
$ pip install pyopencl numpy siphash24

$ python -c "import pyopencl as cl; print(cl.get_platforms())"
[<pyopencl.Platform 'Portable Computing Language' at 0x74d425081008>]
```