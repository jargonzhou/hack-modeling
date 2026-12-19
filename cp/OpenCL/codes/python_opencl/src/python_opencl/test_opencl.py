import numpy as np
import pyopencl as cl

# 1. Create context and command queue (automatically picks PoCL)
ctx = cl.create_some_context(interactive=False)
queue = cl.CommandQueue(ctx)

# 2. Prepare host data
a = np.arange(1024, dtype=np.float32)
b = np.full(1024, 2.0, dtype=np.float32)

# 3. Allocate device buffers
mf = cl.mem_flags
a_buf = cl.Buffer(ctx, mf.READ_ONLY | mf.COPY_HOST_PTR, hostbuf=a)
b_buf = cl.Buffer(ctx, mf.READ_ONLY | mf.COPY_HOST_PTR, hostbuf=b)
res_buf = cl.Buffer(ctx, mf.WRITE_ONLY, a.nbytes)

# 4. Compile and run kernel
prg = cl.Program(ctx, """
__kernel void add(__global const float *a,
                  __global const float *b,
                  __global float *res) {
    int gid = get_global_id(0);
    res[gid] = a[gid] + b[gid];
}
""").build()

prg.add(queue, a.shape, None, a_buf, b_buf, res_buf)

# 5. Read back results
res = np.empty_like(a)
cl.enqueue_copy(queue, res, res_buf)

print("Device:", ctx.devices[0].name)
# Device: cpu-haswell-13th Gen Intel(R) Core(TM) i9-13900H
print("First 5 results:", res[:5])
# First 5 results: [2. 3. 4. 5. 6.]