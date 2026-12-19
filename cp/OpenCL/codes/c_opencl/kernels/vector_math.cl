// Element-wise vector addition: c[i] = a[i] + b[i]
// __global: resides in device global memory (accessible by all work-items)
// __global const: read-only buffer, allowing hardware cache optimizations
__kernel void vec_add(__global const float* a,
                      __global const float* b,
                      __global float* c,
                      const int n)
{
    // Query this work-item's unique 1D index across the global NDRange
  int gid = get_global_id(0);

  // Bounds check: global work size may be padded beyond array length 'n'
  if (gid < n) {
    c[gid] = a[gid] + b[gid];
  }
}

// Single-Precision A*X Plus Y (SAXPY): y[i] = alpha * x[i] + y[i]
// Scalar arguments like 'alpha' and 'n' are passed directly by value into private/constant registers
__kernel void saxpy(const float alpha,
                    __global const float* x,
                    __global float* y,
                    const int n)
{
  int gid = get_global_id(0);

  // Perform in-place update on global buffer 'y'
  if (gid < n) {
    y[gid] = alpha * x[gid] + y[gid];
  }
}
