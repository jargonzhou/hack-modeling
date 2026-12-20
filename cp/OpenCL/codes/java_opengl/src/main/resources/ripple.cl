//---
// Excerpted from "Seven Concurrency Models in Seven Weeks",
// published by The Pragmatic Bookshelf.
// Copyrights apply to this code. It may not be used to create training material, 
// courses, books, articles, and the like. Contact us if you are in doubt.
// We make no guarantees that this code is fit for any purpose. 
// Visit http://www.pragmaticprogrammer.com/titles/pb7con for more book information.
//---

// Wave simulation constants
#define AMPLITUDE   0.1f   // Peak vertical displacement (Z) of a newly spawned wave
#define FREQUENCY   10.0f  // Spatial oscillation frequency of the ripples
#define SPEED       0.5f   // Radial expansion speed (world units per second)
#define WAVE_PACKET 50.0f  // Gaussian envelope sharpness (controls ring width)
#define DECAY_RATE  2.0f   // Temporal attenuation factor as the wave expands

/**
 * Updates each mesh vertex's vertical displacement (Z) and RGB color in parallel.
 * One work-item executes per vertex in the mesh.
 */
__kernel void ripple(__global float* vertices,
                     __global float* colors,
                     __global float* centers,
                     __global long* times,
                     int num_centers,
                     long now) {
  // Identify which vertex this work-item is responsible for
  unsigned int id = get_global_id(0);
  unsigned int offset = id * 3; // 3 floats per vertex: [x, y, z] and [r, g, b]

  float x = vertices[offset];
  float y = vertices[offset + 1];
  float z = 0.0f; // Accumulate height contributions from all active ripples

  for (int i = 0; i < num_centers; ++i) {
    // Skip uninitialized ripple slots (timestamp == 0)
    if (times[i] != 0) {
      // Distance from this vertex (x, y) to ripple origin i
      float dx = x - centers[i * 2];
      float dy = y - centers[i * 2 + 1];
      float d = sqrt(dx * dx + dy * dy);

      // Current wavefront radius based on elapsed time in seconds
      float elapsed = (now - times[i]) / 1000.0f;
      float r = elapsed * SPEED;

      // Signed distance from the expanding wavefront ring
      float delta = r - d;

      // Damped Gaussian wave packet:
      //   exp(-DECAY_RATE * r^2)          -> fades amplitude over distance/time
      //   exp(-WAVE_PACKET * delta^2)     -> localizes wave into a narrow ring
      //   cos(FREQUENCY * pi * delta)     -> creates concentric crests and troughs
      z += AMPLITUDE *
        exp(-DECAY_RATE * r * r) *
        exp(-WAVE_PACKET * delta * delta) *
        cos(FREQUENCY * M_PI_F * delta);
    }
  }

  // Write updated vertical displacement back into shared OpenGL vertex buffer
  vertices[offset + 2] = z;

  // Compute color intensity from displacement magnitude |z|:
  //   0.0 -> (0.0, 0.0, 0.0) pure black when mesh is flat
  //   1.0 -> (1.0, 0.0, 0.0) bright red along wave crests and troughs
  float intensity = clamp(fabs(z) / (AMPLITUDE * 0.5f), 0.0f, 1.0f);
  colors[offset]     = intensity; // R
  colors[offset + 1] = 0.0f;      // G
  colors[offset + 2] = 0.0f;      // B
}
