/***
 * Excerpted from "Seven Concurrency Models in Seven Weeks",
 * published by The Pragmatic Bookshelf.
 * Copyrights apply to this code. It may not be used to create training material, 
 * courses, books, articles, and the like. Contact us if you are in doubt.
 * We make no guarantees that this code is fit for any purpose. 
 * Visit http://www.pragmaticprogrammer.com/titles/pb7con for more book information.
 ***/
package com.spike.lwjgl;

import org.lwjgl.BufferUtils;
import org.lwjgl.PointerBuffer;
import org.lwjgl.glfw.GLFW;
import org.lwjgl.glfw.GLFWNativeWGL;
import org.lwjgl.glfw.GLFWNativeWin32;
import org.lwjgl.opencl.CL;
import org.lwjgl.opencl.CLCapabilities;
import org.lwjgl.opengl.GL;
import org.lwjgl.system.MemoryStack;
import org.lwjgl.system.windows.User32;

import java.io.BufferedReader;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.nio.ByteBuffer;
import java.nio.DoubleBuffer;
import java.nio.FloatBuffer;
import java.nio.IntBuffer;
import java.nio.charset.StandardCharsets;
import java.util.stream.Collectors;

// NOTE: versions of OpenCL and OpenGL.
import static org.lwjgl.opencl.CL10.*;
import static org.lwjgl.opencl.CL10GL.*;
import static org.lwjgl.opencl.KHRGLSharing.CL_GL_CONTEXT_KHR;
import static org.lwjgl.opencl.KHRGLSharing.CL_WGL_HDC_KHR;
import static org.lwjgl.opengl.GL11.*;
import static org.lwjgl.opengl.GL15.*;
import static org.lwjgl.system.MemoryStack.stackPush;
import static org.lwjgl.system.MemoryUtil.NULL;

/**
 * Interactive 3D wireframe ripple simulation using LWJGL 3.4.3.
 * Renders a mesh via OpenGL and computes wave physics + vertex coloring on the GPU via OpenCL-OpenGL interop.
 */
public class Ripple {

    private static final int FLOAT_SIZE = Float.BYTES;
    private static final int LONG_SIZE = Long.BYTES;

    // Ring-buffer index tracking the next slot in the 16-ripple center/timestamp arrays
    private int currentCenter = 0;

    private void start() {
        long window = NULL;

        // OpenCL native C pointers (represented as 64-bit longs in LWJGL 3)
        long context = NULL;
        long queue = NULL;
        long program = NULL;
        long kernel = NULL;
        long vertexBufferCL = NULL;
        long colorBufferCL = NULL;
        long centersBuffer = NULL;
        long timesBuffer = NULL;

        try {
            // 1. Initialize GLFW Windowing System
            if (!GLFW.glfwInit()) {
                throw new IllegalStateException("Unable to initialize GLFW");
            }

            GLFW.glfwDefaultWindowHints();
            GLFW.glfwWindowHint(GLFW.GLFW_RESIZABLE, GLFW.GLFW_FALSE);

            int width = 600;
            int height = 600;
            window = GLFW.glfwCreateWindow(width, height, "Ripples", NULL, NULL);
            if (window == NULL) {
                throw new RuntimeException("Failed to create the GLFW window");
            }

            // Bind the OpenGL context to the current thread and load OpenGL function pointers
            GLFW.glfwMakeContextCurrent(window);
            GLFW.glfwSwapInterval(1); // Enable V-Sync
            GL.createCapabilities();

            // Set clear background color to solid white (R=1, G=1, B=1, A=1)
            glClearColor(1.0f, 1.0f, 1.0f, 1.0f);

            // Camera distance along -Z so a 2x2 plane fills the 45-degree vertical field of view
            float planeDistance = (float) (1.0 / -Math.tan(Math.PI / 8.0));

            // 2. Configure OpenGL Projection & Wireframe State
            glMatrixMode(GL_PROJECTION);
            glLoadIdentity();
            setPerspective(45.0, (double) width / height, 1.0, 10.0);

            glMatrixMode(GL_MODELVIEW);
            glPolygonMode(GL_FRONT, GL_LINE); // Render triangles as wireframe lines
            glFrontFace(GL_CW);
            glEnable(GL_CULL_FACE);
            glCullFace(GL_BACK);
            glEnableClientState(GL_VERTEX_ARRAY);
            glEnableClientState(GL_COLOR_ARRAY);

            // 3. Create Mesh & Upload Vertex, Color, and Index VBOs to GPU Memory
            Mesh mesh = new Mesh(2.0f, 2.0f, 64, 64);

            int vertexBuffer = glGenBuffers();
            glBindBuffer(GL_ARRAY_BUFFER, vertexBuffer);
            glBufferData(GL_ARRAY_BUFFER, mesh.vertices, GL_DYNAMIC_DRAW);
            glVertexPointer(3, GL_FLOAT, 0, 0);

            int colorBuffer = glGenBuffers();
            glBindBuffer(GL_ARRAY_BUFFER, colorBuffer);
            glBufferData(GL_ARRAY_BUFFER, mesh.colors, GL_DYNAMIC_DRAW);
            glColorPointer(3, GL_FLOAT, 0, 0);

            int indexBuffer = glGenBuffers();
            glBindBuffer(GL_ELEMENT_ARRAY_BUFFER, indexBuffer);
            glBufferData(GL_ELEMENT_ARRAY_BUFFER, mesh.indices, GL_STATIC_DRAW);

            long platform;
            long device;
            CLCapabilities platformCaps;
            CLCapabilities deviceCaps;

            // Use MemoryStack for automatic stack-like cleanup of temporary native buffers
            try (MemoryStack stack = stackPush()) {
                IntBuffer countBuf = stack.mallocInt(1);

                // 4. Discover OpenCL Platform & GPU Device
                checkCLError(clGetPlatformIDs(null, countBuf));
                if (countBuf.get(0) == 0) {
                    throw new RuntimeException("No OpenCL platforms found.");
                }
                PointerBuffer platforms = stack.mallocPointer(countBuf.get(0));
                checkCLError(clGetPlatformIDs(platforms, (IntBuffer) null));
                platform = platforms.get(0);
                platformCaps = CL.createPlatformCapabilities(platform);

                checkCLError(clGetDeviceIDs(platform, CL_DEVICE_TYPE_GPU, null, countBuf));
                if (countBuf.get(0) == 0) {
                    throw new RuntimeException("No OpenCL GPU devices found.");
                }
                PointerBuffer devices = stack.mallocPointer(countBuf.get(0));
                checkCLError(clGetDeviceIDs(platform, CL_DEVICE_TYPE_GPU, devices, (IntBuffer) null));
                device = devices.get(0);
                deviceCaps = CL.createDeviceCapabilities(device, platformCaps);

                // Verify hardware/driver supports zero-copy OpenCL-OpenGL buffer sharing
                if (!deviceCaps.cl_khr_gl_sharing) {
                    throw new RuntimeException("Selected OpenCL device does not support cl_khr_gl_sharing.");
                }

                // 5. Create Shared OpenCL-OpenGL Context using Windows WGL Handles
                long hwnd = GLFWNativeWin32.glfwGetWin32Window(window);
                long hdc = User32.GetDC(hwnd);
                long hglrc = GLFWNativeWGL.glfwGetWGLContext(window);

                PointerBuffer ctxProps = stack.mallocPointer(7);
                ctxProps
                        .put(CL_CONTEXT_PLATFORM).put(platform)
                        .put(CL_GL_CONTEXT_KHR).put(hglrc)
                        .put(CL_WGL_HDC_KHR).put(hdc)
                        .put(0L) // Null-terminated property list
                        .flip();

                IntBuffer errBuf = stack.mallocInt(1);
                context = clCreateContext(ctxProps, device, null, NULL, errBuf);
                checkCLError(errBuf.get(0));

                queue = clCreateCommandQueue(context, device, 0L, errBuf);
                checkCLError(errBuf.get(0));

                // 6. Load and Compile OpenCL Kernel Source (ripple.cl)
                String source = loadSource("ripple.cl");
                program = clCreateProgramWithSource(context, source, errBuf);
                checkCLError(errBuf.get(0));

                int buildErr = clBuildProgram(program, device, "", null, NULL);
                if (buildErr != CL_SUCCESS) {
                    // Print OpenCL compiler error log if kernel compilation fails
                    PointerBuffer logSizeBuf = stack.mallocPointer(1);
                    clGetProgramBuildInfo(program, device, CL_PROGRAM_BUILD_LOG, (PointerBuffer) null, logSizeBuf);
                    ByteBuffer logBuf = stack.malloc((int) logSizeBuf.get(0));
                    clGetProgramBuildInfo(program, device, CL_PROGRAM_BUILD_LOG, logBuf, null);
                    System.err.println("OpenCL Build Log:\n" + StandardCharsets.UTF_8.decode(logBuf));
                    checkCLError(buildErr);
                }

                kernel = clCreateKernel(program, "ripple", errBuf);
                checkCLError(errBuf.get(0));

                // 7. Wrap OpenGL VBOs as Shared OpenCL Memory Objects
                vertexBufferCL = clCreateFromGLBuffer(context, CL_MEM_READ_WRITE, vertexBuffer, errBuf);
                checkCLError(errBuf.get(0));

                colorBufferCL = clCreateFromGLBuffer(context, CL_MEM_WRITE_ONLY, colorBuffer, errBuf);
                checkCLError(errBuf.get(0));

                // Group both shared GL buffers so they can be acquired/released in a single call
                PointerBuffer glObjects = BufferUtils.createPointerBuffer(2);
                glObjects.put(0, vertexBufferCL);
                glObjects.put(1, colorBufferCL);

                // 8. Allocate GPU Buffers for Up to 16 Concurrent Ripple Origins & Start Timestamps
                int numCenters = 16;
                FloatBuffer centers = BufferUtils.createFloatBuffer(numCenters * 2);
                centers.put(new float[numCenters * 2]).flip();

                // Use ByteBuffer for 64-bit long timestamps (LWJGL 3 CL10 has no LongBuffer overload)
                ByteBuffer times = BufferUtils.createByteBuffer(numCenters * LONG_SIZE);

                centersBuffer = clCreateBuffer(context, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, centers, errBuf);
                checkCLError(errBuf.get(0));

                timesBuffer = clCreateBuffer(context, CL_MEM_READ_ONLY | CL_MEM_COPY_HOST_PTR, times, errBuf);
                checkCLError(errBuf.get(0));

                // 9. Register Mouse Click Callback to Spawn New Ripples
                final long fQueue = queue;
                final long fCentersBuffer = centersBuffer;
                final long fTimesBuffer = timesBuffer;
                final int fNumCenters = numCenters;

                GLFW.glfwSetMouseButtonCallback(window, (win, button, action, mods) -> {
                    if (action == GLFW.GLFW_PRESS) {
                        try (MemoryStack cbStack = stackPush()) {
                            DoubleBuffer xpos = cbStack.mallocDouble(1);
                            DoubleBuffer ypos = cbStack.mallocDouble(1);
                            IntBuffer winW = cbStack.mallocInt(1);
                            IntBuffer winH = cbStack.mallocInt(1);

                            GLFW.glfwGetCursorPos(win, xpos, ypos);
                            GLFW.glfwGetWindowSize(win, winW, winH);

                            // Map pixel coordinates to Normalized Device Coordinates [-1, 1]
                            // Flip Y because GLFW origin is top-left while OpenGL world Y is bottom-up
                            float x = (float) ((xpos.get(0) / winW.get(0)) * 2.0 - 1.0);
                            float y = (float) (1.0 - (ypos.get(0) / winH.get(0)) * 2.0);

                            // Upload clicked (x, y) position into the current ring-buffer slot on the GPU
                            FloatBuffer center = cbStack.floats(x, y);
                            clEnqueueWriteBuffer(
                                    fQueue, fCentersBuffer, false,
                                    (long) currentCenter * 2 * FLOAT_SIZE, center, null, null);

                            // Upload click timestamp (ms) into the matching slot on the GPU
                            ByteBuffer time = cbStack.malloc(LONG_SIZE);
                            time.putLong(0, System.currentTimeMillis());
                            clEnqueueWriteBuffer(
                                    fQueue, fTimesBuffer, false,
                                    (long) currentCenter * LONG_SIZE, time, null, null);
                            currentCenter = (currentCenter + 1) % fNumCenters;
                        }
                    }
                });
                // 1D global NDRange matching total vertex count (one work-item per mesh vertex)
                PointerBuffer workSize = BufferUtils.createPointerBuffer(1);
                workSize.put(0, mesh.vertexCount);
                // 10. Main Render & Compute Loop
                while (!GLFW.glfwWindowShouldClose(window)) {
                    glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
                    glLoadIdentity();
                    // Render the wireframe mesh using current vertex positions and colors
                    glTranslatef(0.0f, 0.0f, planeDistance);
                    glDrawElements(GL_TRIANGLE_STRIP, mesh.indexCount, GL_UNSIGNED_SHORT, 0);
                    GLFW.glfwSwapBuffers(window);
                    GLFW.glfwPollEvents();
                    // Synchronize OpenGL before OpenCL locks shared VBOs
                    glFinish();
                    // Acquire exclusive OpenCL ownership of the shared OpenGL vertex and color buffers
                    checkCLError(clEnqueueAcquireGLObjects(queue, glObjects, null, null));
                    // Bind kernel arguments and dispatch wave simulation across all vertices
                    clSetKernelArg1p(kernel, 0, vertexBufferCL);
                    clSetKernelArg1p(kernel, 1, colorBufferCL);
                    clSetKernelArg1p(kernel, 2, centersBuffer);
                    clSetKernelArg1p(kernel, 3, timesBuffer);
                    clSetKernelArg1i(kernel, 4, numCenters);
                    clSetKernelArg1l(kernel, 5, System.currentTimeMillis());
                    checkCLError(clEnqueueNDRangeKernel(queue, kernel, 1, null, workSize, null, null, null));
                    // Release buffers back to OpenGL and wait for kernel completion
                    checkCLError(clEnqueueReleaseGLObjects(queue, glObjects, null, null));
                    clFinish(queue);
                }
            }
        } catch (Exception e) {
            e.printStackTrace();
        } finally {
            // 11. Release Native OpenCL and GLFW Resources
            if (colorBufferCL != NULL) clReleaseMemObject(colorBufferCL);
            if (vertexBufferCL != NULL) clReleaseMemObject(vertexBufferCL);
            if (timesBuffer != NULL) clReleaseMemObject(timesBuffer);
            if (centersBuffer != NULL) clReleaseMemObject(centersBuffer);
            if (kernel != NULL) clReleaseKernel(kernel);
            if (program != NULL) clReleaseProgram(program);
            if (queue != NULL) clReleaseCommandQueue(queue);
            if (context != NULL) clReleaseContext(context);
            CL.destroy();
            if (window != NULL) GLFW.glfwDestroyWindow(window);
            GLFW.glfwTerminate();
        }
    }

    /**
     * • Configures a symmetric perspective projection matrix via glFrustum
     * • (replaces removed GLU.gluPerspective in LWJGL 3).
     */
    private static void setPerspective(double fovY, double aspect, double zNear, double zFar) {
        double fH = Math.tan(Math.toRadians(fovY) / 2.0) * zNear;
        double fW = fH * aspect;
        glFrustum(-fW, fW, -fH, fH, zNear, zFar);
    }

    /**
     * • Loads an OpenCL kernel file from the Java classpath (src/main/resources/).
     */
    private static String loadSource(String name) throws Exception {
        InputStream in = Ripple.class.getClassLoader().getResourceAsStream(name);
        if (in == null) {
            throw new IllegalArgumentException("Resource not found on classpath: " + name);
        }
        try (BufferedReader reader = new BufferedReader(new InputStreamReader(in, StandardCharsets.UTF_8))) {
            return reader.lines().collect(Collectors.joining("\n", "", "\n"));
        }
    }

    /**
     * • Throws a RuntimeException if an OpenCL API call returns anything other than CL_SUCCESS (0).
     */
    private static void checkCLError(int errcode) {
        if (errcode != CL_SUCCESS) {
            throw new RuntimeException("OpenCL error code: " + errcode);
        }
    }

    public static void main(String[] argv) {
        new Ripple().start();
    }
}