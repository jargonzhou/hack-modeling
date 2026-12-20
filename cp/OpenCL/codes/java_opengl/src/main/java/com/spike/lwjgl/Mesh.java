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

import java.nio.FloatBuffer;
import java.nio.ShortBuffer;

/**
 * Generates a 2D grid mesh of vertices, RGB colors, and triangle-strip indices
 * suitable for OpenGL VBO rendering and OpenCL vertex/color manipulation.
 */
class Mesh {

    // Direct native NIO buffers required by LWJGL for zero-copy GPU uploads
    FloatBuffer vertices;
    FloatBuffer colors;
    ShortBuffer indices;
    int indexCount;
    int vertexCount;

    public Mesh(float width, float height, int columns, int rows) {
        vertexCount = columns * rows;

        // A single GL_TRIANGLE_STRIP across multiple rows requires:
        // 1. Ordinary vertices: 2 vertices per column for each of the (rows - 1) strips
        // 2. Degenerate vertices: 2 zero-area bridging indices between each row transition
        int ordinaryVertices = 2 * columns * (rows - 1);
        int degenerateVertices = (rows - 2) * 2;
        indexCount = ordinaryVertices + degenerateVertices;

        // Allocate 3 floats (x, y, z) per vertex and 3 floats (r, g, b) per color
        vertices = BufferUtils.createFloatBuffer(vertexCount * 3);
        colors = BufferUtils.createFloatBuffer(vertexCount * 3);
        indices = BufferUtils.createShortBuffer(indexCount);

        // Populate grid positions centered at (0, 0) spanning [-width/2, +width/2] and [-height/2, +height/2]
        for (int i = 0; i < rows; ++i) {
            float y = -height / 2 + height * (float) i / (float) (rows - 1);
            for (int j = 0; j < columns; ++j) {
                float x = -width / 2 + width * (float) j / (float) (columns - 1);
                float z = 0.0f; // Initial flat plane; OpenCL displaces Z dynamically

                vertices.put(x);
                vertices.put(y);
                vertices.put(z);

                // Initialize resting wireframe color to black (0.0, 0.0, 0.0)
                colors.put(0.0f);
                colors.put(0.0f);
                colors.put(0.0f);
            }
        }
        // Flip buffers from write-mode to read-mode before passing to OpenGL
        vertices.flip();
        colors.flip();

        // Build triangle-strip index sequence row by row
        for (int row = 0; row < rows - 1; ++row) {
            for (int column = 0; column < columns; ++column) {
                indices.put((short) (row * columns + column));
                indices.put((short) ((row + 1) * columns + column));
            }

            // Insert degenerate (zero-area) triangles to stitch the end of this row
            // cleanly to the start of the next row without breaking the single draw call
            if (row < rows - 2) {
                indices.put((short) ((row + 1) * columns + (columns - 1)));
                indices.put((short) ((row + 1) * columns));
            }
        }
        indices.flip();
    }
}

