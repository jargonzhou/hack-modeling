#include "lib.h"
#include <caca.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>

struct library create_library(void)
{
  struct library lib = {"lua_c"};
  return lib;
}

void draw_ascii_banner(const char *text) {
    int max_len = 0;
    int line_count = 1;

    // 1. First pass: count lines and find the longest line length
    const char *p = text;
    const char *line_start = text;
    while (*p != '\0') {
        if (*p == '\n') {
            int len = (int)(p - line_start);
            if (len > max_len) max_len = len;
            line_count++;
            line_start = p + 1;
        }
        p++;
    }
    int last_len = (int)(p - line_start);
    if (last_len > max_len) max_len = last_len;

    // 2. Size canvas dynamically around the widest line and total line count
    int pad_x = 4;
    int width = max_len + (pad_x * 2) + 2;
    int height = line_count + 3;

    caca_canvas_t *cv = caca_create_canvas(width, height);
    caca_set_color_ansi(cv, CACA_LIGHTGREEN, CACA_BLACK);
    caca_draw_thin_box(cv, 0, 0, width - 1, height - 1);

    // 3. Second pass: copy each line into a temporary buffer and draw on row y
    char *line_buf = (char *)malloc((size_t)max_len + 1);
    if (line_buf != NULL) {
        int row = 1;
        p = text;
        line_start = text;
        while (1) {
            if (*p == '\n' || *p == '\0') {
                size_t len = (size_t)(p - line_start);
                memcpy(line_buf, line_start, len);
                line_buf[len] = '\0';
                caca_put_str(cv, pad_x + 1, row++, line_buf);

                if (*p == '\0') break;
                line_start = p + 1;
            }
            p++;
        }
        free(line_buf);
    }

    // 4. Export and print to stdout
    size_t out_len = 0;
    void *buf = caca_export_canvas_to_memory(cv, "ansi", &out_len);
    if (buf != NULL) {
        fwrite(buf, 1, out_len, stdout);
        fflush(stdout);
        free(buf);
    }

    caca_free_canvas(cv);
}

