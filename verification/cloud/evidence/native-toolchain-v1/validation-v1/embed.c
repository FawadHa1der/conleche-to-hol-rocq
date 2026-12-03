#include <stddef.h>
static const unsigned char bytes[] = {
#embed "embed.bin"
};
_Static_assert(sizeof bytes == 3, "embed size");
int main(void) { return bytes[0] != 0 || bytes[1] != 127 || bytes[2] != 255; }
