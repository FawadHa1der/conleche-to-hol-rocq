# Constructing a checker call from bytes

The [plan](plan.json) extends [v2](../agua-loaded-elf-driver-v2/README.md)
with a construction of the external call. V2 was a source plan only.
The revised plan has 1,329 modules, 18,261 project imports and one
target, AguaLELFChecker. The [pins](pins.json) matched before launch.
Compilation, recursive checking and correspondence are still pending.

AguaLBufferCall.buffer_call builds a memory and register state from the
two byte lists, the caller's return word and arbitrary initial data.
It installs the arguments, clears the allocation, fills the two buffers
and caller window, and stores the little-endian return address. Outside
the specified ranges it keeps the previous memory. Its inputs are
ordered disjoint ranges after the image and a bound against wraparound.

AguaLELFChecker.bytes_driver_outcome specializes that construction to a
single illustrative address layout. The only length premise is space for
the two lists. In bytes the combined limit is

    70,368,744,177,664 − 4,294,967,296 − 6,253,472,382,992 = 64,110,976,827,376

The three terms on the left are the start of the stack window, the
allocation base, and the driver allocation from the generated table.
The load bias is 4 MiB. Empty inputs and zero-length pins are included.
All other file bytes, relocation values and choice streams remain
parameters. The target is the return address supplied by the caller.

The layout witnesses the ABI premises in the scalar semantics. It makes
no claim about the actual C file reader, virtual memory allocator, Linux
loader, ASLR or hardware. The result still refers to the staged program,
including its resource exits. The higher-level acceptance and error
correspondences remain open. `full_port_complete=false`.
