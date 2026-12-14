# Driver mode to setup

The recursive check of [X64DriverModeAbi](../../../../rocq/X64DriverModeAbi.v)
covered 195 project modules and 2,200 import edges. The runner compiled 40
modules and authenticated 155 prior Linux compiles. All four assumption
categories were empty. The kernel command took 49.84 seconds. Receipt SHA-256
`e5fb6d288271e8b3497ba24db7bff697cab2a3bc2d95594b78cf3760035e3e0d`.

The first seventeen scalar steps fetch the driver and mode instructions from
current memory. The ABI proof compares mode entry to the state after the CALL
so the saved words and the new return address remain visible. It derives the
entry size and memory frames from the physical ABI call, layout equalities,
size bound and explicit code separation. The theorem assumes the images
already loaded, a checked table and signed bounds on the input and pin
lengths. It assumes a matching Host segment at ca_setup for execution through
ca_enter. This check provides no loader or whole-machine certificate.
