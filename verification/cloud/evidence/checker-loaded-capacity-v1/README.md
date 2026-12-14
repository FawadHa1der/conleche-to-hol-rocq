# Loaded checker capacity attempt

The 533-module run authenticated or compiled 532 modules, including the
actual inlined program, its dispatch, check_a and cap_check lookups, and
the generated source capacity stage. Compilation of AguaLCheckLoadedCapacity
failed at line 92. The proof explicitly unfolded the locally opaque loaded
heap when applying the ABI capacity-fit theorem. No recursive audit ran.

The [archive](build.tar.gz) preserves that failure. The separate
[diagnostics](diagnostics.tar.gz) include the repaired source, compiler
observations and the subsequent physical length proof trial. They exclude
copied object files and give no kernel credit. The repair restores local
transparency after the binary length computations. The [next build](../checker-loaded-capacity-v2/)
groups both source and physical obligations for one recursive check.
