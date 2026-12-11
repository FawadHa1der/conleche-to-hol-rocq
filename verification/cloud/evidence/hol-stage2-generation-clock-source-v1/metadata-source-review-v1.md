# Metadata source checkpoint review and concrete linker blocker

This is an independent source read of the separate metadata author's sealed
checkpoint `../hol-stage2-metadata-reader-source-v1/source-status-v1.json`
(`f071eb55162ae5d269f5d0b3daf33258ffcdfb4acfced69351da32237633ba63`).
No compiler, native payload, process, archive or proof was executed/read.
This is not whole-reader source clearance or an actual provider observation.

The Python source `411d69d30714e3251783f97294cd4f3fecc47700af7baa968d7821c19a08ca34`
implements actual-byte parsers and checks full linked code against object code,
including relocation joins, source self CRCs and actual ordered link segments.
Its frozen-binder eight-field projection remains source-only. The OCaml helper
`fc2ef11473d2f4fa40453e456e847d8724ae11fc9539406df34798740e5aa85d`
preserves the exact Cmi_format input field sequence and actual raw-input joins.
Both have explicit unsupported cases; neither has actual toolchain evidence.

The missing bounded ingress, child bridge and helper-result integration are
real implementation gaps. In particular `input_line` allocates before checking
header lengths, and `Marshal.from_string` does not receive a separately checked
expanded-allocation bound. These must be closed before an operational helper is
called bounded. Typed Marshal casts also require the actual authenticated object
origin and isolated failure collection; source checks are not a safe decoder for
arbitrary malicious OCaml object representations. The author's sealed README
correctly leaves these issues open and the CLI closed.

## Source-level bootstrap / Std_exit incompatibility

The following immutable source requirements appear incompatible for the declared
ordinary OCaml5.4.1 link. This conclusion uses source text, not actual Linux object
metadata or a claimed failed run:

1. `hol_stage2_linux_source_v1.py` (`38ac8e3c8dee3bd6a4f440d831a9df2bdfd5ac8c626238fa5a54a1fec7192a5f`)
   constructs the link with the bootstrap as the final **explicit** object and
   neither `-nopervasives` nor an output-C-object mode.
2. Retained upstream `bytecomp/bytelink.ml`
   (`ed1af3d26bdf267044ede1f277f5a112243e34981dad520f6e5a5a86d540d9f5`),
   lines760–769, prepends `stdlib.cma` and appends `std_exit.cmo` in that mode.
   Lines500–505 emit each selected object's code in order, followed by STOP.
3. Frozen binder `hol_stage2_linux_binding_v1.py`
   (`cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131`)
   line463 requires `baseline_order[-1:] == [BOOTSTRAP]`.
4. Its `bind_linkage` also requires the complete linked implicit/explicit inputs,
   ordinary CMO segments to contain their full unit, and flattened segments to
   equal that same `baseline_order` (lines497–526).
5. The new decoder's `linker_segments` correctly includes implicit `std_exit.cmo`
   after the final explicit object. It must not silently omit that linked unit
   or move it before bootstrap to satisfy the older predicate.

The needed change is an additive, independently reviewed binder/contract successor
that distinguishes the final explicit bootstrap from the complete actual linked
order, including the standard tail. It must preserve actual registry measurement,
complete SYMB/CODE/object/link reconciliation, exact35 dynamic units, and all
146/37/46 obligations. It must also resolve what the runtime observes while the
bootstrap initializer is paused; static link membership alone does not establish
initialization completion. This note does not prescribe an unobserved Linux
registry, weaken the old check, or authorize a dispatch.

The frozen binder and all source packets remain unchanged. Execution, readiness,
activation, proof acceptance and `full_port_complete` remain false.
