# G04 complete metadata reader: source implementation checkpoint

This additive packet implements actual-byte decoder source and a separate
OCaml compiler-libs CMI helper candidate. No installed CMI, CMO, CMA, ELF,
bytecode, compiler, runtime, process table or memory state was read. No OCaml
source was compiled or executed. This is not a complete operational reader:
the Python entry remains deliberately closed. Execution, readiness, proof
acceptance and `full_port_complete` remain false.

`metadata_decoder_v1.py` consumes supplied bytes, never fabricated normalized
provider rows. It checks bounded uncompressed OCaml 5.4.1 Marshal graphs;
CMI names, complete imports and serialized self CRC; CMO/CMA unit descriptors,
relocations, initializer/global/primitive relations and archive order; ELF64
x86-64 externally visible dynamic symbols; and actual linked SYMB, CRCS,
PRIM, DATA and CODE. Linked initializer order is derived from the actual
symbol slots. Every nonrelocation code byte must match its object; every
relocation is checked against actual global/primitive/literal data, including
structured literal graphs. Only the exact final STOP instruction remains.
Complete linker segments join this order to explicit arguments and the two
implicit standard inputs using complete supplied search-directory membership.
The pure document constructor produces the unchanged binder's eight fields
and hashes complete source-review bytes. Its arguments are not authenticated
by that pure function; no source fixture is an actual provider observation.

The exact upstream source-format references were fetched from OCaml's 5.4.1
tag and retained with URLs/hashes, including unsuccessful paths. These source
references do not establish the identity of an installed toolchain. The
upstream LICENSE accompanies them. All fixtures in the 19-case author suite
are synthetic encodings, not compiler-generated acceptance artifacts.

## Complete CMI decoding without an extra ordinary job

OCaml 5.4.1 `Cmi_format.input_cmi` uses the runtime's compressed Marshal reader.
The Python decoder refuses compressed magic `0x8495A6BD`; its sharing offsets
must not be treated as the uncompressed format. `ocaml_cmi_decoder_v1.ml`
supplies the source for a batch child of the one metadata job. It uses exact
OCaml 5.4.1 `Marshal` operations and `Cmi_format.cmi_infos`, following the
retained `Cmi_format.input_cmi` field sequence. The child consumes framed raw
CMI bytes from stdin; it does not choose or open artifact paths. It returns
one complete JSON stdout document, preserving `None` import CRCs, and a
BLAKE2b-256 digest of each actual raw input. The Python wrapper can independently
compare that digest and the raw size to its SHA256-bound original bytes.

The proposed child command uses an already authenticated OCaml toplevel,
`ocamlcommon.cma`, exact include/search closure and the source-pinned `.ml`
helper. The toplevel evaluates the helper inside the single existing metadata
`linux_job`; it does not silently add compile40 or replace any of the36 stage2
compiles. The exact command/environment/native closure must be present in
initial inputs and reviewed before the first generation job. This command is
only a design here, not selected or invoked. Actual1GiB/30-second feasibility
and provider uniqueness remain unmeasured.

## Frozen catalog constraint and concrete ingress design

The unchanged catalog is exactly `{schema, artifacts, baseline_link_command}`.
Its artifact rows contain only `{path, sha256, kind}` for every CMI/CMO/CMA/
bytecode/ELF member. Origin tags and the source-review hash cannot be derived
from these bytes alone. The proposed exact isolated six-argument Python CLI
must therefore read a fixed canonical sibling `metadata-context.json`,
already hash-bound in initial ordinary inputs. Context selects the complete
origin map; the exact source-review path; the CMI helper/source/toplevel/
compiler-libs and native pins; exact child argv/environment; and the declared
link search directories. It contains no supplied provider metadata.

The actual ingress successor must perform bounded anchored no-follow reads
and complete before/after hashes/identities of catalog, context, review,
source, helper and every selected artifact. Catalog bytes actually parsed
must be the bytes bound to the input map. Source-review hash must be computed
from the separately read exact record; embedding it in the source would
create a source/review hash cycle. Link directory membership must be freshly
captured, not accepted from a caller's guessed normalization. CMI raw frames
must be prechecked for decompressed-size, object-count and allocation limits
before the exact child command can receive them. Its complete stdout, return
status and stderr must be collected; only a successful checked parse may be
joined to the raw SHA256 map. There is no implemented subprocess bridge or
production ingress in this packet.

The metadata command remains job38 in the full39-job generation. Artifact
observer job39 still binds the complete final artifact set, with the reviewed
clock spanning from before compile1 through all39 actual terminal receipts.
An isolated helper or observer invocation does not advance G04 acceptance.

## Remaining concrete gaps

1. Review and implement the anchored Python ingress/context and bounded raw
   CMI subprocess bridge; compile/evaluate the OCaml helper only in a separately
   authorized actual job. The helper has not yet had a compiler syntax check.
2. Integrate authenticated CMI helper results into the pure provider join;
   current `decode_artifacts` still calls the uncompressed Python CMI parser.
3. Freeze exact native/toplevel/compiler-libs search closure and source review
   in initial inputs without extra generation jobs or invented origins.
4. The frozen binder requires every import CRC to be present. Actual `None`
   imports must refuse, not be replaced by another CMI's CRC. An actual closure
   may expose this as a separate binder compatibility issue.
5. Native ELF files lacking ordinary section tables currently refuse; actual
   builtin primitive-table correspondence and exact runtime loader selection
   remain separate. Dynamic symbol names alone do not establish loader choice.
6. Complete root source review and actual bounded generation, runtime capture,
   terminal provenance,146exports/37declarationpairs/46registrations/R0+35,
   definition correspondences and final recursive audits remain required.

No frozen binder, runtime, dispatch, gate, canonical source or status file was
changed. Candidate helpers may not be substituted into an issued request.
