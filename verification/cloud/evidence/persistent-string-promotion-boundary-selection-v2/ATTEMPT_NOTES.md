# Preserved selection attempts

The first reader used a 64 MiB read plus one overflow-detection byte. Two attempts
on the same 145,236,068-byte retained command log exceeded that metadata limit.
Neither prefix was hashed, parsed, cached or used. The source before correction
and both refusals are preserved. The corrected reader checks file size before
opening and never rereads that opaque log during metadata selection. Root later
authorized metadata-only stat checks for all selected leaves; its full byte hash
remains deferred to root's actual capture.

An initial broad walk recorded all V6 descriptors as prospective inputs. Expansion
of the mandatory V4 source review exposed the expected historical/source digest
distinction for AguaLArenaTypedNamePersistentOps.v. A preliminary classification
assertion also caught that the 290 MB archive appears in an expected_inputs map.
Inspection of unchanged completed_prefix_metadata confirmed that map is compared
as metadata and is not raw-read. The final descriptor-only report preserves these
original labels; it does not rewrite their records or weaken any predicate.

The alias witness runs only two source-domain predicates and unread constructor
checks, plus exact metadata-map comparison. It does not run prepare or a partial
historical validator. Actual whole archives, parts, binaries and build/source
payloads were not opened. Source/metadata definitions were loaded solely to read
frozen constants and perform shape/domain checks.

No actual proof, archive or decoder job was started by this task. No final absence
or compiler authority is claimed.
