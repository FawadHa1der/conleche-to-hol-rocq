# Narrow V1-to-V2 AST conservation review

No unexpected source delta was identified in V2 materializer
`c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b`.

V1 has 26 functions and 2 classes; V2 has 28 functions and the same 2 classes.
Exactly 25 existing definitions are AST-identical: 23 functions plus Memory and
RetainedSnapshot. The changed existing functions are portable_collection,
portable_decoder_job, and prepare. The only additions are precommand_failure and
precommand_failure_contract. All 9 imports, the module docstring, and 10 of the
11 top-level assignments are unchanged. SOURCES changes exactly 3 outer source
references and adds the single fixed precommand whitelist, growing from 21 to 22.

The collection function changes one versioned destination suffix. Preparation
adds one mandatory precommand_failure call. Decoder validation adds that same
check against activation time and requires the producer's finish to precede the
retained failure disposition. Removing only those exact AST nodes and restoring
the declared source/path substitutions makes the entire module AST equal to V1.
In particular, Memory caps, archive representation, retained V6/V8 predicates and
the full final gate validator are unchanged. No replacement or predicate spy was
used in this static comparison.

The new functions call only their pure contract helpers and memory.doc/map. The
whitelist was read as a source file and checked for its exact five fields, eleven
pin labels, fixed root-disposition descriptor, and false acceptance flags. None
of its target paths was dereferenced. This review does not establish the actual
contents of the root failure record or the preservation/terminal correspondence.

The final independent checker passes 16 structural checks. Attempt01 reached its
last assertion and failed because the checker's expected pure-call set omitted
the deliberate precommand_failure_contract call. Attempt02 changes only that
expected set. Both checker versions, complete stderr/stdout files and tool
returns are retained. No production source was changed.

This additive review applies only to the exact pinned V1/V2 source pair and
whitelist source bytes. The V1 review remains unchanged. No runtime evidence,
archive, part, object, process, resource, lock, compiler or Git was accessed.
No execution or actual boundary authority is granted; full_port_complete=false.
