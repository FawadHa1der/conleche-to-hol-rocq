# Proposed fitted-tag representative lemma

Propose one additive theorem,
`SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE`, with the exact candidate statement
in `hol-graphrec-tag-return-statement-v1.txt`. This is a design for review,
not an implemented theorem or proof claim. No existing ML source is changed.

The missing direction starts with a member of the concrete fitted class union
at one selected actual class tag and a fixed fitting generated prefix. It
constructs a representative list of indices, proves that the complete generated
recursor input fits, and shows that applying the concrete curried graph value
to that spine returns `source_fittedGraphAt` at the original tagged member.

The predecessor `SOURCE_STORED_RECURSOR_INPUT_RETURN` requires a stored index
fit and carrier membership for an already supplied index list. The proposed
lemma derives those witnesses from union membership. It therefore connects the
set-valued graph domain back to an actual generated function input. The graph
value application equality is the existing definitional application theorem;
it assumes no graph-kit law or semantic recursion endpoint.

The representative must be existential. At Prop-valued index universes, the
tuple representation need not identify an arbitrary preselected index list.
The proof may use injectivity of the outer Kuratowski class/index/value tag
to recover its class, packed index and major, but must not infer injectivity
of `source_tupW`. It introduces neither a positive-index-universe premise nor
uniqueness of the representative.

All model, generated-type, former, arity and frozen-name premises of the local
stored-return lemma remain explicit. Stored index fit and carrier membership
are replaced by the tagged union-membership input. The concrete stored maps
also require `MEM c (source_readClasses rd)` and
`cv_lparams cv = source_lfpLparams D`. These are exact class/record metadata:
`SOURCE_CALL_RECURSOR_CLASS` gives the inverse class lookup, and
`SOURCE_CONTAINER_CLASS_CALL_RECORD` already concludes the universe-name
equality for the selected record. That equality is **not** silently inferred
from `source_lfpFormerEntry`, whose definition does not include it. Discharging
these premises from a particular accepted pass remains a later integration.

The proposed proof has five concrete steps:

1. Use `SOURCE_FITTED_CLASS_UNION_MEM` and `SOURCE_CLASS_UNION_VALUES` to obtain
   a class, index-list representative, stored fit and major-carrier membership.
2. Apply `SOURCE_UNION_TAGGED_INJ` to identify the extracted class and major
   with the input tag and major. Retain only equality of packed indices.
3. Use `SOURCE_CALL_RECURSOR_CLASS`, the definitions of the four concrete
   stored maps, and the explicit level-name equality to instantiate exactly
   the datum, member, universe substitution and parameter frame expected by
   `SOURCE_STORED_RECURSOR_INPUT_RETURN`.
4. Apply that local return theorem. Derive prefix/index lengths from the
   fitting prefix and complete spine using `SOURCE_SPINE_FIT_LENGTH` and the
   exact generated-field length; do not add them as hypotheses.
5. Apply `SOURCE_GRAPH_RECURSOR_VALUE_APP` and rewrite the packed-index equality
   to obtain the same original tagged argument on the right-hand side.

The duplicate check inspected all five current ML files containing both
`source_fittedClassUnion` and `source_recursorFields`. The accepted, container
and any-fuel input lemmas go from complete generated fit to union membership.
`SOURCE_GRAPH_RECURSOR_VALUE_APP` and `SOURCE_GRAPH_RECURSOR_EQUATION` require
the complete input fit already. None constructs a fitting representative from
union membership. The generic class-union values theorem stops at stored fit;
the newly drafted stored-return theorem starts there. This proposal composes
that exact missing direction and its concrete application value.

The existing any-fuel exact whole-kit draft, literal inductive/declaration
consumer, mixed-fuel history fold and cached indexed production source already
cover their respective larger joins at source level. They are not reauthored
or treated as fresh checked evidence. This proposed theorem contains no fuel
parameter and can be used once the same local metadata is obtained from either
an arbitrary successful fuel or a bounded source route; it makes no
fixed-2^62-to-unrestricted inference.

Upstream `ClassRecKit.lean` defines the generated family's index domains and
major readings as its classes and requires exact type split/conclusion rows.
The proposed local converse representation helps relate the HOL stored-domain
construction to those generated inputs. It does not establish equality of
whole unrestricted domains, all-class premise discharge, decoding/predecessor
transport, a five-law GraphRecKit, installed recursive semantics, or the full
declaration/fold endpoint. Those obligations and fresh compilation/replay audits
remain open. `full_port_complete=false` and all acceptance flags remain false.
