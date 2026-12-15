# A common model for successful Fast checks

Source plan only. The two [targets](plan.json) and their prerequisites
cover 1,992 modules and 43,856 project imports.

[SourceCompleteGrowth](../../../../rocq/SourceCompleteGrowth.v) retains
the semantic extension across a successful fold for ordinary declarations,
inductive blocks and basis installation. In particular it carries the body
reading of a theorem or opaque declaration after its stored header has
lost the body.

[SourceCompleteFastBodies](../../../../rocq/SourceCompleteFastBodies.v)
aims to use one terminal model for the actual parsed declarations and all
successful prefixes. It keeps the explicit primitive model laws, verified
mode, accessibility and choice data, and tuple extensionality. The proposed
statement relates constants and their instantiated bodies at matching
universe arity. A prefix recursor conclusion still assumes a successful
iota reduction.

This is a Rocq proof plan. HOL Light's general graph interpretation and
the installation of its recursor laws remain separate obligations.
No compiler or kernel result is claimed here. `full_port_complete=false`.
