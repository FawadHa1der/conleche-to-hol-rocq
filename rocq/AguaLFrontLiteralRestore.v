(** Earlier expression constructors may hide their exact logical graph shape.
    Restore the unchanged literal raw-store projection and derive view equality
    from the two concrete physical observation proofs. *)
From ConLeche Require Import AguaLArenaProtectedMemory AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprObservedEquivalent AguaLArenaExprBvarExtension
 AguaLArenaExprLiteralUpdate AguaLArenaExprLiteralObserved AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame.
Import AguaLArenaProtectedMemory AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprObservedEquivalent AguaLArenaExprBvarExtension
 AguaLArenaExprLiteralUpdate AguaLArenaExprLiteralObserved AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame.
Unset Implicit Arguments.
Module AguaLFrontLiteralRestore.
Theorem literal_rows_triple_stores graph m persistent scratch:TripleExprStores graph m->
 TripleExprStores(exprLiteralUpdate graph persistent scratch)m.
Proof.
 intros[[Bvar Sort Packed]Triples];constructor;[constructor|].
 - exact Bvar.
 - exact Sort.
 - intro k;destruct k;exact(Packed _).
 - intro k;destruct k;exact(Triples _).
Qed.
Theorem restore_literal_stores old graph m persistent scratch:
 ExprObserved graph m->TripleExprStores graph m->ConstExprStore graph m->LiteralGraphStore old m persistent scratch->
 let restored:=exprLiteralUpdate graph(literalProjectedRows persistent)(literalProjectedRows scratch)in
 ExprObserved restored m /\TripleExprStores restored m /\ConstExprStore restored m /\LiteralGraphStore restored m persistent scratch /\ExprViewsExtend graph restored.
Proof.
 intros Observed Stores Consts[Raw VP VS PP PS];cbn zeta.
 assert(Open:exprScratchOpen old=exprScratchOpen graph).
 { destruct Observed as[Open _];destruct Raw as[_[Old _]];congruence. }
 rewrite Open in Raw.
 assert(After:ExprObserved(exprLiteralUpdate graph(literalProjectedRows persistent)(literalProjectedRows scratch))m).
 { apply literal_update_observed with(m:=m);try assumption;apply store_frame_refl. }
 split;[exact After|split;[apply literal_rows_triple_stores;exact Stores|split;[exact Consts|split]]].
 - constructor;try assumption;reflexivity.
 - exact(observed_expr_extend graph _ m Observed After).
Qed.
End AguaLFrontLiteralRestore.
Print Assumptions AguaLFrontLiteralRestore.restore_literal_stores.
