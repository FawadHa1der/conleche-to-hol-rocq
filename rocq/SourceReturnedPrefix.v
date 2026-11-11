(** Read the exact prefix from a row returned by genRecCheck. The source
    type/rule loops retain the declaration position and the selected class
    separately; the proof never identifies these two indices. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenTyping FlatTeleAcc GeneratedPrefixClosed GeneratedRawPrefix SourceRecursorWitness RecursorBatchFacts SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedPrefix.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem at_row:forall ops env p nested params table rd initial cvs block out g pre gens,
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  length params=InductiveBlocks.bs_nP p->GeneratedPrefixClosed.SourceClosed g->
  (forall c,GeneratedPrefixClosed.Closed(nth c(genFormerTys g)defaultExpr))->
  forall position cv major rhss,nth_error out position=Some(cv,(major,rhss))->
  InductiveBlocks.rulePrefixAt p position=length pre /\
  SourceTargetClasses.prefixDomains p out position=FlatTelescopeAccessibility.readFields 0 pre.
Proof.
  intros ops env p nested params table rd initial cvs block out g pre gens facts count closed formers
    position cv major rhss row.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as[_[_ indexed]].
  destruct(indexed position cv major rhss row)as[rc[incoming[c[recorded[selected[checked major_class]]]]]].
  destruct(GeneratedRawPrefix.checked ops env g(InductiveBlocks.blockK p)rc incoming c cv pre
    (SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    ltac:(rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
      (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact count)
    closed(formers c)checked)as[width[domains[body[stripped prefix]]]].
  split.
  - unfold InductiveBlocks.rulePrefixAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec recorded);exact width.
  - unfold SourceTargetClasses.prefixDomains,SourceTargetClasses.rawDomains.
    unfold SourceTargetClasses.Row in *.
    rewrite row;cbn[fst].
    unfold InductiveBlocks.rulePrefixAt,InductiveBlocks.majorIdxAt.
    rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec recorded),stripped;exact prefix.

Qed.
End SourceReturnedPrefix.
Print Assumptions SourceReturnedPrefix.at_row.
