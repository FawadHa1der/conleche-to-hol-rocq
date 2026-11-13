(** Read the exact prefix using closure only at actual bounded former positions. The source
    type/rule loops retain the declaration position and the selected class
    separately; the proof never identifies these two indices. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenTyping FlatTeleAcc GeneratedPrefixClosed GeneratedRawPrefix SourceRecursorWitness RecursorBatchFacts SourceTargetClasses ClassFieldBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedBoundedPrefix.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem at_row:forall ops envI env p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  length params=InductiveBlocks.bs_nP p->GeneratedPrefixClosed.SourceClosed g->
  Forall GeneratedPrefixClosed.Closed(genFormerTys g)->
  forall position cv major rhss,nth_error out position=Some(cv,(major,rhss))->
  InductiveBlocks.rulePrefixAt p position=length pre /\
  SourceTargetClasses.prefixDomains p out position=FlatTelescopeAccessibility.readFields 0 pre.
Proof.
  intros ops envI env p params ctors rd initial nested table cvs block out g pre gens classes facts count closed formers
    position cv major rhss row.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as[_[_ indexed]].
  destruct(indexed position cv major rhss row)as[rc[incoming[c[recorded[selected[checked major_class]]]]]].
  assert(formerBound:c<length(genFormerTys g)).
  { rewrite(ClassFieldBounds.resultMapM_length _ _ _ _ _(SourceRecursorWitness.formers _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)),
      (ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)).
    exact(proj1(Forall_forall _ _)(proj2(proj2(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes)))c
      (nth_error_In _ _ selected)). }
  destruct(GeneratedRawPrefix.checked ops env g(InductiveBlocks.blockK p)rc incoming c cv pre
    (SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    ltac:(rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
      (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact count)
    closed(GeneratedPrefixClosed.nth_closed _ _ _ formers formerBound)checked)as[width[domains[body[stripped prefix]]]].
  split.
  - unfold InductiveBlocks.rulePrefixAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec recorded);exact width.
  - unfold SourceTargetClasses.prefixDomains,SourceTargetClasses.rawDomains.
    unfold SourceTargetClasses.Row in *.
    rewrite row;cbn[fst].
    unfold InductiveBlocks.rulePrefixAt,InductiveBlocks.majorIdxAt.
    rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec recorded),stripped;exact prefix.

Qed.
End SourceReturnedBoundedPrefix.
Print Assumptions SourceReturnedBoundedPrefix.at_row.
