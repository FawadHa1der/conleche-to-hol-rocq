(** Every returned recursor row refers to a real normalized class. The
    bounds come from the original class reader, and the generated type
    checks retain the corresponding mutual-member target separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassFieldBounds BlockRecursorFacts RecursorBatchFacts SourceRecursorWitness SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedClassRows.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env0 env p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  forall c,c<length out->
  exists target,target<length(genClasses g) /\nth_error(readClasses rd)c=Some target /\
    SourceTargetClasses.major out c=nth target(genClasses g)defaultMajor /\
    In(SourceTargetClasses.major out c)(genClasses g) /\
    InductiveBlocks.recTgtAt p c=
      match majorMember(SourceTargetClasses.major out c)with Some m=>m|None=>InductiveBlocks.blockK p end.
Proof.
  intros ops env0 env p params ctors rd initial nested table cvs block out g pre gens classes facts c bound.
  pose proof(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as types.
  pose proof(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as rules.
  pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as normal.
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes)as[_[_ bounds]].
  pose proof(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ normal)as size.
  destruct(nth c out SourceTargetClasses.defaultRow)as[cv[major rhss]]eqn:row.
  assert(found:nth_error out c=Some(cv,(major,rhss)))by(rewrite <-row;apply nth_error_nth';exact bound).
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ types rules)as[_[_ aligned]].
  destruct(aligned c cv major rhss found)as[rc[incoming[target[rcFound[classFound[typeRun majorEq]]]]]].
  assert(targetBound:target<length(genClasses g)).
  { rewrite size;exact(proj1(Forall_forall _ _)bounds target(nth_error_In _ _ classFound)). }
  assert(majorRow:SourceTargetClasses.major out c=major).
  { change(fst(snd(nth c out SourceTargetClasses.defaultRow))=major);rewrite row;reflexivity. }
  exists target;split;[exact targetBound|split;[exact classFound|split;[rewrite majorRow;exact majorEq|split]]].
  - rewrite majorRow,majorEq;apply nth_In;exact targetBound.
  - unfold InductiveBlocks.recTgtAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec rcFound),majorRow,majorEq.
    exact(proj1(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ typeRun)).
Qed.
End SourceReturnedClassRows.
Print Assumptions SourceReturnedClassRows.checked.
