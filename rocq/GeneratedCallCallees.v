(** Every row in a generated RHS names a real returned recursor, even if
    its argument domain is empty. The proof uses execution, not a witness
    that inhabits the recursive field's domain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceRecursorWitness SourceTargetClasses BlockRecursorFacts GeneratedCallData GeneratedCallRun
  GeneratedCalleeClass GeneratedCalleeSelection.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallCallees.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env0 env p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  length gens=length(readClasses rd) /\
  forall us c j rhs,
  classGenRule g(classRecOf(readClasses rd)gens)us(GeneratedCallData.classOf rd c)
    (GeneratedCallData.constructor g rd c j)=Some rhs->
  forall row,In row(GeneratedCallData.data g rd c j)->
  GeneratedCallData.callee row<length out /\
  cv_name(nth(GeneratedCallData.callee row)gens InductiveBlocks.defaultCV)=
    cv_name(fst(nth(GeneratedCallData.callee row)out SourceTargetClasses.defaultRow)).
Proof.
  intros ops env0 env p params ctors rd initial nested table cvs block out g pre gens classes facts.
  assert(size:length gens=length(readClasses rd)).
  { rewrite(GeneratedCalleeClass.checked_count _ _ _ _ _ _ _ classes).
    exact(proj1(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _
      (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))). }
  split;[exact size|].
  intros us c j rhs generated row listed.
  destruct(GeneratedCallRun.rows _ _ _ _ _ _ generated)as[fvs[res[ws[opened[restored parts]]]]].
  unfold GeneratedCallData.data in listed;rewrite opened,restored in listed.
  apply in_map_iff in listed as[[i[t tele]][<- inside]].
  destruct(parts i t tele inside)as[vs[indices[name[part called]]]].
  rewrite(GeneratedCallRun.row_read _ _ _ _ _ _ _ _ _ _ part);cbn[GeneratedCallData.callee].
  destruct(GeneratedCalleeClass.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts t name called)
    as[bound[reading[major[named member]]]].
  split;[exact bound|].
  rewrite <-(proj2(proj2(GeneratedCalleeSelection.actual rd gens t name size called)));exact named.
Qed.
End GeneratedCallCallees.
Print Assumptions GeneratedCallCallees.checked.
