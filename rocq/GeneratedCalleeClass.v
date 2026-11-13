(** A concrete generated call selects the actual returned recursor row.
    The class reader, type loop and rule loop supply exact lengths and
    preserve recursor order separately from class and member order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockHoleFacts BlockRecursorFacts RecursorBatchFacts SourceRecursorWitness SourceTargetClasses
  GeneratedCallData GeneratedCalleeSelection.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCalleeClass.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma read_count:forall np nPc recs rd,classRead np nPc recs=Some rd->length(readClasses rd)=length recs.
Proof.
  intros np nPc recs rd run;unfold classRead in run.
  destruct(hd_error recs)as[rc|];try discriminate;cbn[optionBind]in run.
  destruct(openPisAtFvars _ _ _)as[[fvs tail]|];try discriminate;cbn[optionBind snd]in run.
  destruct(classReadSlots _ _ _ _ _ _)as[ss|];try discriminate;cbn[optionBind]in run.
  destruct(optionMapM _ _)as[cs|]eqn:selected;try discriminate;inversion run;subst rd.
  cbn[readClasses];exact(proj1(BlockHoleFacts.optionMapM_nth _ _ _ _ _ selected)).
Qed.
Lemma checked_count:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->length(readClasses rd)=length(InductiveBlocks.bs_recs p).
Proof.
  intros ops env p params ctors rd ms run;unfold checkBlockClasses in run.
  apply bind_ok in run as[rd'[read run]];apply unwrap_ok in read.
  apply bind_ok in run as[keys[_ run]];apply bind_ok in run as[majors[_ run]];
    apply bind_ok in run as[[][_ run]];inversion run;subst rd'.
  exact(read_count _ _ _ _ read).
Qed.
Theorem checked:forall ops env0 env p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops env p nested params table rd initial cvs block out g pre gens->
  forall target name,classRecOf(readClasses rd)gens target=Some name->
  let r:=GeneratedCallData.recursor rd target in
  r<length out /\nth_error(readClasses rd)r=Some target /\
  SourceTargetClasses.major out r=nth target(genClasses g)defaultMajor /\
  name=cv_name(fst(nth r out SourceTargetClasses.defaultRow)) /\
  InductiveBlocks.recTgtAt p r=
    match majorMember(nth target(genClasses g)defaultMajor)with Some m=>m|None=>InductiveBlocks.blockK p end.
Proof.
  intros ops env0 env p params ctors rd initial nested table cvs block out g pre gens accepted facts target name called r.
  pose proof(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as types.
  pose proof(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as rules.
  pose proof(proj1(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ types))as genCount.
  pose proof(checked_count _ _ _ _ _ _ _ accepted)as readCount.
  destruct(GeneratedCalleeSelection.actual rd gens target name ltac:(lia)called)as[bound[selected named]].
  fold r in bound,selected,named.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ types rules)as[outCount[_ aligned]].
  assert(outBound:r<length out)by lia.
  destruct(nth r out SourceTargetClasses.defaultRow)as[decl[major rhss]]eqn:row.
  assert(found:nth_error out r=Some(decl,(major,rhss))).
  { rewrite <-row;apply nth_error_nth';exact outBound. }
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules r decl major rhss found)
    as[c[declFound[classFound[majorEq rule]]]].
  rewrite selected in classFound;inversion classFound;subst c.
  destruct(aligned r decl major rhss found)as[rc[incoming[c[rcFound[classFound2[typeRun _]]]]]].
  rewrite selected in classFound2;inversion classFound2;subst c.
  split;[exact outBound|split;[exact selected|split]].
  - unfold SourceTargetClasses.major;change(fst(snd(nth r out SourceTargetClasses.defaultRow))=nth target(genClasses g)defaultMajor).
    rewrite row;exact majorEq.
  - split.
    + cbn[fst];rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV declFound)in named;exact named.
    + unfold InductiveBlocks.recTgtAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec rcFound).
      exact(proj1(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ typeRun)).
Qed.
End GeneratedCalleeClass.
Print Assumptions GeneratedCalleeClass.checked.
