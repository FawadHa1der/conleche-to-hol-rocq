(** Every returned generated recursor keeps its class's actual outside
    checks, pin calls and exact parameter annotations. All source class
    selection bounds come from the reader. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceFrame SourceVariableBindings SourceOpenBindings ClassSeedInputs ClassOutsideFacts ClassPinRuns
  ClassMajorBindings ClassReturnedProperties.
Unset Implicit Arguments.
Module ClassGeneratedInputs.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame SourceVariableBindings.
Theorem parameter_frames:forall params,SourceOpenBindings.Bound params->Forall(Frame(length params))params.
Proof.
  intros params bounded;apply Forall_forall;intros x belongs;apply known_frame.
  - intros i ty found;destruct(bounded i(EFVar i ty)found)as[t[equal[frame known]]];inversion equal;subst;exact frame.
  - exact(SourceOpenBindings.self params bounded x belongs).
  - apply In_nth_error in belongs as[i found];destruct(bounded i x found)as[ty[-> rest]];reflexivity.
Qed.
Definition Holds ops env p params m:=ClassOutsideFacts.Holds env p m /\
  ClassPinRuns.Holds ops env(InductiveBlocks.bs_nP p)m /\
  Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs m) /\Forall(Known params)(majorArgs m).
Theorem checked:forall ops env p params ctors rd ms,
  SourceOpenBindings.Bound params->length params=InductiveBlocks.bs_nP p->
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(Holds ops env p params)ms.
Proof.
  intros ops env p params ctors rd ms bounded count run.
  pose proof(parameter_frames params bounded)as frames;rewrite count in frames.
  pose proof(ClassOutsideFacts.checked _ _ _ _ _ _ _ run)as outside.
  pose proof(ClassPinRuns.checked _ _ _ _ _ _ _ run)as pins.
  pose proof(ClassSeedInputs.checked _ _ _ _ _ _ _ frames count run)as inputs.
  pose proof(ClassMajorBindings.checked _ _ _ _ _ _ _ bounded count run)as known.
  apply Forall_forall;intros m belongs;split;[exact(proj1(Forall_forall _ _)outside m belongs)|split].
  - exact(proj1(Forall_forall _ _)pins m belongs).
  - split;[exact(proj1(proj1(Forall_forall _ _)inputs m belongs))|exact(proj1(Forall_forall _ _)known m belongs)].
Qed.
Theorem generated:forall ops env1 env2 p params ctors rd initial nested table cvs block out,
  SourceOpenBindings.Bound params->length params=InductiveBlocks.bs_nP p->
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->
  genRecCheck ops env2 p nested params table rd initial cvs block=ret out->
  Forall(fun row=>Holds ops env1 p params(fst(snd row)))out.
Proof.
  intros ops env1 env2 p params ctors rd initial nested table cvs block out bounded count checked_run generated_run.
  exact(ClassReturnedProperties.generated(Holds ops env1 p params)(fun m es h=>h)
    ops env1 env2 p params ctors rd initial nested table cvs block out checked_run
    (checked _ _ _ _ _ _ _ bounded count checked_run)generated_run).
Qed.
End ClassGeneratedInputs.
Print Assumptions ClassGeneratedInputs.generated.
