(** The executed container-occurrence guards provide parameter arity
    and hereditary frames for the table-preserving nested group walk. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono SourceFrame SourceScopes
  NestContainerFrames NestedOccurrenceDerivation SourceCallImages NestedTableFields NestedTableFrames.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTableOccurrences.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedTableFields.
Theorem checked:forall ops env ctx rec,
  SourceScopes.Scoped env->(forall n,ctxFind ctx n=Env_find env n)->WalkScoped ctx rec->
  Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->forall prog dep kb n us args st kind out,
  nestCont ctx ops env rec prog kb n us args st=ret(kind,out)->
  Forall(SourceFrame.Frame dep)args->SourceCallImages.Progressive ctx prog->StateScoped ctx st->StateScoped ctx out.
Proof.
  intros ops env ctx rec scopes lookup callback parameters prog dep kb n us args st kind out run frames progressive table.
  unfold nestCont in run;apply bind_ok in run as[[np cs][container run]];
    apply bind_ok in run as[[][valid run]];apply guard_ok in valid as[valid _].
  cbn[fst snd]in valid;apply negb_true_iff in valid;apply orb_false_iff in valid as[enough _];apply Nat.ltb_ge in enough.
  apply bind_ok in run as[[][nonquot run]];apply bind_ok in run as[[][bounds run]];apply guard_ok in bounds as[bounds _].
  apply bind_ok in run as[[ni cty][checked run]];apply bind_ok in run as[[][arity run]].
  cbn[fst snd]in run,checked,bounds.
  exact(NestedTableFrames.key ops env ctx rec scopes lookup callback parameters prog kb n us(firstn np args)np cty ni st kind out run
    ltac:(rewrite length_firstn,Nat.min_l by exact enough;reflexivity)checked
    (NestContainerFrames.range_guard dep(hiAt ctx(length prog))(firstn np args)
      (NestedOccurrenceDerivation.first_frames dep args frames np)bounds)progressive table).
Qed.
End NestedTableOccurrences.
Print Assumptions NestedTableOccurrences.checked.
