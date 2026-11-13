(** The emitter changes only its written pool cells.  In particular it
    preserves input bytes, globals, the control block, and both ID maps. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBceState
  AguaLArenaMemory AguaLFrontUtf8Model.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBceState AguaLArenaMemory AguaLFrontUtf8Model.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Frame.
Fixpoint utf8Cells q base (xs:list word) := match xs with
  | []=>[] | _::rest=>sub q base::utf8Cells (add q (W 1)) base rest end.
Theorem utf8_writes_bytes m tier q base xs : bytes(utf8Writes m tier q base xs)=bytes m.
Proof. revert m q;induction xs;intros m q;cbn [utf8Writes];[reflexivity|rewrite IHxs;reflexivity]. Qed.
Theorem utf8_writes_globals m tier q base xs : globals(utf8Writes m tier q base xs)=globals m.
Proof. revert m q;induction xs;intros m q;cbn [utf8Writes];[reflexivity|rewrite IHxs;reflexivity]. Qed.
Theorem utf8_writes_lengths m tier q base xs a :
  List.length(words(utf8Writes m tier q base xs) a)=List.length(words m a).
Proof. revert m q;induction xs;intros m q;cbn [utf8Writes];[reflexivity|rewrite IHxs;apply size_set64]. Qed.
Theorem utf8_writes_other m tier q base xs a : a<>tierA 0 tier ->
  words(utf8Writes m tier q base xs) a=words m a.
Proof.
  intro Apart;revert m q;induction xs;intros m q;cbn [utf8Writes];[reflexivity|rewrite IHxs].
  cbn [set64 words];destruct (tierEq a (tierA 0 tier)) eqn:E;[apply tierEq_eq in E;contradiction|reflexivity].
Qed.
Theorem utf8_writes_read_outside m tier q base xs i :
  Forall (fun address=>address<>i) (utf8Cells q base xs) ->
  readWord(utf8Writes m tier q base xs) (tierA 0 tier) i=readWord m (tierA 0 tier) i.
Proof.
  revert m q;induction xs;intros m q Outside;[reflexivity|].
  cbn [utf8Cells] in Outside;inversion Outside as [|x rest Head Tail];subst.
  cbn [utf8Writes];rewrite (IHxs _ _ Tail);apply read_word_set64_index;exact Head.
Qed.
Local Opaque U W add sub.
Theorem utf8_put_model_frame m top count cp advanced final :
  utf8PutModel m top count cp=Some(advanced,final) ->
  bytes final=bytes m /\ globals final=globals m /\
  (forall a,List.length(words final a)=List.length(words m a)) /\
  (forall a,arr a<>0%nat -> words final a=words m a).
Proof.
  unfold utf8PutModel;intro Run;destruct (_ <=? _) eqn:Bound;[discriminate|].
  injection Run as Advance Output;subst final;split;[apply utf8_writes_bytes|].
  split;[apply utf8_writes_globals|];split;[intro a;apply utf8_writes_lengths|].
  intros a Apart;apply utf8_writes_other;intro Same;apply (f_equal arr) in Same;exact(Apart Same).
Qed.
Print Assumptions utf8_put_model_frame.
End AguaLFrontUtf8Frame.
