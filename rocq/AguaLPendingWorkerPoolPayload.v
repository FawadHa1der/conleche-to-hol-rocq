(** Only existing scratch rows with nonempty data need a bound.
    The three list and ROM primitives preserve those data below the
    incoming cursor. Arithmetic calls retain their original obligation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix
  AguaLArenaUniverseListPoolBounded AguaLArenaPromotionList AguaLPendingLqPath
  AguaLPendingScratchPool AguaLPendingWorkerGraphCode
  AguaCheckerSourceProgram AguaLInlineBody AguaLPendingWorkerLeaves AguaLPendingPoolSites
  AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolCursor
  AguaLPendingWorkerPoolPrefix AguaLPendingWorkerPoolAccess
  AguaLPendingWorkerInterns AguaLPendingWorkerGraphEffects.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix
  AguaLArenaUniverseListPoolBounded AguaLArenaPromotionList AguaLPendingLqPath
  AguaLPendingScratchPool AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolPayload.
Local Notation P := AguaCheckerSourceProgram.

Module E := AguaLPendingWorkerPoolEntry.
Module Cursor := AguaLPendingWorkerPoolCursor.
Module Access := AguaLPendingWorkerPoolAccess.
Module Prefix := AguaLPendingWorkerPoolPrefix.
Module L := AguaLPendingWorkerLeaves.
Module Sites := AguaLPendingPoolSites.
Module I := AguaLPendingWorkerInterns.
Module G := AguaLPendingWorkerGraphEffects.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Definition Fits m c j k := forall i,
  U i < U (count (constructorSchema c) m (W 1)) ->
  let offset := field (constructorSchema c) m (W 1) i (W j) in
  let len := field (constructorSchema c) m (W 1) i (W k) in
  0 < U len -> U offset + U len <= U (poolTop m).
Definition Bounded m := Fits m CLevels 0 1 /\ Fits m CLit 1 2.

Lemma data m t o n :
  PoolPrefixAgree m t (poolTop m) ->
  (0 < U n -> U o + U n <= U (poolTop m)) ->
  poolWords t o n = poolWords m o n.
Proof.
  intros Agree Bound. destruct (Z.eq_dec (U n) 0) as [Empty|Nonempty].
  - unfold poolWords. rewrite Empty. reflexivity.
  - exact (pool_words_prefix _ _ _ _ _ Agree (Bound ltac:(pose proof (U_range n);lia))).
Qed.
Lemma preserved m t : PoolPrefixAgree m t (poolTop m) ->
  Bounded m -> Access.Payloads m t.
Proof.
  intros Agree [Lists Lits]. split; intros i Live.
  - exact (data m t _ _ Agree (Lists i Live)).
  - exact (data m t _ _ Agree (Lits i Live)).
Qed.

Definition short f := f = "rom_lit" \/ f = "str_ls1" \/ f = "spn_ls".
Lemma classify f : pool f = true -> short f \/ Sites.arithmetic f = true.
Proof.
  intro Pool. unfold pool in Pool. apply existsb_exists in Pool as [g [Member Same]].
  apply String.eqb_eq in Same. subst f.
  destruct Member as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]]]]];
    subst g; first [right; reflexivity|left; unfold short; solve [auto]].
Qed.
Lemma effect k f values m replies t :
  short f -> List.length values = Sites.arity f ->
  run P k f values m = Ok (replies,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros [Eq|[Eq|Eq]] Len Run; subst f.
  - change (List.length values = 1%nat) in Len.
    destruct values as [|a [|b bs]]; try discriminate Len.
    exact (Prefix.rom_prefix _ _ _ _ _ Run).
  - change (List.length values = 1%nat) in Len.
    destruct values as [|a [|b bs]]; try discriminate Len.
    exact (Prefix.str_prefix _ _ _ _ _ Run).
  - change (List.length values = 2%nat) in Len.
    destruct values as [|a [|b [|c cs]]]; try discriminate Len.
    exact (Prefix.many_prefix _ _ _ _ _ _ Run).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Calls (select : string -> Prop) (duty : mem -> mem -> Prop) :=
  forall owner k outputs f args s values replies t,
    pool f = true -> select f ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    duty (heap s) (heap t).
Definition Bounds := Calls short (fun m _ => Bounded m).
Definition Arithmetic := Calls (fun f => Sites.arithmetic f = true) Access.Payloads.

Lemma earlier : E.node root -> E.Entry initial ->
  Calls short (fun m t => PoolPrefixAgree m t (poolTop m)).
Proof.
  intros Root Entry owner k outputs f args s values replies t Pool Small Path Args Run.
  pose proof (Cursor.path _ _ _ _ _ _ _ _ Root Entry Path) as At.
  inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
  - cbn [Cursor.quiet] in Quiet. rewrite Pool in Quiet.
    cbn [negb] in Quiet. rewrite andb_false_r in Quiet. discriminate.
  - cbn [L.accepts] in Safe. rewrite (Cursor.allowed f Pool) in Safe.
    change (L.leaf Sites.rules f && L.admits Sites.rules f args = true) in Safe.
    apply andb_true_iff in Safe as [_ Arity].
    change (Nat.eqb (List.length args) (Sites.arity f) = true) in Arity.
    apply Nat.eqb_eq in Arity. rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Arity.
    rewrite invoke_from_run in Run.
    destruct (run P k f values (heap s)) as [[vs out]|err] eqn:Call; [|discriminate].
    injection Run as Same Final. subst t.
    exact (effect _ _ _ _ _ _ Small Arity Call (proj1 Start) (proj2 Start)).
Qed.

Theorem scratch :
  E.node root -> E.Entry initial -> Bounds -> Arithmetic ->
  Access.Scratch root fuel actual initial.
Proof.
  intros Root Entry Bound Math owner k outputs f args s values replies t Pool Path Args Run.
  destruct (classify _ Pool) as [Short|Arith].
  - exact (preserved _ _ (earlier Root Entry _ _ _ _ _ _ _ _ _ Pool Short Path Args Run)
      (Bound _ _ _ _ _ _ _ _ _ Pool Short Path Args Run)).
  - exact (Math _ _ _ _ _ _ _ _ _ Pool Arith Path Args Run).
Qed.
Theorem required base :
  E.node root -> E.Entry initial -> I.Children root fuel actual initial ->
  Bounds -> Arithmetic -> G.Misses root fuel actual initial base ->
  G.Required root fuel actual initial base.
Proof.
  intros Root Entry Child Bound Math Miss.
  exact (Access.required _ _ _ _ _ Root Entry Child (scratch Root Entry Bound Math) Miss).
Qed.
End Root.
End AguaLPendingWorkerPoolPayload.
