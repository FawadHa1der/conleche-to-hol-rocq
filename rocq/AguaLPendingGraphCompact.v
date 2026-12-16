(** Compaction copies frozen images into OUT. Check the compact call
    graph once for all word arrays through the last level side table.
    In particular this checks copy destinations, including each fz_i. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLProtectedArray AguaLPendingCompact
  AguaLPendingGraphState AguaCheckerSourceProgram.
Import AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLProtectedArray AguaLPendingCompact AguaLPendingGraphState.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphCompact.

Definition safe fd := forallb (fun a => arraySafeb a compact (body fd)) (seq 0 58).
Definition check (p : program) :=
  forallb (fun e => if compact (fst e) then safe (snd e) else true) p.

Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Lemma closed p : check p = true -> forall a, (a <? 58) = true -> ArrayClosed a compact p.
Proof.
  induction p as [|[key decl] rest IH]; intros Program a Small name fd Allowed Find;
    [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Allowed in Head. change (safe decl = true) in Head.
    unfold safe in Head. rewrite forallb_forall in Head.
    apply Head. apply in_seq. apply Nat.ltb_lt in Small. lia.
  - exact (IH Tail a Small name fd Allowed Find).
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.

Lemma reads k args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" args s = Ok (values,t) ->
  Reads (heap s) (heap t).
Proof.
  intro Run.
  assert (Keep : forall a, (arr a <? 58) = true -> words (heap t) a = words (heap s) a).
  { intros a Small.
    exact (call_array_preserved (arr a) compact AguaCheckerSourceProgram k
      "par_compact" args s values t (closed _ checked _ Small) eq_refl Run a eq_refl). }
  pose proof (Keep (tier0 1) eq_refl) as Control.
  split.
  - intro c. constructor.
    + now rewrite Control.
    + unfold readWord. now rewrite Control.
    + unfold readWord. now rewrite Control.
    + intros u _. unfold count,readWord. now rewrite Control.
    + intro u. split; apply Keep; destruct c; reflexivity.
  - split; [|split; [|split]]; intro u; apply Keep; reflexivity.
Qed.

Theorem keep k args s values t x :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" args s = Ok (values,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof. intro Run. exact (AguaLPendingGraphState.read x _ _ (reads _ _ _ _ _ Run)). Qed.

End AguaLPendingGraphCompact.
Print Assumptions AguaLPendingGraphCompact.keep.
