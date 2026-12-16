(** Successful deferred installation keeps the same four observed graphs,
    including all scratch rows. The guard traversals write memo tables,
    while EREC, IW and the environment are above the arena. No effect
    premise for install_header or install_value_guards is used. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaLPendingGraphState AguaLPendingGraphPath AguaCheckerSourceProgram AguaCheckerSourcePart051.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingGraphState AguaLPendingGraphPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphDeferred.
Local Notation P := AguaCheckerSourceProgram.

Definition deferredOrdinary name := existsb (String.eqb name)
  (match String.length name with
   | 6%nat => ["cv_lps"]
   | 7%nat => ["er_copy";"erec_ci";"erec_vg"]
   | 8%nat => ["dlp_copy";"env_push";"er_to_iw";"iw_alloc";
       "iw_reset";"sl_nodup"]
   | 10%nat => ["erec_alloc"]
   | 11%nat => ["env_row_set";"sl_contains"]
   | 13%nat => ["has_fvar_fast";"install_value";"reserved_from"]
   | 14%nat => ["install_header"]
   | 17%nat => ["reserved_contains"]
   | 20%nat => ["consts_resolve_ffast";"install_value_guards"]
   | 24%nat => ["all_level_params_defined";"loose_bvars_bounded_fast"]
   | _ => [] end).
Definition deferred := Domain deferredOrdinary
  (fun f _ => AguaLPendingGuardWrites.calls f || String.eqb f "unresolved_consts_error") (fun _ => false).
Lemma deferred_checked : check deferred P = true.
Proof. vm_compute. reflexivity. Qed.

(** Every finite successful execution of this syntax would have to
    fall through. The trailing Stop then excludes success altogether.
    No condition on any callee's effects is needed on that branch. *)
Fixpoint falls c :=
  match c with
  | Skip | Call _ _ _ | Stop _ => true
  | Seq a b | Ite _ a b => falls a && falls b
  | _ => false
  end.
Fixpoint aborts c :=
  match c with
  | Stop _ => true
  | Seq a b => falls a && aborts b
  | _ => false
  end.

Lemma diagnostic : lookup P "unresolved_consts_error" = Some AguaCheckerSourceFn1662.
Proof. reflexivity. Qed.
Lemma terminal : aborts (body AguaCheckerSourceFn1662) = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke run W U.

Lemma normal k c :
  falls c = true ->
  forall s r t, step P (exec P k) c s = Ok (r,t) -> r = Normal.
Proof.
  induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros Safe s r t Run; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Final. subst r. reflexivity.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    rewrite (IHa A s flag mid First) in Rest. exact (IHb B mid r t Rest).
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [value [_ Branch]]. destruct value.
    + exact (IHa A s r t Branch).
    + exact (IHb B s r t Branch).
  - destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[ws mid] [_ Done]].
    injection Done as Signal Final. subst r. reflexivity.
  - destruct (bind_ok Run) as [v [_ Bad]]. discriminate Bad.
Qed.

Lemma stopped k c :
  aborts c = true ->
  forall s r t, step P (exec P k) c s <> Ok (r,t).
Proof.
  induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros Safe s r t Run; try discriminate Safe; cbn [step] in Run.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    rewrite (normal k a A s flag mid First) in Rest. exact (IHb B mid r t Rest).
  - destruct (bind_ok Run) as [v [_ Bad]]. discriminate Bad.
Qed.

Lemma no_diagnostic fuel args s replies t :
  invoke P (exec P fuel) "unresolved_consts_error" args s <> Ok (replies,t).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ diagnostic Run)
    as (flag & last & Body & _ & _).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  exact (stopped k _ terminal _ _ _ Body).
Qed.

Lemma guard x f k args s replies t :
  AguaLPendingGuardWrites.calls f = true ->
  invoke P (exec P k) f args s = Ok (replies,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof.
  intros Allowed Call [NL [Us Es]].
  rewrite invoke_from_run in Call.
  destruct (run P k f args (heap s)) as [[values after]|err] eqn:Run; [|discriminate].
  injection Call as Values Final. subst t.
  pose proof (AguaLPendingGuardWrites.effect _ _ _ _ _ _ Allowed Run) as Frame.
  split.
  - exact (AguaLPendingGuardGraphs.shared _ _ _ _ Frame NL).
  - exact (conj (AguaLPendingGuardGraphs.lists _ _ _ Frame Us)
                (AguaLPendingGuardGraphs.expressions _ _ _ Frame Es)).
Qed.

Lemma leaves x root fuel args m : Leaves deferred (Observed x) root fuel args m.
Proof.
  intros owner k outputs f es s vs replies t Allowed Path Args Call Now.
  change (AguaLPendingGuardWrites.calls f || String.eqb f "unresolved_consts_error" = true)
    in Allowed.
  apply orb_true_iff in Allowed as [Guard|Stop].
  - exact (guard _ _ _ _ _ _ _ Guard Call Now).
  - apply String.eqb_eq in Stop. subst f.
    exact (False_rect _ (no_diagnostic _ _ _ _ _ Call)).
Qed.

Theorem preserve x root fuel args s replies t :
  deferredOrdinary root = true ->
  invoke P (exec P fuel) root args s = Ok (replies,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof.
  intros Allowed Run Before.
  refine (AguaLPendingGraphPath.call deferred (Observed x) root fuel args (heap s)
    deferred_checked (AguaLPendingGraphPath.preserve x) _
    (leaves _ _ _ _ _) s replies t Allowed eq_refl Before Run).
  intros u test Now Eq Bad. discriminate Bad.
Qed.

Theorem install x k i v ci code s replies t :
  invoke P (exec P k) "install_value" [i;v;ci;code] s = Ok (replies,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof. exact (preserve x "install_value" k _ s replies t eq_refl). Qed.
End AguaLPendingGraphDeferred.
Print Assumptions AguaLPendingGraphDeferred.deferred_checked
  AguaLPendingGraphDeferred.no_diagnostic AguaLPendingGraphDeferred.guard
  AguaLPendingGraphDeferred.preserve AguaLPendingGraphDeferred.install.
