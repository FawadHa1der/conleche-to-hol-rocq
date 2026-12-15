(** Classify a completed scalar driver return, including decline and
    source errors. Source acceptance forces the matching success word
    exactly when the driver does not take a resource exit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLStatementContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiSequential
  AguaLTrampolineExit AguaLCompilerOutcome AguaLDriverSource AguaLDriverOutcome
  AguaLDriverSuccess AguaCheckerTable AguaCheckerCompleteDriverExecution
  AguaCheckerDriverAcceptance.
Import X64Words X64 AguaLTable AguaLStatementContract AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLAbiLayout AguaLAbiSequential AguaLTrampolineExit
  AguaLCompilerOutcome AguaLDriverSource AguaLDriverOutcome AguaLDriverSuccess.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverObservation.

Definition SourceReply (r : AguaL.result (list word * AguaL.mem)) d :=
  regs d RDX = W 1 \/
  (regs d RDX = W 0 /\ exists values memory,
     r = AguaL.Ok (values,memory) /\ regs d RAX = hd (W 0) values) \/
  (regs d RDX = W 2 /\ exists e,
     r = AguaL.Error e /\ e <> AguaL.OutOfFuel /\ regs d RAX = errorCode e).

Lemma source_reply G r d : (0 < nres (layoutTable G))%nat ->
  ProgramOutcome G r d -> SourceReply r d.
Proof.
  intros Count Outcome. destruct (@program_scalar_outcome G r d Count Outcome)
    as [Resource|Result]; [now left|right].
  destruct r as [[vs m]|e].
  - left. destruct Result as [Status [Word _]]. split; [exact Status|].
    exists vs,m. now split.
  - right. destruct e; [contradiction| | | ].
    all: destruct Result as [Status Word]; split; [exact Status|];
      eexists; split; [reflexivity|split; [discriminate|exact Word]].
Qed.

Local Opaque checkerDriverFirst checkerDriverSecond checkerTable.
Theorem source_acceptance_result input pins :
  CheckerDriverSourceAccepts input pins <->
  exists vs m, checkerDriverResult input pins = AguaL.Ok (vs,m) /\
    hd (W 0) vs = checkerAccept.
Proof.
  split.
  - intros (vs & m & First & Choice). unfold checkerDriverResult, DriverResult.
    rewrite First. cbn beta iota zeta. destruct Choice as [Direct|[Marked (ws & u & Second & Accept)]].
    + exists vs,m. rewrite Direct. split; reflexivity.
    + exists ws,u. rewrite (proj2 (Z.ltb_ge _ _) Marked). now split.
  - intros (vs & m & Run & Accept).
    exact (checker_driver_result_accepts input pins vs m Run Accept).
Qed.

Lemma reply_accepts r d expected :
  SourceReply r d ->
  ((regs d RDX = W 0 /\ regs d RAX = expected) <->
   (regs d RDX <> W 1 /\
    exists vs m, r = AguaL.Ok (vs,m) /\ hd (W 0) vs = expected)).
Proof.
  intro Reply. split.
  - intros [Status Word]. split; [rewrite Status; exact (proj1 driver_status_distinct)|].
    destruct Reply as [Decline|[[Ok (vs & m & Run & Head)]|[Err _]]].
    + exfalso. exact (proj1 driver_status_distinct (eq_trans (eq_sym Status) Decline)).
    + exists vs,m. exact (conj Run (eq_trans (eq_sym Head) Word)).
    + exfalso. exact (proj2 driver_status_distinct (eq_trans (eq_sym Status) Err)).
  - intros [Active (vs & m & Run & Head)].
    destruct Reply as [Decline|[[Status (ws & u & Result & Word)]|[_ [e [Error _]]]]].
    + contradiction.
    + rewrite Run in Result. injection Result as Same _. subst ws.
      exact (conj Status (eq_trans Word Head)).
    + rewrite Run in Error. discriminate.
Qed.

Lemma reply_equivalence r d expected P :
  (P <-> exists vs m, r = AguaL.Ok (vs,m) /\ hd (W 0) vs = expected) ->
  SourceReply r d ->
  ((regs d RDX = W 0 /\ regs d RAX = expected) <-> (regs d RDX <> W 1 /\ P)).
Proof. intros E Reply. rewrite E. exact (reply_accepts r d expected Reply). Qed.

Definition SourceVerdict input pins d :=
  SourceReply (checkerDriverResult input pins) d /\
  ((regs d RDX = W 0 /\ regs d RAX = checkerAccept) <->
    (regs d RDX <> W 1 /\ CheckerDriverSourceAccepts input pins)).

Theorem driver_verdict base ip pp sp input pins original target s :
  ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
    (checkerDriverResult input pins) s ->
  SourceVerdict input pins (machine s).
Proof.
  intro Return.
  assert (Count : (0 < nres (layoutTable (DriverLayout
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins))))%nat).
  { apply driver_layout_cases; exact checker_driver_result_count. }
  pose proof (source_reply _ _ _ Count (returned_outcome (proj2 Return))) as Reply.
  split; [exact Reply|].
  exact (reply_equivalence (checkerDriverResult input pins) (machine s) checkerAccept
    (CheckerDriverSourceAccepts input pins) (source_acceptance_result input pins) Reply).
Qed.

End AguaLDriverObservation.
Print Assumptions AguaLDriverObservation.source_acceptance_result.
Print Assumptions AguaLDriverObservation.driver_verdict.
