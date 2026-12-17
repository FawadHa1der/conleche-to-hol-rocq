(** Two observed checker returns can come from different step counts and
    flag streams. Their restored registers always agree. Their active
    results agree at the exact driver layout, including the represented
    source heap on success. A machine resource exit on either side
    remains a separate possibility. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLStatementContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiSequential AguaLDriverSource AguaLNumericChecker
  AguaCheckerTable AguaCheckerCompleteDriverExecution AguaCheckerDriverAcceptance.
Import X64Words X64 AguaLTable AguaLStatementContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiSequential AguaLDriverSource AguaLNumericChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReplyAgreement.

Definition SharedResult G (r : AguaL.result (list word * AguaL.mem)) u v :=
  regs u RDX = W 1 \/ regs v RDX = W 1 \/
  (regs u RDX = regs v RDX /\ regs u RAX = regs v RAX /\
    ((exists vs m,
        r = AguaL.Ok (vs,m) /\
        regs u RDX = W 0 /\ regs v RDX = W 0 /\
        regs u RAX = hd (W 0) vs /\ regs v RAX = hd (W 0) vs /\
        ProgramResults G vs u /\ ProgramResults G vs v /\
        MemRel G m (dmem u) /\ MemRel G m (dmem v)) \/
     (exists e,
        r = AguaL.Error e /\ e <> AguaL.OutOfFuel /\
        regs u RDX = W 2 /\ regs v RDX = W 2 /\
        regs u RAX = errorCode e /\ regs v RAX = errorCode e))).

Lemma compare_results G r u v :
  (0 < nres (layoutTable G))%nat ->
  ProgramOutcome G r u -> ProgramOutcome G r v -> SharedResult G r u v.
Proof.
  intros Count [Declined|First] Other.
  { left. exact Declined. }
  right. destruct Other as [Declined|Second].
  { left. exact Declined. }
  right. destruct r as [[vs m]|e].
  - destruct First as [S1 [Results1 Memory1]].
    destruct Second as [S2 [Results2 Memory2]].
    assert (Head : forall x, ProgramResults G vs x -> regs x RAX = hd (W 0) vs).
    { intros x [_ Values]. specialize (Values 0%nat Count). destruct vs; exact Values. }
    pose proof (Head u Results1) as A1. pose proof (Head v Results2) as A2.
    split; [exact (eq_trans S1 (eq_sym S2))|].
    split; [exact (eq_trans A1 (eq_sym A2))|].
    left. exists vs,m. split; [reflexivity|].
    split; [exact S1|]. split; [exact S2|]. split; [exact A1|]. split; [exact A2|].
    exact (conj Results1 (conj Results2 (conj Memory1 Memory2))).
  - destruct e; [exact (False_rect _ First)| | |].
    all: destruct First as [S1 A1]; destruct Second as [S2 A2].
    all: split; [exact (eq_trans S1 (eq_sym S2))|].
    all: split; [exact (eq_trans A1 (eq_sym A2))|].
    all: right; eexists; split; [reflexivity|].
    all: split; [discriminate|exact (conj S1 (conj S2 (conj A1 A2)))].
Qed.

Local Opaque checkerTable checkerDriverFirst checkerDriverResult.
Definition replyLayout base ip pp input pins :=
  DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins).

Record ReplyAgreement base ip pp input pins s t : Prop := {
  ra_pc : pc s = pc t;
  ra_rsp : regs (machine s) RSP = regs (machine t) RSP;
  ra_rbp : regs (machine s) RBP = regs (machine t) RBP;
  ra_rbx : regs (machine s) RBX = regs (machine t) RBX;
  ra_r12 : regs (machine s) R12 = regs (machine t) R12;
  ra_r13 : regs (machine s) R13 = regs (machine t) R13;
  ra_r14 : regs (machine s) R14 = regs (machine t) R14;
  ra_r15 : regs (machine s) R15 = regs (machine t) R15;
  ra_result : SharedResult (replyLayout base ip pp input pins)
    (checkerDriverResult input pins) (machine s) (machine t)
}.

Theorem reply_agreement b base size ip pp sp input pins d target s t :
  CheckerReturn b base size ip pp sp input pins d target s ->
  CheckerReturn b base size ip pp sp input pins d target t ->
  ReplyAgreement base ip pp input pins s t.
Proof.
  intros [[_ [[Here First] _]] _] [[_ [[There Second] _]] _].
  constructor.
  - exact (eq_trans Here (eq_sym There)).
  - exact (eq_trans (returned_stack First) (eq_sym (returned_stack Second))).
  - exact (eq_trans (returned_rbp First) (eq_sym (returned_rbp Second))).
  - exact (eq_trans (returned_rbx First) (eq_sym (returned_rbx Second))).
  - exact (eq_trans (returned_r12 First) (eq_sym (returned_r12 Second))).
  - exact (eq_trans (returned_r13 First) (eq_sym (returned_r13 Second))).
  - exact (eq_trans (returned_r14 First) (eq_sym (returned_r14 Second))).
  - exact (eq_trans (returned_r15 First) (eq_sym (returned_r15 Second))).
  - refine (compare_results (replyLayout base ip pp input pins)
      (checkerDriverResult input pins) (machine s) (machine t) _
      (returned_outcome First) (returned_outcome Second)).
    unfold replyLayout. apply driver_layout_cases; exact checker_driver_result_count.
Qed.
End X64ReplyAgreement.
