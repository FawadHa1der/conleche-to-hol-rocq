(** Stop the recursive compiler simulation at the actual return PC or
    one of the three shared error handlers. Exhaustion is a machine exit
    in its own right. It imposes no condition on the interpreter result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64CodeOverlay X64MemoryOwnership
  AguaL AguaLCompileContext AguaLProgramRun AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLStatementPost AguaLStatementContract AguaLResultsContract
  AguaLPhysicalReturn AguaLFunctionReturnContract AguaLReturnedOverlay
  AguaLHeapRestriction AguaLHeapRepresentation AguaLInlineRun.
Import X64Words X64 X64Layout X64CodeOverlay X64MemoryOwnership
  AguaLCompileContext AguaLProgramRun AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLStatementPost AguaLStatementContract AguaLResultsContract
  AguaLPhysicalReturn AguaLFunctionReturnContract AguaLReturnedOverlay
  AguaLHeapRestriction AguaLHeapRepresentation AguaLInlineRun.
Open Scope string_scope.
Unset Implicit Arguments.
Module X64InternalExit.

Definition InternalExit G c d target fault abort exhausted
    (r : AguaL.result (list word * AguaL.mem)) s :=
  (pc s = target /\ TPost G 0 d (machine s) /\
    exists vs m, r = AguaL.Ok (vs,m) /\ MemRel G m (dmem (machine s)) /\
      ResultOut c vs (machine s)) \/
  (GPost G (frameTop d 0) d (machine s) /\
    ((pc s = fault /\ exists e, r = AguaL.Error e /\ PlainError e) \/
     (pc s = abort /\ r = AguaL.Error (AguaL.Aborted (regs (machine s) RBX))) \/
     pc s = exhausted)).

Lemma stop_at_exit prog (h : Host prog) G c d target fault abort exhausted
    p fuel f fd vs m :
  labels (hostExecutable h) "ca_error" = fault ->
  labels (hostExecutable h) "ca_abort" = abort ->
  labels (hostExecutable h) "ca_exhausted" = exhausted ->
  AguaL.lookup p f = Some fd ->
  FunctionExitConts G c 0 d
    (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs)))
    h target (InternalExit G c d target fault abort exhausted (AguaL.run p fuel f vs m)).
Proof.
  intros Fault Abort Empty Lookup. constructor.
  - intros signal l u Exec Memory Post Out. apply Ev_done.
    left. split; [reflexivity|]. split; [exact Post|].
    exists (AguaL.retVal signal),(AguaL.heap l).
    exact (conj (@run_body_success p fuel f fd vs m signal l Lookup Exec) (conj Memory Out)).
  - intros e u Exec Plain Post. apply Ev_done.
    right. split; [exact Post|]. left. split; [exact Fault|].
    exists e. exact (conj (@run_body_error p fuel f fd vs m e Lookup Exec) Plain).
  - intros code u Exec Post Value. apply Ev_done.
    right. split; [exact Post|]. right. left. split; [exact Abort|].
    cbn [machine]. rewrite Value. exact (@run_body_error p fuel f fd vs m _ Lookup Exec).
  - intros u Post. apply Ev_done.
    right. split; [exact Post|]. right. right. exact Empty.
Qed.

(** The image has the same contents at both ends. Ownership of an image
    byte follows from the final overlay, and all other bytes use Pres. *)
Lemma pres_overlay image G top m n physical final :
  Overlay image m physical -> Overlay image n final ->
  Pres G top m n -> Pres G top physical final.
Proof.
  intros Before After [Own Same]. constructor.
  - intros q [b Read]. specialize (Before q). specialize (After q).
    destruct (image q) as [v|].
    + exists v. exact (proj2 After).
    + unfold Owned. rewrite <- After. apply Own. exists b. rewrite Before. exact Read.
  - intros x Bound Stack Arrays Results Globals.
    specialize (Before (address x)). specialize (After (address x)).
    destruct (image (address x)) as [v|].
    + rewrite (proj2 After), (proj2 Before). reflexivity.
    + rewrite <- After, <- Before. exact (Same x Bound Stack Arrays Results Globals).
Qed.

Lemma result_overlay image c vs u v :
  DataOverlay image u v -> ResultOut c vs u -> ResultOut c vs v.
Proof.
  intros Frame [Count Out]. split; [exact Count|].
  intros i Bound. specialize (Out i Bound).
  unfold ResultAt in Out |- *. destruct (i <? maxRes)%nat.
  - rewrite <- (proj1 Frame). exact Out.
  - unfold resultAddr in Out |- *. rewrite <- (overlay_address image u v _ Frame).
    exact (overlay_load image 8 _ _ _ _ (proj2 (proj2 (proj2 Frame))) Out).
Qed.

Lemma tpost_overlay image G d d' u u' :
  DataOverlay image d d' -> DataOverlay image u u' ->
  TPost G 0 d u -> TPost G 0 d' u'.
Proof.
  intros [Start [_ [_ Before]]] [End [_ [_ After]]] [Stack BP Table Fuel Mem].
  constructor.
  - unfold frameTop in Stack |- *. rewrite <- End, <- Start. exact Stack.
  - rewrite <- End, <- Start. exact BP.
  - rewrite <- End, <- Start. exact Table.
  - rewrite <- End, <- Start. exact Fuel.
  - unfold frameTop in Mem |- *. rewrite <- Start.
    exact (pres_overlay image G _ _ _ _ _ Before After Mem).
Qed.

Lemma gpost_overlay image G d d' u u' :
  DataOverlay image d d' -> DataOverlay image u u' ->
  GPost G (frameTop d 0) d u -> GPost G (frameTop d' 0) d' u'.
Proof.
  intros [Start [_ [_ Before]]] [End [_ [_ After]]] [BP Mem].
  constructor.
  - rewrite <- End, <- Start. exact BP.
  - unfold frameTop in Mem |- *. rewrite <- Start.
    exact (pres_overlay image G _ _ _ _ _ Before After Mem).
Qed.

Theorem exit_overlay image G c d d' target fault abort exhausted r s t :
  DataOverlay image d d' -> StateOverlay image s t ->
  InternalExit G c d target fault abort exhausted r s ->
  InternalExit G c d' target fault abort exhausted r t.
Proof.
  intros Before [PC After] [[At [Post [vs [m [Run [Memory Out]]]]]]|[Post Branch]].
  - left. split; [exact (eq_trans (eq_sym PC) At)|]. split.
    + exact (tpost_overlay image G _ _ _ _ Before After Post).
    + exists vs,m. split; [exact Run|]. split.
      * exact (memrel_overlay image G m _ _ (proj2 (proj2 (proj2 After))) Memory).
      * exact (result_overlay image c vs _ _ After Out).
  - right. split; [exact (gpost_overlay image G _ _ _ _ Before After Post)|].
    rewrite <- PC, <- (proj1 After). exact Branch.
Qed.

(** Recover the unrestricted source heap and undo one inlining pass.
    RunRef gives no information on an out-of-fuel interpreter error.
    Both error branches that use it exclude that case. *)
Lemma exit_source G c d target fault abort exhausted restricted inlined source s :
  RunEq (layoutTable G) restricted inlined -> RunRef source inlined ->
  InternalExit G c d target fault abort exhausted restricted s ->
  InternalExit G c d target fault abort exhausted source s.
Proof.
  intros Eq Ref [[At [Post [vs [m [Run [Memory Out]]]]]]|[Post Branch]].
  - left. split; [exact At|]. split; [exact Post|].
    rewrite Run in Eq. destruct inlined as [[ws n]|e]; cbn [RunEq] in Eq; [|contradiction].
    change (vs = ws /\ HeapEq (layoutTable G) m n) in Eq.
    destruct Eq as [<- Heap]. exists vs,n.
    exact (conj Ref (conj (@heap_memrel G m n _ Heap Memory) Out)).
  - right. split; [exact Post|]. destruct Branch as [[At [e [Run Plain]]]|[[At Run]|At]].
    + left. split; [exact At|]. exists e. split; [|exact Plain].
      rewrite Run in Eq. destruct inlined as [[ws n]|err]; cbn [RunEq] in Eq; [contradiction|].
      change (e = err) in Eq. subst err.
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact At|].
      rewrite Run in Eq. destruct inlined as [[ws n]|err]; cbn [RunEq] in Eq; [contradiction|].
      change (AguaL.Aborted (regs (machine s) RBX) = err) in Eq. subst err. exact Ref.
    + right. right. exact At.
Qed.
End X64InternalExit.
Print Assumptions X64InternalExit.stop_at_exit.
Print Assumptions X64InternalExit.exit_overlay.
Print Assumptions X64InternalExit.exit_source.
