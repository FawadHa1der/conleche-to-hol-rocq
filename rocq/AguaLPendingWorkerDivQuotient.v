(** The quotient stores run backwards from base + n. On entry to an
    outer iteration the descending pointer plus the ascending counter
    is the end of the quotient. This prevents unsigned subtraction
    wrapping at the final store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaSlots
  AguaLPendingWorkerLimbFill AguaLPendingWorkerPoolPrefix AguaLPendingWorkerDivWindow
  AguaCheckerSourceProgram AguaCheckerSourcePart033 AguaLPendingPoolDivLoops.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaSlots
  AguaLPendingWorkerLimbFill AguaLPendingWorkerDivWindow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerDivQuotient.
Local Notation P := AguaCheckerSourceProgram.

Definition dec i := Assign i (Binary BSub (Var i) (Const (W 1))).
Definition publish :=
  Seq (St64T 0 (Var 14) (Binary BAdd (Var 15) (Binary BSub (Var 13) (Var 4))) (Var 9))
    (inc 7).
Definition round load bit digit :=
  Seq (dec 12) (Seq (dec 13) (Seq (Assign 8 load) (Seq (Assign 9 (Const (W 0)))
    (Seq (Assign 10 (Const (W 64))) (Seq (bits bit digit) publish))))).
Lemma layout : exists load bit digit,
  AguaLPendingPoolDivLoops.outer = cycle 7 1 (round load bit digit).
Proof.
  unfold AguaLPendingPoolDivLoops.outer.
  cbn [AguaLPendingPoolDivLoops.atSeq body AguaCheckerSourceFn1065].
  unfold cycle,round,dec,bits,bitBody,publish,inc. do 3 eexists. reflexivity.
Qed.

Definition Cursor base n p s := Registers base n p s /\
  U (locals s 7) <= U n /\ U (locals s 13) + U (locals s 7) = U base + U n.
Definition Decreased base n p s := Registers base n p s /\
  U (locals s 7) < U n /\ U (locals s 13) + U (locals s 7) + 1 = U base + U n.
Local Opaque AguaCheckerSourceProgram exec invoke W U add sub set64 bound.

Lemma stored base n p k s sig t :
  Fits base n p -> Decreased base n p s ->
  step P (exec P k) publish s = Ok (sig,t) ->
  sig = Normal /\ Cursor base n p t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros [Hot Space] [Regs [Test At]] Run.
  pose proof (U_range base). pose proof (U_range (locals s 7)).
  pose proof (U_range (locals s 13)). pose proof (U_range n). pose proof (U_range p).
  pose proof (pool_index_bound base).
  assert (Diff : U (sub (locals s 13) base) = U (locals s 13) - U base).
  { rewrite sub_unsigned. apply Z.mod_small. lia. }
  assert (Fits : U (poolIndex base) + U (sub (locals s 13) base) < 1099511627776) by lia.
  assert (Next : U (add (locals s 7) (W 1)) = U (locals s 7) + 1) by (apply next;lia).
  pose proof Regs as [Tier [Index [Start _]]].
  cbn [publish inc step evalE bind] in Run. rewrite Tier,Index,Start in Run.
  lazymatch type of Run with context [bound ?i ?xs] => destruct (bound i xs) eqn:Room end;
    cbn [step evalE bind] in Run; [|discriminate].
  injection Run as Done End. subst sig t.
  split;[reflexivity|]. split.
  - split; [exact Regs|].
    change (U (add (locals s 7) (W 1)) <= U n /\
      U (locals s 13) + U (add (locals s 7) (W 1)) = U base + U n). lia.
  - exact (proj1 (observed (heap s) base (sub (locals s 13) base) (locals s 9) Hot Fits Room)).
Qed.

Local Opaque bits publish.
Local Ltac reduce_body H := cbn [step evalE bind] in H.
Lemma each base n p load bit digit k s sig t :
  Fits base n p -> Cursor base n p s -> U (locals s 7) < U (locals s 1) ->
  step P (exec P k) (round load bit digit) s = Ok (sig,t) ->
  sig = Normal /\ Cursor base n p t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Space [Regs [_ At]] Guard Run.
  pose proof Regs as (_ & _ & _ & Width & _). rewrite Width in Guard.
  assert (Down : U (sub (locals s 13) (W 1)) = U (locals s 13) - 1).
  { rewrite sub_unsigned,one_unsigned. apply Z.mod_small.
    pose proof (U_range base). pose proof (U_range (locals s 13)). lia. }
  unfold round,dec in Run. reduce_body Run.
  lazymatch type of Run with context [evalE load ?u] => destruct (evalE load u) as [x|err] end;
    reduce_body Run; [|discriminate].
  destruct (bind_ok Run) as [[out w] [Loop Last]]. rewrite <- exec_unroll in Loop.
  lazymatch type of Loop with
  | exec _ _ _ ?u = _ =>
    destruct (inner base n p bit digit (Datatypes.S k) u out w Space Regs Loop)
      as (N & After & I & J & Agree)
  end.
  subst out.
  change (locals w 7 = locals s 7) in I.
  change (locals w 13 = sub (locals s 13) (W 1)) in J.
  assert (Ready : Decreased base n p w).
  { split;[exact After|]. rewrite I,J. lia. }
  destruct (stored _ _ _ _ _ _ _ Space Ready Last) as [Signal [Final Cell]].
  exact (conj Signal (conj Final (pool_prefix_transitive _ _ _ _ Agree Cell))).
Qed.

Theorem outer base n p k s sig t :
  Fits base n p -> Cursor base n p s ->
  step P (exec P k) AguaLPendingPoolDivLoops.outer s = Ok (sig,t) ->
  sig = Normal /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Space Start Run. destruct layout as (load & bit & digit & Layout).
  rewrite Layout,<- exec_unroll in Run.
  destruct (scan base 7 1 (round load bit digit) (Cursor base n p)
    (fun k s sig t => each base n p load bit digit k s sig t Space)
    _ _ _ _ Start Run) as (Done & _ & _ & Agree).
  exact (conj Done Agree).
Qed.
End AguaLPendingWorkerDivQuotient.
