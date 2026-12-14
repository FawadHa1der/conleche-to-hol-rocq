(** Two programs can share exact execution on a closed set of functions
    even when the rest of their declarations differ. Loops and calls
    decrease the same interpreter fuel. No termination hypothesis. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import AguaL.
Import AguaL.
Unset Implicit Arguments.
Module AguaLCommonCalls.

Fixpoint CallsIn (allowed : string -> Prop) c : Prop :=
  match c with
  | Seq a b | Ite _ a b => CallsIn allowed a /\ CallsIn allowed b
  | While _ a => CallsIn allowed a
  | Call _ name _ => allowed name
  | _ => True
  end.

Definition CommonCalls p q (allowed : string -> Prop) :=
  forall name, allowed name ->
    lookup p name = lookup q name /\
    forall fd, lookup q name = Some fd -> CallsIn allowed (body fd).

Section Common.
Variables (p q : program) (allowed : string -> Prop).
Hypothesis Common : CommonCalls p q allowed.

Lemma common_invoke k :
  (forall c s, CallsIn allowed c -> exec p k c s = exec q k c s) ->
  forall name args s, allowed name ->
    invoke p (exec p k) name args s = invoke q (exec q k) name args s.
Proof.
  intros Exec name args s Member.
  destruct (Common name Member) as [Same Closed]. unfold invoke.
  rewrite Same. destruct (lookup q name) as [fd|] eqn:Found; [|reflexivity].
  rewrite (Exec (body fd) _ (Closed fd eq_refl)). reflexivity.
Qed.

Theorem common_exec k : forall c s, CallsIn allowed c ->
  exec p k c s = exec q k c s.
Proof.
  induction k as [|k Rec].
  - intros. reflexivity.
  - intros c s Closed. rewrite !exec_unroll. revert s Closed.
    induction c as
      [|x e|a i e|a i e|a Left b Right|test a Yes b No|test a Loop|
       |values|dest name args|e|g e|a t i e|d di src si n|d di src si n|
       x src i e classes|a t i e]; intros s Closed;
      try reflexivity.
    + destruct Closed as [A B]. cbn [step].
      rewrite (Left s A). destruct (step q (exec q k) a s) as [[r t]|err]; [|reflexivity].
      destruct r; [exact (Right t B)|reflexivity|reflexivity].
    + destruct Closed as [A B]. cbn [step].
      destruct (evalC test s) as [[]|err]; [exact (Yes s A)|exact (No s B)|reflexivity].
    + cbn [step]. destruct (evalC test s) as [[]|err]; [|reflexivity|reflexivity].
      cbn [bind]. rewrite (Loop s Closed).
      destruct (step q (exec q k) a s) as [[r t]|err]; [|reflexivity].
      destruct r; [exact (Rec (While test a) t Closed)|reflexivity|reflexivity].
    + cbn [step]. destruct (evalArgs args s) as [vs|err]; [|reflexivity].
      cbn [bind]. rewrite (common_invoke k Rec name vs s Closed). reflexivity.
Qed.

Theorem invoke_common k name args s : allowed name ->
  invoke p (exec p k) name args s = invoke q (exec q k) name args s.
Proof. exact (common_invoke k (common_exec k) name args s). Qed.

Theorem run_common k name args m : allowed name ->
  run p k name args m = run q k name args m.
Proof.
  intro Member. unfold run. now rewrite (invoke_common k name args _ Member).
Qed.
End Common.

End AguaLCommonCalls.
Print Assumptions AguaLCommonCalls.invoke_common.
Print Assumptions AguaLCommonCalls.run_common.
