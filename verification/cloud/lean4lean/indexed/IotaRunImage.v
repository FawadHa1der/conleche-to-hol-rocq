(** A trailing program can be open. An arbitrary list of delays on
    the major premises has no effect on which results are reachable. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence Inductive.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine Singleton Prefix ExecutableIota IotaRun IotaRunCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Program.
Variable (env:environment) (ps:list name) (g:Syntax.context) (ns:list nat).
Let ds := installed env.

Theorem output e y : program g e -> core_supported ds e = true ->
  ((exists f, whnf f ds ps g (stack ns e) = Accept y) <->
    exists f, whnf f ds ps g e = Accept y).
Proof.
  intros code ok. unfold ds in *.
  split.
  - intros [f h]. rewrite public_stack in h by assumption.
    destruct (_ <=? _);[now exists (f-3*length ns)|discriminate].
  - intro h.
    destruct (proj1 (public_result ps y code ok) h) as [r nf].
    destruct (count_path r) as [n path].
    exists (cost ns 0 + 3*length ns + n + 2).
    rewrite public_stack by assumption.
    destruct (Nat.leb_spec (cost ns 0) (cost ns 0 + 3*length ns + n + 2)); [|lia].
    rewrite (public_core ps _ code ok). eapply core_complete; [exact code|exact path|exact nf|lia].
Qed.

Theorem stack_image k p q t y :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists f, whnf f ds ps g (stack ns (emit p t)) = Accept y) <->
    exists u, VRTClosure labelled_wh t u /\ y = emit p u /\
      forall v, ~wh_step (forget u) v).
Proof.
  intros loc sc rd. assert (code : program g (emit p t)) by (exists k,p,t;auto).
  rewrite (output y code (read_supported (emit_read rd sc) ds)).
  exact (result_image ds y loc sc rd).
Qed.

Theorem stack_halting k p q t :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists f y, whnf f ds ps g (stack ns (emit p t)) = Accept y) <-> wh_halts (forget t)).
Proof.
  intros loc sc rd. assert (code : program g (emit p t)) by (exists k,p,t;auto).
  rewrite <- (halting ds loc sc rd).
  split;intros [f [y h]].
  - destruct (proj1 (output y code (read_supported (emit_read rd sc) ds)) (ex_intro _ f h)) as [x a]. now exists x,y.
  - destruct (proj2 (output y code (read_supported (emit_read rd sc) ds)) (ex_intro _ f h)) as [x a]. now exists x,y.
Qed.

Theorem stack_projection k p q t E U pat G y :
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists f z, whnf f ds ps g (stack ns (emit p t)) = Accept z /\
      read ps k z = Some y) <->
   VWHRedS E U pat G (labelled q t) y /\ VWHNF E U pat G y).
Proof.
  intros loc sc rd. assert (code : program g (emit p t)) by (exists k,p,t;auto).
  rewrite <- (project_result ds _ _ _ _ y loc sc rd).
  split;intros [f [z [h r]]].
  - destruct (proj1 (output z code (read_supported (emit_read rd sc) ds))
      (ex_intro _ f h)) as [f' ok]. exists f',z;auto.
  - destruct (proj2 (output z code (read_supported (emit_read rd sc) ds))
      (ex_intro _ f h)) as [f' ok]. exists f',z;auto.
Qed.

Theorem point_cost f :
  whnf f ds ps g (stack ns point) =
    if cost ns 1 <=? f then Accept point else Decline OutOfFuel.
Proof.
  assert (code : program g point).
  { exists 0,(fun _ => bottom),(lam (leaf 0) (var 0)).
    split;[intros i p;lia|]. split; [exact (le_n 1)|reflexivity]. }
  assert (ok : core_supported ds point = true) by reflexivity.
  unfold ds in *. rewrite public_stack by assumption.
  rewrite (public_core ps _ code ok),<-stack_core.
  apply core_cost. intros [|k];reflexivity.
Qed.
End Program.

Theorem admitted fuel env recs out ps g ns k p q t :
  admit_inductive fuel env [family Direct] [constructor_at Direct] recs = Accept out ->
  slots g k -> Arrows.scoped k t -> reads ps k p q ->
  ((exists f y, whnf f out ps g (stack ns (emit p t)) = Accept y) <-> wh_halts (forget t)).
Proof.
  intros ok sg sc rd. apply Prefix.transport in ok as [_ [_ ->]].
  exact (stack_halting env ns sg sc rd).
Qed.

(** Depth consumed while computing the major is recovered before
    evaluating the branch. Permuting two delays changes their cost. *)
Example order_matters :
  cost [4;0] 1 = 7 /\ cost [0;4] 1 = 10 /\
  whnf 7 (block Direct) [] empty_context (stack [4;0] point) = Accept point /\
  whnf 7 (block Direct) [] empty_context (stack [0;4] point) = Decline OutOfFuel /\
  whnf 10 (block Direct) [] empty_context (stack [0;4] point) = Accept point.
Proof.
  change (block Direct) with (installed []).
  rewrite !point_cost. repeat split.
Qed.

Example typed_runs :
  attempt 2 Direct true = Accept (block Direct) /\
  check_defeq 12 (block Direct) [] empty_context (stack [4;0] point) point = Accept tt /\
  check_defeq 12 (block Direct) [] empty_context (stack [0;4] point) point = Accept tt.
Proof. vm_compute; repeat split. Qed.

Definition wrong := frame truth (delay 0) point.
Example rejected :
  whnf 4 (block Direct) [] empty_context wrong = Accept point /\
  defeq 10 (block Direct) [] empty_context wrong point = Accept true /\
  infer 10 (block Direct) [] empty_context wrong = Reject TypeMismatch /\
  check_defeq 10 (block Direct) [] empty_context wrong point = Reject TypeMismatch.
Proof. vm_compute; repeat split. Qed.

Print Assumptions output.
Print Assumptions stack_image.
Print Assumptions stack_halting.
Print Assumptions stack_projection.
Print Assumptions point_cost.
Print Assumptions admitted.
Print Assumptions order_matters.
Print Assumptions typed_runs.
Print Assumptions rejected.
