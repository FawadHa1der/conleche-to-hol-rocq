(** Programs as trailing arguments through generated iota. The major
    premise is a constructor reached through a separate beta computation.
    Every evaluation of a major shares depth with the branch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine Singleton ExecutableIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import IotaRun.

Section Execution.
Variable (env:environment) (ps:list name) (g:Syntax.context).
Let ds := installed env.

Fixpoint cost ns (r:nat) :=
  match ns with [] => r | n::rest => 3 + Nat.max n (cost rest r) end.

Lemma core_cost ns e y r :
  (forall f, core f ds ps g e = if r <=? f then Accept y else Decline OutOfFuel) ->
  forall f, core f ds ps g (stack ns e) =
    if cost ns r <=? f then Accept y else Decline OutOfFuel.
Proof.
  intro base. induction ns as [|n ns ih];intro f; [apply base|].
  cbn [stack cost]. unfold layer. destruct f as [|[|[|f]]]; try solve [apply short;lia].
  unfold ds in *. rewrite core_frame,ih. cbn [Nat.add Nat.leb].
  destruct (Nat.leb_spec n f), (Nat.leb_spec (cost ns r) f),
    (Nat.leb_spec (Nat.max n (cost ns r)) f);try lia;reflexivity.
Qed.

Lemma stack_core ns e : forall fuel,
  core fuel ds ps g (stack ns e) =
  if cost ns 0 <=? fuel then core (fuel - 3*length ns) ds ps g e else Decline OutOfFuel.
Proof.
  induction ns as [|n ns ih];intro f.
  - cbn [stack cost length]. now rewrite Nat.sub_0_r.
  - cbn [stack cost length]. unfold layer. destruct f as [|[|[|f]]];try solve [apply short;lia].
    unfold ds in *. rewrite core_frame,ih. replace (3*S (length ns)) with (S (S (S (3*length ns)))) by lia.
    cbn [Nat.add Nat.leb Nat.sub].
    destruct (Nat.leb_spec n f), (Nat.leb_spec (cost ns 0) f),
      (Nat.leb_spec (Nat.max n (cost ns 0)) f);try lia;reflexivity.
Qed.
End Execution.

Lemma supported ds ns e : core_supported ds (stack ns e) = core_supported ds e.
Proof.
  induction ns as [|n ns ih]; [reflexivity|].
  assert (ok : core_supported ds (delay n) = true).
  { induction n;[reflexivity|exact IHn]. }
  change ((true && core_supported ds (delay n)) && core_supported ds (stack ns e) =
    core_supported ds e). now rewrite ok,ih.
Qed.

Theorem public_stack env ps g ns e f : program g e ->
  core_supported (installed env) e = true ->
  whnf f (installed env) ps g (stack ns e) =
    if cost ns 0 <=? f then whnf (f - 3*length ns) (installed env) ps g e
    else Decline OutOfFuel.
Proof.
  intros code ok. rewrite (public_core ps _ code ok).
  rewrite <- stack_core. destruct f as [|f];[reflexivity|].
  unfold whnf. rewrite supported,ok.
  set (ds := installed env).
  change (whnf_loop (whnf_round_limit NormalReduction)
    (checker f ds ps) f ds ps g (stack ns e) = core (S f) ds ps g (stack ns e)).
  pose proof (stack_core env ps g ns e (S f)) as h. fold ds in h.
  assert (endpt : core (S f) ds ps g (stack ns e) = Decline OutOfFuel \/
    exists y, core (S f) ds ps g (stack ns e) = Accept y /\ quiet y).
  { rewrite h. destruct (_ <=? _); [|now left].
    destruct (@core_sound ds ps g (S f - 3*length ns) e code) as [a|(x & a & _ & b)].
    - now left.
    - right. exists x. auto. }
  destruct endpt as [a|(x & a & q)];rewrite a;rewrite expand_core in a.
  - unfold whnf_loop. apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite a.
  - exact (first_round (quiet_finish q a)).
Qed.

Print Assumptions core_cost.
Print Assumptions stack_core.
Print Assumptions supported.
Print Assumptions public_stack.
