(** The alpha shortcut shares its fixed budget between children.
    Each comparison entered after a miss gets a fresh budget. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase GateMinors.
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

Fixpoint nodes t :=
  match t with leaf => 25 | fork a b => S (nodes a + nodes b) end.

Fixpoint extra t :=
  match t with
  | leaf => 0
  | fork a b => if nodes (fork a b) <=? 256 then 0 else S (Nat.max (extra a) (extra b))
  end.

Definition front_cost t := Nat.max (5+spine t) (2+extra (fork t t)).

Lemma size t d n :
  core_alpha n (at_tag t d) (at_tag t d) = (nodes t <=? n, n - nodes t).
Proof.
  revert n. induction t as [|a ih b jh];intro n.
  - destruct d; do 25 (destruct n as [|n];[reflexivity|]); cbn [nodes Nat.sub]. now rewrite Nat.sub_0_r. now rewrite Nat.sub_0_r.
  - destruct n as [|n];[reflexivity|].
    assert (h : forall t x p, ty t (fun _ => x) p = fixed t x).
    { intros t x. induction t as [|u hu v hv];intro p;[reflexivity|].
      unfold fixed at 1. cbn [ty]. rewrite hu,hv,(hu 0),(hv 1). reflexivity. }
    unfold at_tag, fixed at 1 2. cbn [ty core_alpha]. rewrite !h. fold (at_tag a d) (at_tag b d).
    rewrite ih. destruct (Nat.leb_spec (nodes a) n).
    + rewrite jh. cbn [nodes Nat.sub Nat.leb].
      destruct (Nat.leb_spec (nodes b) (n-nodes a)), (Nat.leb_spec (nodes a+nodes b) n);try lia;f_equal;lia.
    + cbn [nodes Nat.sub Nat.leb]. destruct (Nat.leb_spec (nodes a+nodes b) n);try lia. f_equal;lia.
Qed.

Print Assumptions size.
