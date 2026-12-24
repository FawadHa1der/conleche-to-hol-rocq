(** Positive and negative controls for the combined rules. The
    first path demands both transparent unfolding and iota in majors.
    The second family reaches a neutral variable under a delayed major. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader PrefixMatch
  PrefixMatchBridge PrefixMatchStream NestedCore NestedPlan NestedStream
  WrappedRunPattern WrappedRunStuck WrappedRunPlan.
From Joint Require NestedExample.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem computed :
  exists E, rebuild NestedExample.ds = Some E /\ SingletonBridge.sound E /\
    forall n, exists X,
      read [] 1 (NestedExample.term n) = Some X /\
      whnf (S (NestedExample.depth n)) NestedExample.ds [] NestedExample.g
        (NestedExample.term n) = Accept (EBVar 0) /\
      VWHRedS E 0 (rules E) NestedExample.G X (VBVar 0) /\
      VWHNF E 0 (rules E) NestedExample.G (VBVar 0) /\
      VIsDefEq E 0 NestedExample.G X (VBVar 0) (VSort VLZero).
Proof.
  destruct (NestedStream.install NestedExample.ready)
    as (_ & _ & form & tr & E & _ & cert & r & _ & good & _).
  exists E. split; [exact r|]. split;[exact good|]. intro n.
  destruct (NestedExample.source n form cert) as [X [rx ty]].
  pose proof (NestedExample.whole n) as plan.
  destruct (@route _ _ _ form cert 0 NestedExample.G [] 1 _ _ _ _ plan _ rx)
    as [Y [ry path]].
  change (Some (VBVar 0) = Some Y) in ry. injection ry as <-.
  assert (hit : entries NestedExample.ds Direct) by (split;reflexivity).
  exists X. split;[exact rx|]. split.
  - rewrite (NestedPlan.public form hit plan rx).
    unfold need. cbn [here later turns]. rewrite Nat.max_0_r,Nat.leb_refl. reflexivity.
  - split;[exact path|]. split; [apply VWHNF_bvar|].
    exact (typed form cert hit (NestedExample.ctx E) path ty).
Qed.

Theorem delayed :
  exists E, rebuild ds = Some E /\
    forall n, whnf (2+n) ds [] g (code n) = Accept (code n) /\
      read [] 1 (code n) = Some (term n) /\
      VHasType E 0 ctx (term n) IndexedDecl.prop /\
      (VWHNF E 0 (rules E) ctx (term n) <-> n = 0).
Proof.
  destruct (@PrefixMatchBridge.admitted (single Direct) 2 [] [] venv_empty
    [recAt Direct true] ds start eq_refl) as (E & cert & _ & eqs & rb & _ & _).
  assert (opaque : forall n, ~ named_body E n).
  { intros n (w & T & b & _ & _ & df).
    apply eqs in df. destruct df as [[bad|[]]|bad];[discriminate|contradiction]. }
  destruct (TypedIotaBridge.recorded (block_ok (single Direct) nil_ok) cert (block_entries Direct))
    as [base [lookup _]].
  exists E. split;[exact rb|]. intro n.
  split;[rewrite threshold;unfold timed;cbn [Nat.add];now rewrite Nat.leb_refl|].
  split;[apply readable|]. split;[exact (WrappedRunStuck.typed base lookup n)|].
  destruct n as [|n].
  - split;[reflexivity|]. intro. apply criterion.
    cbn [term head partial W quiet].
    repeat split;try (intros;discriminate);try apply opaque.
  - split;[|discriminate]. intro nf. exfalso.
    apply criterion in nf. destruct nf as [_ [_ maj]].
    destruct (maj [VLSucc VLZero] M m StratChain.strat_bottom eq_refl)
      as [[_ [plain _]] _].
    exact (plain _ _ eq_refl).
Qed.

Print Assumptions computed.
Print Assumptions delayed.
