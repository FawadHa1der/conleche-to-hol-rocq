(** The two physical pool lengths are invariant along every prefix.
    Obtain the bound at the exact reached copy input from the original
    frontend resources, even when the scratch flag or cursor has changed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBcePostContract
  AguaLBcePost AguaLArenaPool AguaLPendingLqPath AguaLInstallFoldOrdered
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLPendingLqPath AguaLInstallFoldOrdered.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteSize.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram invoke exec W U.

Lemma call k name args s vs t :
  invoke P (exec P k) name args s = Ok (vs,t) -> PoolSmall (heap s) -> PoolSmall (heap t).
Proof.
  intros Run Good.
  pose proof (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _ (@fsound_exec P k) Run))) as Sizes.
  unfold PoolSmall. rewrite !Sizes. exact Good.
Qed.

Lemma normal k c s t :
  step P (exec P k) c s = Ok (Normal,t) -> PoolSmall (heap s) -> PoolSmall (heap t).
Proof.
  intros Run Good.
  pose proof (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty Normal t
    Run (holds_empty s)))) as Sizes.
  unfold PoolSmall. rewrite !Sizes. exact Good.
Qed.

Theorem reached root fuel actual initial owner k c s :
  Reach root fuel actual initial owner k c s -> PoolSmall initial -> PoolSmall (heap s).
Proof.
  intros Path BeginSmall.
  induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact BeginSmall.
  - exact IH.
  - exact (normal _ _ _ _ Prefix IH).
  - exact IH.
  - exact IH.
  - exact (normal _ _ _ _ Body IH).
  - exact IH.
Qed.

Theorem ordered name lo hi acc initial v m :
  Ordered P name lo hi acc initial v m -> PoolSmall initial -> PoolSmall m.
Proof.
  intro Prefix. induction Prefix as
    [index accumulator m|index limit accumulator m fuel start returned middle result final
      Less Start Run Tail IH].
  - exact (fun Good => Good).
  - intro Good. apply IH. apply (call _ _ _ _ _ _ Run). rewrite Start. exact Good.
Qed.
End AguaLPendingPromoteSize.
