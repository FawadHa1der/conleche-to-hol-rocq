(** Extension and dictionary invariance at every fuel. Only local
    arguments enjoy unconditional evaluator stability. For bare
    constants the failure offset, when present, is enough. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable
  ArrowMachine ComposeImage AutoPriorScore.
From Joint Require PickRead PickRun PickHook PolicyCore AutoPrior AutoPriorEnd.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Section Shared.
Variables (ns ms:list name) (a b:Arrows.tree) (env other:environment)
  (gs hs:graph) (w v:word).
Hypotheses (preserve:forall n d,find_decl n env=Some d -> find_decl n other=Some d)
  (left:PickRead.accept ns a env=Some gs) (right:PickRead.accept ms b other=Some hs)
  (low:below (length gs) w) (high:below (length hs) v)
  (same:map (at_name ns) w=map (at_name ms) v).

Theorem local mode ps qs g x f : program g x ->
  whnf_method (checker_mode mode f env ps) g (calls ns w x)=
  whnf_method (checker_mode mode f other qs) g (calls ms v x).
Proof.
  intro pg. destruct f as [|f];[reflexivity|].
  pose proof (proj1 (invariant preserve left right low high same)) as cost.
  rewrite (@PickRun.method ns a env gs left mode ps g w x f low pg),
    (@PickRun.method ms b other hs right mode qs g v x f high pg),cost.
  unfold answer. destruct ((_<=?_) && (_<?_));[|reflexivity].
  exact (@PolicyCore.stable NormalReduction env ps other qs g _ x pg).
Qed.

Theorem blocked mode ps qs g arg ls f k : stop ns gs w=Some k ->
  whnf_method (checker_mode mode f env ps) g (calls ns w (EConst arg ls))=
  whnf_method (checker_mode mode f other qs) g (calls ms v (EConst arg ls)).
Proof.
  intro alarm. destruct f as [|f];[reflexivity|].
  pose proof (proj2 (invariant preserve left right low high same)) as equal.
  rewrite alarm in equal. rewrite (@PickHook.failure ns mode env ps g a f arg ls gs w k left low alarm),
    (@PickHook.failure ms mode other qs g b f arg ls hs v k right high (eq_sym equal)).
  reflexivity.
Qed.
End Shared.

(** Even an old slice unrelated to the newly selected dependencies
    keeps its exact outcomes on local arguments. *)
Theorem append f env rs prior a out ns b gs :
  AutoPrior.auto f env rs=Some (prior,a,out) -> PickRead.accept ns b env=Some gs ->
  PickRead.accept ns b out=Some gs /\
  forall mode ps qs g w x fuel,below (length gs) w -> program g x ->
    whnf_method (checker_mode mode fuel env ps) g (calls ns w x)=
    whnf_method (checker_mode mode fuel out qs) g (calls ns w x).
Proof.
  intros fresh old. destruct (AutoPriorEnd.raw fresh) as [_ [preserves _]].
  assert (same:PickRead.accept ns b out=Some gs).
  { rewrite PickRead.slice. apply PickRead.slice in old as (nd & len & ok & seen).
    split;[assumption|]. split;[assumption|]. split;[assumption|].
    clear -preserves seen. induction gs as [|w xs ih];[exact I|].
    destruct seen as [earlier hit]. split;[now apply ih|now apply preserves]. }
  split;[assumption|]. intros mode ps qs g w x fuel bound pg.
  exact (local preserves old same bound bound eq_refl mode ps qs fuel pg).
Qed.

Definition id_row n := node [n] (leaf 0) 0 [].
Definition plain := index 41.
Definition new := index 3.
Definition base := [id_row plain].
Definition ext := id_row new::base.
Definition test := call [plain] 0 (EConst new []).

(** Appending an identity changes the behavior of a bare tail not
    previously present. There is no native failure in this example. *)
Example changed :
  AutoPrior.auto 2 base [request [new] (leaf 0) 0 []]=Some ([],leaf 0,ext) /\
  PickRead.accept [plain] (leaf 0) base=Some [[]] /\
  stop [plain] [[]] [0]=None /\
  whnf_method (checker_mode NormalReduction 8 base []) empty_context test=Reject UnknownConstant /\
  whnf_method (checker_mode NormalReduction 8 ext []) empty_context test=
    Accept (value [new] (leaf 0) []).
Proof. vm_compute. repeat split. Qed.

Print Assumptions local.
Print Assumptions blocked.
Print Assumptions append.
Print Assumptions changed.
