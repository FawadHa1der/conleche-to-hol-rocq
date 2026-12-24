(** One global unfold round plus beta on the same depth budget.
    The argument may be an open source program. The transparent case
    forwards its exact result and the hidden case never evaluates it. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import Universal WeakHead LabelledProgram ArrowReader ArrowMachine.
From Joint Require BottomWorld BottomRawInfer ReferenceWhnf.

Definition invoke n t:=EApp (EConst n []) (body t).

Lemma beta env ps g a x f m :
  program g x ->
  run_whnf_rounds (S m)
    (whnf_round_step (checker (S f) env ps) (S f) env ps g)
    (EApp (body (ident a)) x)=core (S f) env ps g x.
Proof.
  intro ok.
  assert (step : whnf_core_step (checker (S f) env ps) (S f) env ps false g
      (EApp (body (ident a)) x)=core (S f) env ps g x) by reflexivity.
  destruct (@core_sound env ps g (S f) x ok) as [miss|(y & hit & _ & done)].
  - rewrite miss in step |- *. apply run_whnf_rounds_decline.
    unfold whnf_round_step. now rewrite step.
  - rewrite hit in step |- *. pose proof (quiet_finish done step) as success.
    cbn [run_whnf_rounds]. now rewrite success.
Qed.

Lemma hidden env n s a ps g f x :
  find_decl n env=Some (ReferenceWhnf.stored s n a) ->
  ReferenceWhnf.opens s=false ->
  core_supported env x=true -> core_reduce_native (EApp (EConst n []) x)=Accept None ->
  whnf f env ps g (EApp (EConst n []) x)=
   if 2<=?f then Accept (EApp (EConst n []) x) else Decline OutOfFuel.
Proof.
  intros hit shut supported hook. destruct f as [|[|f]];[reflexivity| |];
    unfold whnf;cbn [core_supported];rewrite supported;[reflexivity|].
  change (run_whnf_rounds (whnf_round_limit NormalReduction)
    (whnf_round_step (checker (S f) env ps) (S f) env ps g) (EApp (EConst n []) x)=
    Accept (EApp (EConst n []) x)).
  destruct (ReferenceWhnf.two NormalReduction) as [m eq]. rewrite eq.
  pose proof (@ReferenceWhnf.call env n s a hit NormalReduction f ps g x hook) as first.
  unfold checker. cbn [run_whnf_rounds]. now rewrite first,shut.
Qed.

Lemma forward env n s a ps g f x :
  find_decl n env=Some (ReferenceWhnf.stored s n a) ->
  ReferenceWhnf.opens s=true ->
  core_supported env x=true -> program g x ->
  whnf (S f) env ps g (EApp (EConst n []) x)=whnf f env ps g x.
Proof.
  intros hit open_ supported prog.
  assert (hook : core_reduce_native (EApp (EConst n []) x)=Accept None).
  { destruct prog as (k & p & t & _ & _ & ->). destruct t;reflexivity. }
  rewrite (public_core ps f prog supported).
  unfold whnf. cbn [core_supported]. rewrite supported. destruct f as [|f];[reflexivity|].
  change (run_whnf_rounds (whnf_round_limit NormalReduction)
    (whnf_round_step (checker (S f) env ps) (S f) env ps g) (EApp (EConst n []) x)=
    core (S f) env ps g x).
  destruct (ReferenceWhnf.two NormalReduction) as [m eq]. rewrite eq.
  pose proof (@ReferenceWhnf.call env n s a hit NormalReduction f ps g x hook) as first.
  unfold checker. cbn [run_whnf_rounds]. rewrite first,open_.
  exact (@beta env ps g a x f m prog).
Qed.

Theorem public env n s a t ps g k f :
  find_decl n env=Some (ReferenceWhnf.stored s n a) ->
  slots g k -> Arrows.scoped k t ->
  whnf (S f) env ps g (invoke n t)=
    if ReferenceWhnf.opens s then whnf f env ps g (body t)
    else if 1<=?f then Accept (invoke n t) else Decline OutOfFuel.
Proof.
  intros hit sg sc. destruct (ReferenceWhnf.opens s) eqn:mode.
  - apply (@forward env n s a ps g f (body t) hit mode (BottomRawInfer.support env t)).
    exists k,BottomWorld.bottom,t. auto.
  - exact (@hidden env n s a ps g (S f) _ hit mode (BottomRawInfer.support env t)
      ltac:(destruct t;reflexivity)).
Qed.

Section Programs.
Context {env:environment} {n:name} {s:style} {a:Arrows.tree} {t:tm Arrows.tree}
  (ps:list name) {g:context} {k:nat}
  (hit:find_decl n env=Some (ReferenceWhnf.stored s n a))
  (sg:slots g k) (sc:Arrows.scoped k t).

Theorem halts :
  (exists f y, whnf f env ps g (invoke n t)=Accept y) <->
  ReferenceWhnf.opens s=false \/ wh_halts (forget t).
Proof.
  rewrite <-(@ArrowMachine.halting env ps g k _ _ t sg sc (BottomWorld.readable ps k)).
  destruct (ReferenceWhnf.opens s) eqn:mode.
  - split.
    + intros [[|f] [y yes]];[discriminate|].
      rewrite (@public env n s a t ps g k f hit sg sc),mode in yes.
      right. now exists f,y.
    + intros [bad|[f [y yes]]];[discriminate|].
      exists (S f),y. now rewrite (@public env n s a t ps g k f hit sg sc),mode.
  - split;[auto|]. intros _. exists 2,(invoke n t).
    now rewrite (@public env n s a t ps g k 1 hit sg sc),mode.
Qed.

Theorem diverges :
  (forall f, whnf f env ps g (invoke n t)=Decline OutOfFuel) <->
  ReferenceWhnf.opens s=true /\ ~wh_halts (forget t).
Proof.
  rewrite (@ArrowMachine.runs_out env ps g k _ _ t sg sc (BottomWorld.readable ps k)).
  split.
  - intro all. destruct (ReferenceWhnf.opens s) eqn:mode.
    + split;[reflexivity|]. intro f. specialize (all (S f)).
      now rewrite (@public env n s a t ps g k f hit sg sc),mode in all.
    + specialize (all 2). rewrite (@public env n s a t ps g k 1 hit sg sc),mode in all.
      discriminate.
  - intros [mode none] [|f];[reflexivity|].
    rewrite (@public env n s a t ps g k f hit sg sc),mode. apply none.
Qed.

Theorem inline f : ReferenceWhnf.opens s=true ->
  whnf f env ps g (invoke n t) = whnf f env ps g (body (Arrows.app (ident a) t)).
Proof.
  intro mode. destruct f as [|f];[reflexivity|].
  rewrite (@public env n s a t ps g k f hit sg sc),mode.
  assert (ok : program g (body t)) by (exists k,BottomWorld.bottom,t;auto).
  assert (both : program g (body (Arrows.app (ident a) t))).
  { exists k,BottomWorld.bottom,(Arrows.app (ident a) t).
    split;[assumption|]. split;[split;[cbn [ident Arrows.scoped];lia|exact sc]|reflexivity]. }
  rewrite (public_core ps f ok (BottomRawInfer.support env t)),
    (public_core ps (S f) both (BottomRawInfer.support env _)).
  destruct f;reflexivity.
Qed.
End Programs.

Print Assumptions beta.
Print Assumptions hidden.
Print Assumptions forward.
Print Assumptions public.
Print Assumptions halts.
Print Assumptions diverges.
Print Assumptions inline.
