(** Preservation of actual public results at each fuel, including
    timeout. An initial checked call establishes the names exist.
    The argument may subsequently be replaced by any local program.
    The conclusion below does not require that program to type check. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView PrefixMatchAlias SeedTower ComposeData.
From Joint Require PolicyCore BottomRawInfer ComposeImage.
From Front Require Import HeadScan HeadDecide.
From Front Require HeadDecision HeadResult HeadExact.
From Bridge Require Import Observe.
From Bridge Require Release Admitted Chronology Fast.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma expose env other w ds ps qs g x :
  decide env w=Some (ds,[]) -> decide other w=Some (ds,[]) ->
  program g x -> core_supported env x=true -> core_supported other x=true ->
  forall fuel,whnf fuel env ps g (wrap w x)=whnf fuel other qs g (wrap w x).
Proof.
  intros one two pg left right [|f];[reflexivity|].
  rewrite (@Release.public env w ds ps g x one pg left f),
    (@Release.public other w ds qs g x two pg right f).
  unfold ComposeImage.answer. destruct (_ && _);[|reflexivity].
  exact (@PolicyCore.stable NormalReduction env ps other qs g _ x pg).
Qed.

Lemma preserve env other w ds r ps qs g x :
  decide env w=Some (ds,r) -> decide other w=Some (ds,r) ->
  HeadResult.stop other r=HeadResult.stop env r ->
  classify env w<>None ->
  program g x -> core_supported env x=true -> core_supported other x=true ->
  forall fuel,whnf fuel env ps g (wrap w x)=whnf fuel other qs g (wrap w x).
Proof.
  intros one two same c pg left right.
  destruct r as [|n t];[exact (@expose env other w ds ps qs g x one two pg left right)|].
  pose proof (Release.local_safe pg) as guard.
  pose proof (proj1 (proj1 (@HeadDecision.finite_iff _ _ _ _) one)) as u.
  pose proof (proj1 (proj1 (@HeadDecision.finite_iff _ _ _ _) two)) as v.
  intro fuel. destruct (HeadResult.stop env (n::t)) as [z|] eqn:endp.
  - rewrite (@HeadResult.public env w ds _ z u endp fuel ps g x guard left).
    symmetry. exact (@HeadResult.public other w ds _ z v same fuel qs g x guard right).
  - assert (over:normal_whnf_rounds<=length ds).
    { unfold classify in c. rewrite one in c. unfold inspect in c.
      destruct (Nat.ltb_spec (length ds) normal_whnf_rounds);[|assumption].
      cbn [HeadResult.stop] in endp. destruct (read env n) as [[| |b]|];congruence. }
    rewrite (@HeadResult.timeout env w ds _ u over fuel ps g x guard left).
    symmetry. exact (@HeadResult.timeout other w ds _ v over fuel qs g x guard right).
Qed.

Theorem checked f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt -> Fast.run env w<>None ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx t,program ctx (body t) ->
    whnf fuel env us ctx (wrap w (body t))=whnf fuel out vs ctx (wrap w (body t)).
Proof.
  intros batch call ready h more out extension fuel us vs ctx t pg.
  destruct (@Admitted.checked_call f rs env w k ps g x ty batch call)
    as (ds & r & route & _ & _ & later).
  destruct (later h more out extension) as [next same].
  rewrite (@Fast.exact env w (@Chronology.chronological f rs env batch)) in ready.
  exact (@preserve env out w ds r us vs ctx _ route next same ready pg
    (BottomRawInfer.support env t) (BottomRawInfer.support out t) fuel).
Qed.

Print Assumptions expose.
Print Assumptions preserve.
Print Assumptions checked.
