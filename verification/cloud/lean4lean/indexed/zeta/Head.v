(** Use the virtual body for the first beta round only. All later
    lookups, including the continuation's, use the real table. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy.
From Front Require Import HeadScan HeadStep.
From Bridge Require Bare.
From Depth Require Budget.
From Live Require Metadata.
From Peel Require Strip Lookup Relay.
From Zeta Require Import Sweep.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma actual k env n i ty hint j b a y :
  find_decl n (table k env)=Some (row i ty hint (Some (ELam j b a y))) ->
  exists z,find_decl n env=Some (row i ty hint (Some (ELam j b a z))) /\ y=reduce k z.
Proof.
  rewrite lookup. destruct (find_decl n env) as [[u [|p ps] t [v|] r h]|];try discriminate.
  destruct v,r;try discriminate. cbn [option_map convert row].
  intros [= -> -> -> -> -> <- ->]. eexists. split;reflexivity.
Qed.

Lemma available k env n h y : Strip.binds (table k env) n h y -> Relay.ordinary env n.
Proof.
  intros (i & ty & hint & j & b & a & hit).
  destruct (@actual k env n i ty hint j b a _ hit) as (z & found & _).
  left. exists i,ty,hint,(Some (ELam j b a z)). exact found.
Qed.

Lemma hold k env n i ty hint :
  find_decl n (table k env)=Some (row i ty hint None) ->
  find_decl n env=Some (row i ty hint None).
Proof.
  rewrite lookup. destruct (find_decl n env) as [[u [|p ps] t [v|] r h]|];try discriminate.
  - destruct v,r;discriminate.
  - exact (fun e=>e).
Qed.

Lemma miss k env n : find_decl n (table k env)=None -> find_decl n env=None.
Proof. rewrite lookup. now destruct (find_decl n env). Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma enter_body k n i ty hint j b a y m f t :
  find_decl n (table k env)=Some (row i ty hint (Some (ELam j b a y))) ->
  run (S m) f (call n t)=
  if enter false f then
    if Bare.hook n t then Decline UnsupportedExpression
    else run m f (EApp (ELam j b a y) t)
  else Decline OutOfFuel.
Proof.
  intro hit. destruct (@actual k env n i ty hint j b a y hit) as (z & found & ->).
  change (call n t) with (start false (call n t)). cbn [run_whnf_rounds].
  rewrite (@Bare.initial mode env ps g n i ty hint _ found f false t).
  destruct (enter false f),(Bare.hook n t);try reflexivity. apply Sweep.rounds.
Qed.

Lemma forward k n h u t x i tail m f :
  Strip.binds (table k env) n h (wrap u (EBVar 0)) ->
  u++t=i::tail -> Relay.ordinary env i ->
  run (S m) f (call n (wrap t x))=
    if enter false f then
      if Bare.hook n (wrap t x) then Decline UnsupportedExpression else
        if h+2<=?f then run m f (call i (wrap tail x)) else Decline OutOfFuel
    else Decline OutOfFuel.
Proof.
  intros (z & ty & hint & j & b & a & hit) next seen.
  rewrite (@enter_body k n z ty hint j b a _ m f _ hit).
  now rewrite (@Relay.restore mode env ps g m f j b a h u t x i tail next seen).
Qed.
End Run.

Print Assumptions actual.
Print Assumptions available.
Print Assumptions hold.
Print Assumptions miss.
Print Assumptions enter_body.
Print Assumptions forward.
