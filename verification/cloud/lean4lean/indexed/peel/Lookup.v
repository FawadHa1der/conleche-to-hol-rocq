(** The transformed table is for analysis only. Admission below is
    always a hypothesis about the original syntax. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadStep.
From Bridge Require Chronology.
From Live Require Metadata Suspend.
From Peel Require Import Strip.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma peel y : y=Metadata.layers (count y) (bare y).
Proof. induction y;try reflexivity. exact (f_equal EMData IHy). Qed.

Lemma label d : decl_name (strip d)=decl_name d.
Proof.
  destruct d as [i ps ty [v|] k h];destruct ps;try reflexivity.
  destruct v,k;reflexivity.
Qed.

Lemma lookup env n :
  find_decl n (erase env)=option_map strip (find_decl n env).
Proof.
  induction env as [|d e ih];[reflexivity|].
  change (erase (d::e)) with (strip d::erase e).
  cbn [find_decl]. rewrite label. now destruct (name_eqb _ _).
Qed.

Lemma order env n : Chronology.stamp (erase env) n=Chronology.stamp env n.
Proof.
  unfold erase. induction env as [|d e ih];[reflexivity|].
  cbn [map Chronology.stamp]. now rewrite label,length_map,ih.
Qed.

Lemma uses P y : Chronology.uses P y -> Chronology.uses P (bare y).
Proof. induction y;trivial. Qed.
Lemma covered P d : Chronology.covered P d -> Chronology.covered P (strip d).
Proof.
  destruct d as [i [|l ps] ty [v|] k h];try trivial.
  destruct v,k;try trivial. intros [a [b1 c]]. split;[exact a|]. split;[exact b1|now apply uses].
Qed.
Theorem chronological env : Chronology.ordered env -> Chronology.ordered (erase env).
Proof.
  intros ord n d hit. rewrite lookup in hit.
  destruct (find_decl n env) as [v|] eqn:get;[|discriminate].
  injection hit as <-. apply covered. eapply Chronology.transport;[|exact (ord n v get)].
  intros m [lt present]. unfold Chronology.prior,Chronology.present.
  rewrite !order,lookup. split;[exact lt|]. unfold Chronology.present in present.
  now destruct (find_decl m env).
Qed.
Corollary admitted f rs env : check_declarations f [] rs=Accept env ->
    Chronology.ordered (erase env).
Proof. intro ok. apply chronological. exact (@Chronology.chronological f rs env ok). Qed.

Lemma recover env n i ty hint j b a y :
  find_decl n (erase env)=Some (row i ty hint (Some (ELam j b a y))) ->
  binds env n (depth env n) y.
Proof.
  rewrite lookup. unfold binds,depth.
  destruct (find_decl n env) as [[d ps t v k h]|];[|discriminate].
  destruct ps,v;try discriminate. destruct e,k;try discriminate.
  cbn [option_map strip row]. intros [= -> -> -> -> -> <- ->].
  rewrite <-peel. repeat eexists.
Qed.

Lemma forward env n u : read (erase env) n=Some (Forward u) ->
  binds env n (depth env n) (wrap u (EBVar 0)).
Proof.
  intro e. destruct (@HeadStep.link _ _ _ e) as (i & ty & hint & j & b & a & hit).
  exact (@recover env n i ty hint j b a _ hit).
Qed.
Lemma frozen env n y : Suspend.peek (erase env) n=Some y ->
  binds env n (depth env n) y /\ Suspend.frozen y=true.
Proof.
  intro e. destruct (@Suspend.expose _ _ _ e) as (_ & fr & i & ty & hint & j & b & a & hit).
  split;[exact (@recover env n i ty hint j b a _ hit)|exact fr].
Qed.

Lemma absent env n : read (erase env) n=Some Absent <-> find_decl n env=None.
Proof.
  split;[intro h;apply HeadStep.absent in h;rewrite lookup in h;now destruct (find_decl n env)|].
  unfold read. intro e. now rewrite lookup,e.
Qed.

Lemma terminal env n : read (erase env) n=Some Terminal <-> read env n=Some Terminal.
Proof.
  unfold read. rewrite lookup.
  destruct (find_decl n env) as [[i ps ty v k h]|];[|reflexivity].
  destruct ps,v;try reflexivity. destruct e,k;try reflexivity.
  cbn [option_map strip row]. destruct (parse (bare e2)),(parse e2);split;discriminate.
Qed.

Lemma keep env n u : read env n=Some (Forward u) ->
  read (erase env) n=Some (Forward u) /\ depth env n=0.
Proof.
  intro e. destruct (@HeadStep.link _ _ _ e) as (i & ty & hint & j & b & a & hit).
  unfold read,depth. rewrite lookup,hit. cbn [row strip option_map].
  assert (ok:bare (wrap u (EBVar 0))=wrap u (EBVar 0)) by now destruct u.
  rewrite ok,encode. now destruct u.
Qed.

Lemma keep_frozen env n y : Suspend.peek env n=Some y ->
  Suspend.peek (erase env) n=Some y /\ depth env n=0.
Proof.
  intro e. destruct (@Suspend.expose _ _ _ e) as (_&f&i&ty&h&j&b&a&hit).
  unfold Suspend.peek,depth. rewrite lookup,hit. cbn [row strip option_map].
  assert (ok:bare y=y /\ count y=0) by (destruct y;try discriminate;now split).
  destruct ok as [-> ->]. now rewrite f.
Qed.
Print Assumptions peel.
Print Assumptions label.
Print Assumptions lookup.
Print Assumptions order.
Print Assumptions uses.
Print Assumptions covered.
Print Assumptions chronological.
Print Assumptions admitted.
Print Assumptions recover.
Print Assumptions forward.
Print Assumptions frozen.
Print Assumptions absent.
Print Assumptions terminal.
Print Assumptions keep.
Print Assumptions keep_frozen.
